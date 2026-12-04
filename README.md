# Agent security kernel

A clean-room, formally verified reference prototype that puts an authorization boundary between an AI worker and every tool. External text can influence a proposal. Only a live lease and, once exposed, an exact human endorsement can turn a privileged proposal into a side effect. Secret exposure closes every tool exit for that worker. [Open the interactive report](report.html).

> **Scope note:** This is a bounded local proof-of-concept and reference blueprint, not a drop-in production firewall. It intentionally uses strict sticky whole-worker labels and a fixed single-slot tool catalog so the core policy can be proved cleanly in Lean 4 and cross-checked across 1,080 authorization decisions against a real SQLite broker. See [Open problems for Stage 2](#open-problems-for-stage-2) below if you plan to extend it.

## Verify locally

Use Python 3.10 or later on macOS or Linux, and Lean 4.36.0 as pinned in `lean-toolchain` (a minimal `lakefile.toml` is included for Lean 4 IDE integration). The core uses only the Python standard library. Verification runs locally without API calls, package installation or real effect handlers, and uses system temporary directories so it works even from a read-only checkout.

```sh
cd agent-security-kernel
lean -DwarningAsError=true Kernel.lean
python3 -m unittest discover -s tests -v
python3 verify.py
```

`python3 verify.py` compiles Lean, checks every reported theorem dependency against the standard Lean axiom allowlist, executes the model across 1,080 authorization cells, runs the real Python broker on the same 1,080 cases, runs both weakened sabotage controls, and checks the saved evidence and HTML. To refresh the evidence after a source change run `python3 verify.py --write`. Open `report.html` directly in a browser. The dashboard needs no server or external assets.

## Security contract

| Boundary | Enforcement |
| --- | --- |
| Principal | Human `operator` and `orchestrator` are trusted control-plane roles. Jobs register a bounded worker roster (default `worker-a`, `worker-b`, `worker-c`), persisted and MACed in job metadata. External sources cannot receive authority. The agent-facing JSON adapter takes its principal from the authenticated connection. |
| Labels | Three sticky bits record external influence (`TAINT`), secret exposure (`SECRET`) and unknown provenance (`UNKNOWN`). Join is bitwise union. Ingesting a later trusted value, rewriting a scratch file or summarizing bytes preserves prior exposure. Oversized (>64 KiB) payloads from a known connector record that origin's label and raise `ValueError` instead of silently bricking the worker to unapprovable `UNKNOWN`. |
| Capabilities | Every call needs a live lease for the holder, exact tool and destination. The fixed catalog covers workspace read, worktree write, shell, git push, deployment, outbound message, vault read, log and model prompt. Only `workspace.read` on the pinned public input can proceed with ordinary taint and no approval. Only endpoints explicitly marked `returns=True` (`workspace.read`, `shell.run`, `secret.read`, `prompt.send`) may return bytes; acknowledgment-only endpoints fail closed to `UNKNOWN` if a handler unexpectedly emits bytes. |
| Delegation | A clean holder may delegate another registered worker a lease with the same endpoint and an equal or earlier expiry. Tainted, secret-exposed, or unknown-origin holders cannot delegate. In Stage 1, `delegate`, `save`, `restore`, and `relay` are host/orchestrator-mediated calls rather than worker-RPC endpoints. |
| Human gate | `operator_approve` is a trusted, out-of-band interface. It endorses the exact payload bytes, endpoint manifest, worker, lease and deadline. It never clears a label or grants a missing capability, and refuses secret-exposed or unknown-origin workers. |
| Effects and recovery | An authenticated opaque token refers to a MACed grant row. The broker atomically records the reservation and spends the gate **before** invoking a pinned callback. A `BaseException` mid-callback fails closed by marking the actor `UNKNOWN` and logging `aborted`; a hard process crash (`SIGKILL`) leaving an unclosed `reserve` automatically locks the affected actor to `UNKNOWN` (`recovered-crash`) on reopen, preventing even reusable-lease retries after an ambiguous crash. The Boolean receipt means the broker authorized dispatch; a completed backend attempt can still have failed. |
| Authenticated state & audit | Every row in `nodes`, `grants`, and `spent` carries an HMAC-SHA256 tag under the host key, and every append-only `audit` entry chains the previous tag together with the monotonic clock and a SHA-256 digest of the entire live enforcement state (`nodes`, `grants`, `spent`). `verify_audit()` checks every row MAC, the full audit chain, and exact parity with the live database. Anchoring `broker.audit_head()` outside the job directory detects rollback or truncation as well as any unkeyed SQLite edit. |

## Model and implementation

`Kernel.lean` models the labeled state (`labels`, `leases`, `gates`, `spent`), finite catalog, exact actions, computable `delegate` and `endorse` transitions, effect dispatch, arbitrary transition sequences (`Steps`), and causal paths (`Path`) of arbitrary length. All 14 named theorems in the proof inventory are substantive architectural or inductive guarantees (trivial one-line definitional helpers stay `private`):

- **Taint & secrecy confinement:** `noTaintedEscalation`, `secretConfinement`, `stepMonotone`, `multiHopConfinement`, `writerConfinement`, `causalPrivilegeConfinement`, `causalSecretConfinement`.
- **Single-use replay prevention:** `spentPersists`, `consumedCannotReplay`.
- **Connected delegation attenuation:** `taintedCannotDelegate`, `delegatedAuthorityAttenuation` (proved inductively over `Steps` directly on `State.leases`).
- **Endorsement soundness & safety:** `endorseSoundness` (proving `endorse = some g` implies `gateOK = true` and `decideCall = true`), `endorseRefusesSecretOrUnknown`.
- **Dispatch mediation:** `effectRequiresAuthorization`.

| Lean | Python |
| --- | --- |
| `Label`, `join`, `mark`, `Step`, `Path` | `Label`, SQLite label union, `observe`, `relay`, `save`, `restore` and result capture |
| `resolve`, `policy`, `decideCall`, `dispatch` | Exact catalog and immutable request, `permits`, `Broker.invoke` and the prebound callback |
| `Lease`, `delegate`, `Step.delegate`, `BoundedBy` | Broker-issued MACed handles and rows, `can_delegate`, parent lookup and non-increasing expiry |
| `Gate`, `endorse`, `Step.endorse`, `gateOK`, `stage` | `operator_approve`, `can_endorse`, keyed action commitment, MACed `spent` table and reservation transaction |

Lean treats authenticated decoding, stable endpoint identities, private storage and time as boundary inputs. Python implements these with HMAC handles, per-row and whole-state SQLite MACs chained into `audit`, a per-job registry and worker-roster commitment, SQLite transactions, an exclusive owner lock and a committed clock high-water mark.

`Conformance.lean` and `verify.py` cross-check **1,080 authorization decisions** across all 8 label combinations, all 9 tools, 3 lease states (`absent`, `expired`, `valid`), and 5 gate states (`absent`, `invalid`, `spent`, `wrong_action`, `valid`), each executed on a fresh real SQLite broker. Behavioral tests separately exercise the wire parser, unkeyed SQLite tampering, crash recovery, delegation, endorsement rejection paths, and multi-agent handoffs. The universal theorems apply to the Lean model; the Python broker is validated by finite differential and behavioral evidence.

## Wrap an existing harness

The trusted launcher constructs one broker per isolated job and authenticates the IPC peer before binding a worker. Only the resulting dispatch function belongs in the RPC table. The worker sends request bytes and receives a Boolean. The following code shows the trusted host setup for a single fixed receiver. `handler` accepts bytes, writes only to its declared destination and returns an empty byte string.

```python
from adapter import bind_worker
from kernel import Broker

broker = Broker(private_db_path, host_key, {"message.send": handler},
                bindings={"message.send": reviewed_manifest_sha256})
dispatch = bind_worker(broker, "worker-a")
lease = broker.grant("worker-a", "message.send", expiry_epoch_seconds)
broker.observe("worker-a", "email", inbound_bytes)
# The authenticated worker transport calls dispatch(request_bytes).
# An independent authenticated human UI calls operator_approve for an exact public proposal.
```

For a five-step outline of how to wire this pattern into an existing agent harness, see the [report](report.html#integration). All output to a hosted model, including the initial task and continuation history, must pass the `prompt.send` endpoint. A clean worker sending a clean prompt captures completion bytes in its private broker node and stays clean across turns (while worker-visible delivery remains a Stage-2 open problem); once tainted by external input, subsequent `prompt.send` calls require an exact human endorsement. An internal save or restore moves bytes only within the broker's private SQLite compartment and never emits them to a worker. Host integrations must join **every** contributing context before saving derived content.

## Assurance boundary

The machine proof assumes complete mediation. Workers must have no direct shell, raw network, stdout forwarding, vault access, writable broker directory, provider-side tools or access to other workers' sessions. Trusted source connectors classify bytes before use. Mixed or unclassified tool results require conservative labels. The reference workspace read is restricted to a manifest-pinned public input. Shell callbacks must be hermetic, have explicitly public results, and accept no command text. Any endpoint that might return a secret needs a secret-result contract. Shared mutable worktrees, branches and deploy inputs need immutable snapshots or provenance checks before dispatch.

The SQLite directory, including its owner lock and journal, requires private host permissions. Data at rest includes secret values. OS isolation, cryptography, key custody, authenticated human identity, correct labeling, backend behavior and absence of hidden channels are assumptions. Time, response counts, refusal patterns, termination, resource exhaustion and microarchitectural channels fall outside the proof. Unkeyed in-place edits to SQLite tables are rejected by `verify_audit()`, while a party that controls storage can still roll back the entire database to an earlier committed snapshot unless `broker.audit_head()` is anchored externally. A local reserve and a remote effect cannot be made atomically exactly-once by this wrapper.

## Open problems for Stage 2

This prototype stops intentionally at the reference-monitor core. Turning it into a usable harness for autonomous multi-turn agents requires solving three harder design problems:

1. **Multi-turn usability (taint explosion):** Because taint is sticky at the worker level and hosted-model prompts are privileged once tainted, a worker that reads any external input needs human approval before its next model call. Real workflows need a quarantined-reader / trusted-executor split (Dual-LLM / CaMeL-style separation) or explicitly modeled low-risk local tiers.
2. **Parameterized capabilities:** Every tool here maps to a single hardcoded target (`workspace/input`, `worktree/result`, `job/check`). Real agents need bounded dynamic scopes (e.g., canonicalized worktree subpaths and typed arguments) with those scoping invariants proved in Lean.
3. **Worker-visible read channel:** The RPC adapter returns only a Boolean receipt (`True`/`False`). A real isolated worker still needs a controlled, mediated way to inspect fetched bytes while preserving confinement.

## Verification status

Local verification checks 14 core named Lean theorems with only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and matches 1,080 real broker decisions against the Lean model (28 dispatches, 1,052 denials). All 55 adversarial, tampering, concurrency, endorsement-guard, and crash-recovery scenarios pass. Weakening integrity enforcement causes 11 assertion failures; weakening secrecy enforcement causes 5.

## License

[MIT](LICENSE)
