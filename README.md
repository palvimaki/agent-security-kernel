# Agent security kernel

A clean-room, formally verified reference prototype that puts an authorization boundary between an AI worker and every tool. External text can influence a proposal. Only a live lease and, once exposed, an exact human endorsement can turn a privileged proposal into a side effect. Secret exposure closes every tool exit for that worker. [Open the interactive report](report.html).

> **Scope note:** This is a bounded local proof-of-concept and reference blueprint, not a drop-in production firewall. It intentionally uses strict sticky whole-worker labels and a fixed single-slot tool catalog so the core policy can be proved cleanly in Lean 4 and cross-checked exhaustively against a real SQLite broker. See [Open problems for Stage 2](#open-problems-for-stage-2) below if you plan to extend it.

## Verify locally

Use Python 3.10 or later on macOS or Linux, and Lean 4.36.0 as pinned in `lean-toolchain`. The core uses only the Python standard library. Verification runs locally without API calls, package installation or real effect handlers.

```sh
cd agent-security-kernel
lean -DwarningAsError=true Kernel.lean
python3 -m unittest discover -s tests -v
python3 verify.py
```

`python3 verify.py` compiles Lean, checks every reported theorem dependency against the standard Lean axiom allowlist, executes the model, runs the real Python broker on the same cases, runs both weakened controls, and checks the saved evidence and HTML. To refresh the evidence after a source change run `python3 verify.py --write`. Temporary broker databases and compiler outputs are created inside this folder and removed at the end. Open `report.html` directly in a browser. The dashboard needs no server or external assets.

## Security contract

| Boundary | Enforcement |
| --- | --- |
| Principal | Human operator (`founder`) and `orchestrator` are trusted control-plane roles. Bounded workers have fixed per-job identities. External sources cannot receive authority. The agent-facing JSON adapter takes its principal from the authenticated connection. |
| Labels | Three sticky bits record external influence, secret exposure and unknown origin. Join is bitwise union. Ingesting a later trusted value, rewriting a scratch file or summarizing bytes preserves prior exposure. All private artifacts live inside a single job compartment. |
| Capabilities | Every call needs a lease for the holder, exact tool and destination. The fixed catalog covers workspace read, worktree write, shell, git push, deployment, outbound message, vault read, log and model prompt. Only the read of one pinned public workspace input can proceed with ordinary taint and no approval. |
| Delegation | A clean holder may issue another registered worker a lease with the same endpoint and an equal or earlier expiry. The holder cannot manufacture a different privilege. Data and control transfers are mediated separately. |
| Human gate | `founder_approve` is a trusted, out-of-band interface. It endorses the exact payload bytes, endpoint manifest, worker, lease and deadline. It never clears a label or grants a missing capability. An endorsement cannot permit a secret or unknown-origin dispatch. |
| Effects and recovery | An authenticated opaque token refers to a private immutable grant. The broker atomically records the reservation and spends the gate **before** invoking a pinned callback. A crash may leave a reservation without delivery. Retrying that gate fails after restart. The Boolean receipt means the broker authorized dispatch. A completed backend attempt can still have failed. |
| Audit | The append-only SQLite ledger chains records with HMAC-SHA256. Grant and reservation records carry the related serials, holder or issuer, registered endpoint and keyed payload commitment. Denials contain only the bound actor and fixed event. Errors, secret bytes and bearer signatures stay out of the ledger and receipts. |

## Model and implementation

`Kernel.lean` defines the labeled state, finite catalog, exact actions, authenticated lease and gate claims, delegation chains, effect dispatch, and causal paths of arbitrary length. `causalPrivilegeConfinement` and `causalSecretConfinement` connect the label on an original source to the eventual downstream tool decision. `consumedCannotReplay` covers any subsequent finite sequence of modeled transitions. `secretPayloadIndependence` compares two independently chosen secret-bearing contexts. `effectRequiresAuthorization` relates an observed action to the precise decision that emitted it.

| Lean | Python |
| --- | --- |
| `Label`, `join`, `mark`, `Step`, `Path` | `Label`, SQLite label union, `observe`, `relay`, `save`, `restore` and result capture |
| `resolve`, `policy`, `decideCall`, `dispatch` | Exact catalog and immutable request, `permits`, `Broker.invoke` and the prebound callback |
| `Lease`, `Delegates`, `Chain` | Broker-issued HMAC handles, authenticated subject, parent lookup and decreasing expiry |
| `Gate`, `endorse`, `gateOK`, `stage` | Human approval port, keyed action commitment, durable spent table and reservation transaction |

Lean treats authenticated decoding, stable endpoint identities, private storage and time as boundary inputs. Python implements these with HMAC handles, a per-job registry commitment, SQLite transactions, an exclusive owner lock and a committed clock high-water mark. Its schema and wire parser can reject additional malformed representations before a modeled request exists. Each handler's manifest digest must identify its immutable code/configuration, data inputs and destination. A changed registry requires a new job. A changed live service behind an unchanged manifest violates the adapter contract.

`Conformance.lean` and `verify.py` compare 432 full authorization decisions across all label combinations, all nine tools, lease presence and three gate states, each with a fresh real broker and authenticated grants. Scenario tests exercise the wire parser, crash recovery and multi-agent paths. The Python implementation has finite differential and behavioral evidence. The universal theorems apply to the Lean model.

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
# An independent authenticated human UI calls founder_approve for an exact public proposal.
```

For a five-step outline of how to wire this pattern into an existing agent harness, see the [report](report.html#integration). All output to a hosted model, including the initial task and continuation history, must pass the prompt endpoint. In this prototype tainted prompt delivery itself needs an exact endorsement. An internal save or restore moves bytes only within the broker's private SQLite compartment and never emits them to a worker. Host integrations must join **every** contributing context before saving derived content. Use a fresh mediated handoff whenever one worker controls another worker's next request.

## Assurance boundary

The machine proof assumes complete mediation. Workers must have no direct shell, raw network, stdout forwarding, vault access, writable broker directory, provider-side tools or access to other workers' sessions. Trusted source connectors classify bytes before use. Mixed or unclassified tool results require conservative labels. The reference workspace read is restricted to a manifest-pinned public input. Shell callbacks must be hermetic, have explicitly public results, and accept no command text. Any endpoint that might return a secret needs a secret-result contract. Shared mutable worktrees, branches and deploy inputs need immutable snapshots or provenance checks before dispatch.

The SQLite directory, including its owner lock and journal, requires private host permissions. Data at rest includes secret values. OS isolation, cryptography, key custody, authenticated human identity, correct labeling, backend behavior and absence of hidden channels are assumptions. Time, response counts, refusal patterns, termination, resource exhaustion and microarchitectural channels fall outside the proof. A party that controls storage can roll back the entire database and its clock or truncate a ledger suffix. Production use needs an independently protected checkpoint and a recovery policy. A local reserve and a remote effect cannot be made atomically exactly-once by this wrapper.

## Open problems for Stage 2

This prototype stops intentionally at the reference-monitor core. Turning it into a usable harness for autonomous multi-turn agents requires solving three harder design problems:

1. **Multi-turn usability (taint explosion):** Because taint is sticky at the worker level and hosted-model prompts are privileged once tainted, a worker that reads any external input needs human approval before its next model call. Real workflows need a quarantined-reader / trusted-executor split (Dual-LLM / CaMeL-style separation) or explicitly modeled low-risk local tiers.
2. **Parameterized capabilities:** Every tool here maps to a single hardcoded target (`workspace/input`, `worktree/result`, `job/check`). Real agents need bounded dynamic scopes (e.g., canonicalized worktree subpaths and typed arguments) with those scoping invariants proved in Lean.
3. **Worker-visible read channel:** The RPC adapter returns only a Boolean receipt (`True`/`False`). A real isolated worker still needs a controlled, mediated way to inspect fetched bytes while preserving confinement.

## Verification status

Local verification checks 21 named Lean theorems with only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and matches 432 real broker decisions against the Lean model (28 dispatches, 404 denials). All 44 adversarial, concurrency and crash-recovery scenarios pass. Removing integrity enforcement causes 9 assertion failures; removing secrecy enforcement causes 4.

## License

[MIT](LICENSE)
