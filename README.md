# Agent security kernel

A clean-room, formally verified reference prototype that puts an authorization boundary between an AI worker and every tool. External text can influence a proposal. Only a live lease and, once exposed, an exact human endorsement can turn a privileged proposal into a side effect. Secret exposure closes every tool exit for that worker. Stage 2 adds a quarantined reader / clean planner split, path-scoped capabilities that delegation can only narrow, and a mediated read channel, so a worker can act across many turns without a human approval for each step. [Open the interactive report](report.html).

> **Scope note:** This is a bounded local proof-of-concept and reference blueprint, not a drop-in production firewall. It keeps strict sticky whole-worker labels so the core policy can be proved cleanly in Lean 4 and cross-checked across 5,072 decisions, each on a fresh real SQLite broker. See [Stage 2](#stage-2) for what the second stage proves and what it still leaves open.

## Verify locally

Use Python 3.10 or later on macOS or Linux, and Lean 4.36.0 as pinned in `lean-toolchain` (a minimal `lakefile.toml` is included for Lean 4 IDE integration). The core uses only the Python standard library. Verification runs locally without API calls, package installation or real effect handlers, and uses system temporary directories so it works even from a read-only checkout.

```sh
cd agent-security-kernel
lean -DwarningAsError=true Kernel.lean
python3 -m unittest discover -s tests -v
python3 verify.py
```

`python3 verify.py` compiles Lean, checks every reported theorem dependency against the standard Lean axiom allowlist, executes the model across 5,072 decision cells, runs the real Python broker on the same 5,072 cases, runs all six weakened sabotage controls, and checks the saved evidence and HTML. To refresh the evidence after a source change run `python3 verify.py --write`. Open `report.html` directly in a browser. The dashboard needs no server or external assets.

## Security contract

| Boundary | Enforcement |
| --- | --- |
| Principal | Human `operator` and `orchestrator` are trusted control-plane roles. Jobs register a bounded worker roster (default `worker-a`, `worker-b`, `worker-c`), persisted and MACed in job metadata. External sources cannot receive authority. The agent-facing JSON adapter takes its principal from the authenticated connection. |
| Labels | Three sticky bits record external influence (`TAINT`), secret exposure (`SECRET`) and unknown provenance (`UNKNOWN`). Join is bitwise union. Ingesting a later trusted value, rewriting a scratch file or summarizing bytes preserves prior exposure. Oversized (>64 KiB) payloads from a known connector record that origin's label and raise `ValueError` instead of silently bricking the worker to unapprovable `UNKNOWN`. |
| Capabilities | Every call needs a live lease for the holder and the exact tool. A target is a canonical relative path: 1 to 16 segments of `[A-Za-z0-9._-]`, at most 64 characters each, none empty or starting with a dot (so no `..`, `.git`, separators or percent escapes), and its first segment is the endpoint root. `workspace.read` and `worktree.write` are subtree endpoints: a lease scope such as `worktree/result` covers every canonical path below it. All other endpoints are exact: the scope is a typed argument (one job, one thread, one model) and the target must equal it. The handler receives the canonical path below the root; `open_beneath` opens it one level at a time and refuses every symlink, mount crossing, hard-linked file and non-regular file such as a FIFO. Only reader tools (`workspace.read`, `quarantine.prompt`) can proceed with ordinary taint and no approval. Only endpoints marked `returns=True` may return bytes; acknowledgment-only endpoints fail closed to `UNKNOWN` if a handler unexpectedly emits bytes. |
| Delegation | A clean holder may delegate another registered worker a lease with the same endpoint, a scope at or below its own (exact scopes cannot change) and an equal or earlier expiry. Tainted, secret-exposed, or unknown-origin holders cannot delegate, and readers can neither delegate nor receive a delegation. In Stage 1, `delegate`, `save`, `restore`, and `relay` are host/orchestrator-mediated calls rather than worker-RPC endpoints. |
| Human gate | `operator_approve` is a trusted, out-of-band interface. It endorses the exact payload bytes, target path, endpoint manifest, worker, lease and deadline. It never clears a label or grants a missing capability, and refuses readers and secret-exposed or unknown-origin workers. |
| Quarantined reader | Workers registered in `readers` (default `reader-a`) may call only `workspace.read` and `quarantine.prompt`, a tool-free model call whose result is tainted. Any other lease they hold is dead. A clean, non-reader planner calls `commit_plan(planner, reader, options)` with 1 to 16 non-empty options of at most 1 KiB. A reader has at most one pending plan, so every answer belongs to exactly one plan. The commit clears the reader's answer slot, which only a successful `quarantine.prompt` call fills, apart from the reader's input (that call keeps the input bytes and adds TAINT); so the reader must answer after the commit. `extract(reader, plan)` compares that answer with those options and releases one index, once per plan, and consumes the answer, only if the reader is not secret-exposed or of unknown origin. The planner's label, leases and approvals do not change, so it keeps working without approvals. An attacker who controls the reader's input can at most select one option the clean planner chose. |
| Read channel | `view(worker, kind, name)` (adapter frame `{"op": "view"}`) returns the worker's own captured result or a store record. The broker first joins the record's label into the worker, then returns the bytes. It never returns secret, unknown-origin, missing or another worker's bytes; secrets stay behind the broker. |
| Effects and recovery | An authenticated opaque token refers to a MACed grant row. The broker atomically records the reservation and spends the gate **before** invoking a pinned callback. A `BaseException` mid-callback fails closed by marking the actor `UNKNOWN` and logging `aborted`; a hard process crash (`SIGKILL`) leaving an unclosed `reserve` automatically locks the affected actor to `UNKNOWN` (`recovered-crash`) on reopen, preventing even reusable-lease retries after an ambiguous crash. The Boolean receipt means the broker authorized dispatch; a completed backend attempt can still have failed. |
| Authenticated state & audit | Every row in `nodes`, `grants`, `spent`, `plans` and `choices` carries an HMAC-SHA256 tag under the host key, and every append-only `audit` entry chains the previous tag together with the monotonic clock and a SHA-256 digest of the entire live enforcement state (`nodes`, `grants`, `spent`, `plans`, `choices`). The reader roster is part of the MACed job metadata. `verify_audit()` checks every row MAC, the full audit chain, and exact parity with the live database. Anchoring `broker.audit_head()` outside the job directory detects rollback or truncation as well as any unkeyed SQLite edit. |

## Model and implementation

`Kernel.lean` models the labeled state (`labels`, `leases`, `gates`, `spent`, `readers`, `values`, `plans`, `choices`), the scoped catalog, canonical path actions, computable `delegate`, `endorse`, `commit`, `extract` and `view` transitions, effect dispatch, arbitrary transition sequences (`Steps`), and causal paths (`Path`) of arbitrary length. All 32 named theorems in the proof inventory are substantive architectural or inductive guarantees (trivial one-line definitional helpers stay `private`):

- **Taint & secrecy confinement:** `noTaintedEscalation`, `secretConfinement`, `stepMonotone`, `multiHopConfinement`, `writerConfinement`, `causalPrivilegeConfinement`, `causalSecretConfinement`.
- **Single-use replay prevention:** `spentPersists`, `consumedCannotReplay`.
- **Connected delegation attenuation:** `taintedCannotDelegate`, `delegatedAuthorityAttenuation` (proved inductively over `Steps` directly on `State.leases`).
- **Endorsement soundness & safety:** `endorseSoundness` (proving `endorse = some g` implies `gateOK = true` and `decideCall = true`), `endorseRefusesSecretOrUnknown`.
- **Dispatch mediation:** `effectRequiresAuthorization`.
- **Path scopes (Stage 2):** `authorizedPathConfined` (an authorized target is canonical, under the lease scope, and equal to it for exact endpoints), `noTraversal` (no `..`, `.` or empty segment), `attenuatedPathWithinRoot` (every authorized path of a delegated lease lies under its root lease scope); `delegatedAuthorityAttenuation` now also proves scope narrowing.
- **Dual-LLM split (Stage 2):** `readerNoSideEffects`, `quarantineReaderOnly`, `readerCannotDelegate`, `endorseRefusesReader`, `commitRequiresClean`, `extractBounded`, `extractPreservesAuthority`, `extractRefusesSecretOrUnknown`, `extractOnce`, `freshAnswerRequired` (an answer given before a commit cannot be released for it), `commitAnswerRelease` (after a commit, one authorized quarantined model call that returns a committed option lets the same plan release that option's index), `dualLLMPlannerClean` (a planner commits while clean; after any later steps a release changes no label and gives only an index into that planner's options).
- **Mediated read channel (Stage 2):** `viewConfinement` (returned bytes are the record's bytes, never secret or unknown, and the record label flows into the reader), `viewRefusesSecretOrUnknown`, `viewStep` (every view is a modeled transfer, so all confinement theorems cover it).

| Lean | Python |
| --- | --- |
| `Label`, `join`, `mark`, `Step`, `Path` | `Label`, SQLite label union, `observe`, `relay`, `save`, `restore` and result capture |
| `resolve`, `policy`, `decideCall`, `dispatch` | Exact catalog and immutable request, `permits`, `Broker.invoke` and the prebound callback |
| `Lease`, `delegate`, `Step.delegate`, `BoundedBy` | Broker-issued MACed handles and rows, `can_delegate`, parent lookup and non-increasing expiry |
| `Gate`, `endorse`, `Step.endorse`, `gateOK`, `stage` | `operator_approve`, `can_endorse`, keyed action commitment, MACed `spent` table and reservation transaction |
| `segOK`, `pathOK`, `inScope`, `Lease.scope` | `canonical`, `in_scope`, scoped `grant` and `delegate`, `open_beneath` for handlers |
| `readers`, `roleOK`, `Plan`, `commit`, `extract` | Reader roster, `role_ok`, `commit_plan`, `extract`, `can_extract`, MACed `plans` and `choices` tables |
| `viewable`, `view` | `Broker.view`, `can_view`, adapter view frames |

Lean treats authenticated decoding, stable endpoint identities, private storage and time as boundary inputs. Python implements these with HMAC handles, per-row and whole-state SQLite MACs chained into `audit`, a per-job registry and worker-roster commitment, SQLite transactions, an exclusive owner lock and a committed clock high-water mark.

`Conformance.lean` and `verify.py` cross-check **5,072 decisions**, each executed on a fresh real SQLite broker: 4,800 calls (worker and reader roles x 8 label combinations x 10 endpoints x 6 lease and path cases `absent`, `expired`, `valid`, `child`, `sibling`, `escape` x 5 gate states `absent`, `invalid`, `spent`, `wrong_action`, `valid`), 80 read-channel cells (own result, store record, missing record, another worker, a reader's answer slot), 64 reader-answer cells (8 label masks x match or not x right or wrong caller x first or second answer; the answer call itself adds TAINT, so the reader holds each mask plus TAINT) and 128 plan commits (with and without a pending plan). The replay also compares the callback's canonical path, the returned bytes and the reader's label after each view. Behavioral tests separately exercise the wire parser, unkeyed SQLite tampering, crash recovery, delegation, endorsement rejection paths, and multi-agent handoffs. The universal theorems apply to the Lean model; the Python broker is validated by finite differential and behavioral evidence.

## Wrap an existing harness

The trusted launcher constructs one broker per isolated job and authenticates the IPC peer before binding a worker. Only the resulting dispatch function belongs in the RPC table. The worker sends request bytes and receives a Boolean, or bytes for a view frame. The following code shows the trusted host setup for a single fixed receiver. `handler(body, path)` accepts bytes and the canonical path below the endpoint root, writes only to its declared destination and returns an empty byte string.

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

For a five-step outline of how to wire this pattern into an existing agent harness, see the [report](report.html#integration). All output to a hosted model, including the initial task and continuation history, must pass the `prompt.send` endpoint. A clean worker sending a clean prompt captures completion bytes in its private broker node, reads them through `view`, and stays clean across turns; once tainted by external input, subsequent `prompt.send` calls require an exact human endorsement. To keep a planner clean while it works on untrusted input, let a quarantined reader read that input and answer through `commit_plan` and `extract`. An internal save or restore moves bytes only within the broker's private SQLite compartment and never emits them to a worker. Host integrations must join **every** contributing context before saving derived content.

## Assurance boundary

The machine proof assumes complete mediation. Workers must have no direct shell, raw network, stdout forwarding, vault access, writable broker directory, provider-side tools or access to other workers' sessions. Trusted source connectors classify bytes before use. Mixed or unclassified tool results require conservative labels. Subtree handlers must open paths with `open_beneath` (or an equivalent no-follow, no-mount-crossing walk) under a root that the worker cannot change and that holds no bind mounts. Shell callbacks must be hermetic, have explicitly public results, and accept no command text. Any endpoint that might return a secret needs a secret-result contract. Shared mutable worktrees, branches and deploy inputs need immutable snapshots or provenance checks before dispatch.

The SQLite directory, including its owner lock and journal, requires private host permissions. Data at rest includes secret values. OS isolation, cryptography, key custody, authenticated human identity, correct labeling, backend behavior and absence of hidden channels are assumptions. Time, response counts, refusal patterns, termination, resource exhaustion and microarchitectural channels fall outside the proof. Unkeyed in-place edits to SQLite tables are rejected by `verify_audit()`, while a party that controls storage can still roll back the entire database to an earlier committed snapshot unless `broker.audit_head()` is anchored externally. A local reserve and a remote effect cannot be made atomically exactly-once by this wrapper.

## Stage 2

Stage 1 stopped at the reference-monitor core and named three open problems. Stage 2 solves each one in both the Lean model and the SQLite broker:

1. **Multi-turn usability (taint explosion):** a quarantined reader reads untrusted text and may call only a scoped read and a tool-free model. A clean planner commits a short list of options before it needs the answer; the broker releases only the index of the option that equals the reader's bytes. The planner stays clean, so its prompts and in-scope writes need no approval (`test_dual_llm_multi_turn`).
2. **Parameterized capabilities:** leases carry a canonical path scope. Subtree endpoints accept paths below the scope; exact endpoints treat the scope as a typed argument. Delegation can only narrow a scope, and every authorized path stays under the root lease.
3. **Worker-visible read channel:** `view` returns a worker's own result or a store record through the broker, after it joins the record label into the worker, and never returns secret or unknown bytes.

What Stage 2 still does not solve:

- An attacker who controls the reader's input can choose any one of the planner's options. Planners must commit only options that are safe to take in every case.
- Labels stay sticky per worker. A planner that views raw untrusted bytes becomes tainted, as in Stage 1.
- Path confinement is proved lexically. `open_beneath` opens without blocking, accepts only single-link regular files on the root device, refuses symlinks, and truncates only after those checks, but it cannot see a bind mount of the same device: the launcher must keep leased subtrees free of bind mounts and keep the root out of worker control. The tests check this helper; the proofs do not model a filesystem.
- A pending plan has no cancel step. A reader whose answers never match stays reserved for that plan; register more readers or start a new job.
- Secrets still cannot reach any worker. Opaque secret handles that the host injects at an approved destination remain future work.
- Databases from Stage 1 do not open under the Stage 2 schema.

## Verification status

Local verification checks 32 core named Lean theorems with 0 `sorry` and only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and matches 5,072 real SQLite broker states against the Lean model (4,800 calls with 47 dispatches, 80 views with 8 returns, 64 reader answers with 2 releases, 128 plan commits with 1 acceptance). All 74 adversarial, tampering, concurrency, endorsement-guard, crash-recovery, scope, Dual-LLM and read-channel scenarios pass. Each weakened check is caught: integrity 12 assertion failures, secrecy 6, scope 5, reader role 2, answer secrecy 1, read channel 1. The differential replay also fails on each Stage 2 weakening.

## License

[MIT](LICENSE)
