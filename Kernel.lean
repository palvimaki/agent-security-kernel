import Std

namespace Broker

inductive Principal where
  | operator | orchestrator (id : Nat) | worker (id : Nat) | external
  deriving DecidableEq, Repr

inductive Channel where | agent (p : Principal) | scratch (id : String)
  | memory (id : String) | summary (id : String) | message (id : String)
  deriving DecidableEq, Repr

-- Product of three two-point lattices. Unknown provenance is sticky.
structure Label where
  taint : Bool
  secret : Bool
  unknown : Bool
  deriving DecidableEq, Repr

def clean : Label := ⟨false, false, false⟩
def join (a b : Label) : Label :=
  ⟨a.taint || b.taint, a.secret || b.secret, a.unknown || b.unknown⟩
def Flows (a b : Label) : Prop :=
  (a.taint = true → b.taint = true) ∧
  (a.secret = true → b.secret = true) ∧ (a.unknown = true → b.unknown = true)

private theorem flows_refl (a : Label) : Flows a a := ⟨id, id, id⟩
private theorem flows_trans {a b c : Label} (h : Flows a b) (k : Flows b c) : Flows a c :=
  ⟨k.1 ∘ h.1, k.2.1 ∘ h.2.1, k.2.2 ∘ h.2.2⟩
private theorem join_left (a b : Label) : Flows a (join a b) := by unfold Flows join; grind
private theorem join_right (a b : Label) : Flows b (join a b) := by unfold Flows join; grind

inductive Tool where
  | read | write | shell | push | deploy | outbound | vault | log | prompt
  deriving DecidableEq, Repr, Inhabited

def catalog : List (String × String × Tool) := [
  ("workspace.read", "workspace/input", .read), ("worktree.write", "worktree/result", .write),
  ("shell.run", "job/check", .shell), ("git.push", "repo/review", .push),
  ("deploy", "service/staging", .deploy), ("message.send", "channel/review", .outbound),
  ("secret.read", "vault/service", .vault), ("log.emit", "log/job", .log),
  ("prompt.send", "model/worker", .prompt)]

structure Action where
  name : String
  target : String
  body : List UInt8
  deriving DecidableEq, Repr

def resolve (a : Action) : Option Tool :=
  (catalog.find? fun e => e.1 == a.name && e.2.1 == a.target).map fun e => e.2.2

def dataTool (t : Tool) := [Tool.write, .outbound, .log, .prompt].contains t
def active (p : Principal) := p != .external
def privileged (t : Tool) := t != .read
def resultLabel : Tool → Label
  | .vault => ⟨false, true, false⟩
  | .read | .shell => ⟨true, false, false⟩
  | _ => clean

-- Authenticated decoding is a trusted boundary. Unissued/invalid leases decode to none.
structure Lease where
  serial : Nat
  holder : Principal
  name : String
  target : String
  expiry : Nat
  deriving DecidableEq, Repr
structure Gate where
  serial : Nat
  issuer : Principal
  holder : Principal
  lease : Nat
  action : Action
  expiry : Nat
  deriving DecidableEq, Repr
inductive Presented where | absent | invalid | signed (g : Gate)
  deriving DecidableEq, Repr

structure State where
  labels : Channel → Label
  leases : List Lease
  gates  : List Gate
  spent  : List Nat

def leaseOK (p : Principal) (a : Action) (n : Nat) (l : Lease) : Bool :=
  active p && l.holder == p && l.name == a.name && l.target == a.target && decide (n < l.expiry)

def gateOK (s : State) (p : Principal) (a : Action) (n : Nat) (l : Lease) (g : Gate) : Bool :=
  g.issuer == .operator && g.holder == p && g.lease == l.serial && g.action == a &&
  decide (n < g.expiry) && !s.spent.contains g.serial

def policy (lab : Label) (t : Tool) (validLease : Bool) (gate : Option Bool) : Bool :=
  validLease && !lab.unknown && !lab.secret && gate != some false &&
  (!(lab.taint && privileged t) || gate == some true)

def decideCall (s : State) (p : Principal) (a : Action) (n : Nat)
    (lease : Option Lease) (gate : Presented) : Bool :=
  match resolve a, lease with
  | some t, some l =>
    let valid := match gate with
      | .absent => none | .invalid => some false | .signed g => some (gateOK s p a n l g)
    decide (a.body.length ≤ 65536) && (dataTool t || a.body.isEmpty) &&
      policy (s.labels (.agent p)) t (leaseOK p a n l) valid
  | _, _ => false

-- Computable delegation and endorsement integrated into the live State/Step machine.
def delegate (s : State) (p : Principal) (parent : Lease) (dst : Principal)
    (n serial expiry : Nat) : Option Lease :=
  if active p && active dst && s.leases.contains parent &&
     s.labels (.agent p) == clean && parent.holder == p &&
     decide (n < expiry ∧ expiry ≤ parent.expiry) &&
     !(s.leases.any fun l => l.serial == serial) then
    some ⟨serial, dst, parent.name, parent.target, expiry⟩
  else none

-- An endorsement models a personal authenticated action on the separate operator UI.
def endorse (issuer : Principal) (s : State) (p : Principal) (a : Action)
    (n serial expiry : Nat) (l : Lease) : Option Gate :=
  match resolve a with
  | some t =>
    if issuer == .operator && s.leases.contains l &&
       !(s.labels (.agent p)).secret && !(s.labels (.agent p)).unknown &&
       decide (a.body.length ≤ 65536) && (dataTool t || a.body.isEmpty) &&
       leaseOK p a n l && decide (n < expiry ∧ expiry ≤ l.expiry) &&
       !s.spent.contains serial && !(s.gates.any fun g => g.serial == serial) then
      some ⟨serial, issuer, p, l.serial, a, expiry⟩
    else none
  | none => none

def mark (s : State) (dst : Channel) (v : Label) : State :=
  {s with labels := fun ch => if ch = dst then join (s.labels ch) v else s.labels ch}

def stage (s : State) (p : Principal) (g : Presented) (t : Tool) : State :=
  {mark s (.agent p) (resultLabel t) with spent := match g with
    | .signed token => token.serial :: s.spent | _ => s.spent}

-- Each constructor describes a broker transition. Denials are stuttering steps.
-- A transfer includes the producer's implicit control context even if its bytes are constant.
inductive Step : State → State → Prop where
  | ingest (s dst origin) : Step s (mark s dst origin)
  | transfer (s src dst writer) :
      Step s (mark s dst (join (s.labels src) (s.labels (.agent writer))))
  | invoke {s p a n l g t} (ok : decideCall s p a n l g = true) (tool : resolve a = some t) :
      Step s (stage s p g t)
  | delegate {s p parent dst n serial expiry child}
      (ok : delegate s p parent dst n serial expiry = some child) :
      Step s {s with leases := child :: s.leases}
  | endorse {issuer s p a n serial expiry l g}
      (ok : endorse issuer s p a n serial expiry l = some g) :
      Step s {s with gates := g :: s.gates}
  | deny (s) : Step s s

inductive Steps : State → State → Prop where
  | refl (s) : Steps s s
  | next {s t u} (path : Steps s t) (step : Step t u) : Steps s u

-- Causal paths can interleave arbitrary other steps, re-writes, delegations and invocations.
inductive Path : State → Channel → State → Channel → Prop where
  | here (s ch) : Path s ch s ch
  | wait {s a t b u} (path : Path s a t b) (h : Step t u) : Path s a u b
  | hop {s a t b} (path : Path s a t b) (dst writer) :
      Path s a (mark t dst (join (t.labels b) (t.labels (.agent writer)))) dst
  | control {s a t writer} (path : Path s a t (.agent writer)) (src dst) :
      Path s a (mark t dst (join (t.labels src) (t.labels (.agent writer)))) dst

-- Core authorization, monotonicity, and confinement theorems.

theorem noTaintedEscalation {s p a n l g t} (ht : resolve a = some t)
    (hp : privileged t = true) (hx : (s.labels (.agent p)).taint = true)
    (h : decideCall s p a n l g = true) :
    ∃ cap token, l = some cap ∧ g = .signed token ∧ gateOK s p a n cap token = true ∧
      leaseOK p a n cap = true := by
  cases l with
  | none => simp [decideCall, ht] at h
  | some cap =>
    cases g with
    | absent => simp [decideCall, ht, policy, hp, hx] at h
    | invalid => simp [decideCall, ht, policy, hp, hx] at h
    | signed token =>
      simp [decideCall, ht, policy, hp, hx, Bool.and_eq_true] at h
      exact ⟨cap, token, rfl, rfl, by grind, by grind⟩

theorem secretConfinement {s p a n l g} (h : (s.labels (.agent p)).secret = true) :
    decideCall s p a n l g = false := by
  cases ht : resolve a <;> cases l <;> simp [decideCall, ht, policy, h]

private theorem markMonotone (s dst v ch) : Flows (s.labels ch) ((mark s dst v).labels ch) := by
  simp only [mark]; split <;> first | apply join_left | apply flows_refl

theorem stepMonotone {s s'} (h : Step s s') (ch) : Flows (s.labels ch) (s'.labels ch) := by
  cases h with
  | ingest => apply markMonotone
  | transfer => apply markMonotone
  | invoke => apply markMonotone
  | delegate => apply flows_refl
  | endorse => apply flows_refl
  | deny => apply flows_refl

theorem multiHopConfinement {s a t b} (h : Path s a t b) : Flows (s.labels a) (t.labels b) := by
  induction h with
  | here => apply flows_refl
  | wait _ st ih => exact flows_trans ih (stepMonotone st _)
  | hop _ dst writer ih =>
    simp only [mark, ite_true]
    exact flows_trans ih (flows_trans (join_left _ _) (join_right _ _))
  | control _ src dst ih =>
    simp only [mark, ite_true]
    exact flows_trans ih (flows_trans (join_right _ _) (join_right _ _))

theorem writerConfinement (s src dst writer) :
    Flows (s.labels (.agent writer))
      ((mark s dst (join (s.labels src) (s.labels (.agent writer)))).labels dst) := by
  simp only [mark, ite_true]
  exact flows_trans (join_right _ _) (join_right _ _)

theorem causalPrivilegeConfinement {s src u p a n l g t} (path : Path s src u (.agent p))
    (externalInput : (s.labels src).taint = true) (ht : resolve a = some t)
    (hp : privileged t = true) (ok : decideCall u p a n l g = true) :
    ∃ cap token, l = some cap ∧ g = .signed token ∧ gateOK u p a n cap token = true ∧
      leaseOK p a n cap = true :=
  noTaintedEscalation ht hp ((multiHopConfinement path).1 externalInput) ok

theorem causalSecretConfinement {s src u p} (path : Path s src u (.agent p))
    (secretInput : (s.labels src).secret = true) (a n l g) :
    decideCall u p a n l g = false :=
  secretConfinement ((multiHopConfinement path).2.1 secretInput)

-- Replay prevention across arbitrary modeled transition sequences.

private theorem spentMonotone {s t} (h : Step s t) {i} (old : i ∈ s.spent) : i ∈ t.spent := by
  cases h with
  | ingest | transfer | delegate | endorse | deny => exact old
  | @invoke s p a n l g t ok tool => cases g <;> simp_all [stage, mark]

private theorem spentDenies {s p a n l g} (h : g.serial ∈ s.spent) :
    decideCall s p a n l (.signed g) = false := by
  cases ht : resolve a <;> cases l <;> simp [decideCall, ht, policy, gateOK, h]

theorem spentPersists {s t} (path : Steps s t) {i} (h : i ∈ s.spent) : i ∈ t.spent := by
  induction path with
  | refl => exact h
  | next _ st ih => exact spentMonotone st ih

theorem consumedCannotReplay {s p gate tool later} (path : Steps (stage s p (.signed gate) tool) later)
    (q a n l) : decideCall later q a n l (.signed gate) = false :=
  spentDenies (spentPersists path (by simp [stage]))

-- Connected delegation confinement & root-authority attenuation over Steps.

def BoundedBy (roots : List Lease) (l : Lease) : Prop :=
  ∃ r ∈ roots, l.name = r.name ∧ l.target = r.target ∧ l.expiry ≤ r.expiry

theorem taintedCannotDelegate {s p parent dst n serial expiry}
    (h : (s.labels (.agent p)).taint = true ∨ (s.labels (.agent p)).secret = true ∨
         (s.labels (.agent p)).unknown = true) :
    delegate s p parent dst n serial expiry = none := by
  unfold delegate
  have hne : (s.labels (.agent p) == clean) = false := by
    cases hl : s.labels (.agent p) with
    | mk ta se un =>
      simp [hl] at h
      rcases h with rfl | rfl | rfl <;> simp [clean]
  simp [hne]

theorem delegatedAuthorityAttenuation {roots s₀ s}
    (hinit : ∀ l ∈ s₀.leases, BoundedBy roots l) (path : Steps s₀ s) :
    ∀ l ∈ s.leases, BoundedBy roots l := by
  induction path with
  | refl => exact hinit
  | next _ st ih =>
    cases st with
    | ingest | transfer | invoke | endorse | deny => exact ih
    | delegate ok =>
      intro l hl
      simp only [List.mem_cons] at hl
      rcases hl with rfl | hold
      · unfold delegate at ok
        split at ok
        · rename_i cond
          simp only [Option.some.injEq] at ok
          subst ok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at cond
          have hpar := List.mem_of_elem_eq_true cond.1.1.1.1.2
          rcases ih _ hpar with ⟨r, hr, hname, htarget, hexp⟩
          exact ⟨r, hr, hname, htarget, Nat.le_trans cond.1.2.2 hexp⟩
        · contradiction
      · exact ih l hold

-- Endorsement soundness and safety, connected directly to gateOK and decideCall.

theorem endorseSoundness {issuer s p a n serial expiry l g}
    (h : endorse issuer s p a n serial expiry l = some g) :
    issuer = .operator ∧ gateOK s p a n l g = true ∧
      decideCall s p a n (some l) (.signed g) = true := by
  unfold endorse at h
  cases ht : resolve a with
  | none => simp [ht] at h
  | some tool =>
    simp only [ht] at h
    split at h
    · rename_i cond
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at cond
      have hissuer : issuer = .operator := cond.1.1.1.1.1.1.1.1.1
      have hsec : (s.labels (.agent p)).secret = false := cond.1.1.1.1.1.1.1.2
      have hunk : (s.labels (.agent p)).unknown = false := cond.1.1.1.1.1.1.2
      have hlen : a.body.length ≤ 65536 := cond.1.1.1.1.1.2
      have hdata : (dataTool tool || a.body.isEmpty) = true := cond.1.1.1.1.2
      have hlease : leaseOK p a n l = true := cond.1.1.1.2
      have hexp : n < expiry := cond.1.1.2.1
      have hnotspent : s.spent.contains serial = false := cond.1.2
      have hgate : gateOK s p a n l ⟨serial, issuer, p, l.serial, a, expiry⟩ = true := by
        simp only [gateOK, hissuer, hexp, hnotspent, beq_self_eq_true, Bool.true_and,
                   decide_true, Bool.not_false]
      refine ⟨hissuer, hgate, ?_⟩
      simp [decideCall, ht, hlen, hdata, policy, hlease, hunk, hsec, hgate]
    · contradiction

theorem endorseRefusesSecretOrUnknown {issuer s p a n serial expiry l}
    (h : (s.labels (.agent p)).secret = true ∨ (s.labels (.agent p)).unknown = true) :
    endorse issuer s p a n serial expiry l = none := by
  unfold endorse
  cases ht : resolve a with
  | none => rfl
  | some tool =>
    rcases h with hs | hu
    · simp [hs]
    · simp [hu]

-- Public dispatch boundary: an emitted action implies authorization succeeded.

def dispatch (s : State) (p : Principal) (a : Action) (n : Nat) (l : Option Lease)
    (g : Presented) : State × Option Action :=
  match resolve a with
  | some t => if decideCall s p a n l g then (stage s p g t, some a) else (s, none)
  | none => (s, none)

theorem effectRequiresAuthorization {s p a n l g observed}
    (h : (dispatch s p a n l g).2 = some observed) :
    observed = a ∧ decideCall s p a n l g = true := by
  cases ht : resolve a <;> cases ok : decideCall s p a n l g <;> simp_all [dispatch]

end Broker

-- Core inductive and architectural theorems verified against standard Lean axioms only.
#print axioms Broker.noTaintedEscalation
#print axioms Broker.secretConfinement
#print axioms Broker.stepMonotone
#print axioms Broker.multiHopConfinement
#print axioms Broker.writerConfinement
#print axioms Broker.causalPrivilegeConfinement
#print axioms Broker.causalSecretConfinement
#print axioms Broker.spentPersists
#print axioms Broker.consumedCannotReplay
#print axioms Broker.taintedCannotDelegate
#print axioms Broker.delegatedAuthorityAttenuation
#print axioms Broker.endorseSoundness
#print axioms Broker.endorseRefusesSecretOrUnknown
#print axioms Broker.effectRequiresAuthorization
