import Std

namespace Broker

inductive Principal where
  | founder | orchestrator (id : Nat) | worker (id : Nat) | external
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

theorem flows_refl (a : Label) : Flows a a := ⟨id, id, id⟩
theorem flows_trans {a b c : Label} (h : Flows a b) (k : Flows b c) : Flows a c :=
  ⟨k.1 ∘ h.1, k.2.1 ∘ h.2.1, k.2.2 ∘ h.2.2⟩
theorem join_left (a b : Label) : Flows a (join a b) := by unfold Flows join; grind
theorem join_right (a b : Label) : Flows b (join a b) := by unfold Flows join; grind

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
  spent : List Nat

def leaseOK (p : Principal) (a : Action) (n : Nat) (l : Lease) : Bool :=
  active p && l.holder == p && l.name == a.name && l.target == a.target && decide (n < l.expiry)
def gateOK (s : State) (p : Principal) (a : Action) (n : Nat) (l : Lease) (g : Gate) : Bool :=
  g.issuer == .founder && g.holder == p && g.lease == l.serial && g.action == a &&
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

-- Two runs can differ in every payload byte, token, lease and destination.
theorem secretPayloadIndependence {s₁ s₂ p₁ p₂} (x : (s₁.labels (.agent p₁)).secret = true)
    (y : (s₂.labels (.agent p₂)).secret = true) (a b n m l k g f) :
    decideCall s₁ p₁ a n l g = decideCall s₂ p₂ b m k f := by
  rw [secretConfinement x, secretConfinement y]

theorem unknownOriginDenies {s p a n l g} (h : (s.labels (.agent p)).unknown = true) :
    decideCall s p a n l g = false := by
  cases ht : resolve a <;> cases l <;> simp [decideCall, ht, policy, h]
theorem unknownToolDenies {s p a n l g} (h : resolve a = none) :
    decideCall s p a n l g = false := by simp [decideCall, h]
theorem badLeaseDenies (s p a n g) : decideCall s p a n none g = false := by
  cases h : resolve a <;> simp [decideCall, h]
theorem badGateDenies (s p a n l) : decideCall s p a n l .invalid = false := by
  cases h : resolve a <;> cases l <;> simp [decideCall, h, policy]
theorem expiredLeaseDenies {s p a n l g} (h : l.expiry ≤ n) :
    decideCall s p a n (some l) g = false := by
  cases ht : resolve a <;> simp [decideCall, ht, policy, leaseOK, Nat.not_lt.mpr h]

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
  | deny (s) : Step s s

theorem markMonotone (s dst v ch) : Flows (s.labels ch) ((mark s dst v).labels ch) := by
  simp only [mark]; split <;> first | apply join_left | apply flows_refl

theorem stepMonotone {s s'} (h : Step s s') (ch) : Flows (s.labels ch) (s'.labels ch) := by
  cases h with
  | ingest => apply markMonotone
  | transfer => apply markMonotone
  | invoke => apply markMonotone
  | deny => apply flows_refl

-- Causal paths can interleave arbitrary other steps, re-writes and invocations.
inductive Path : State → Channel → State → Channel → Prop where
  | here (s ch) : Path s ch s ch
  | wait {s a t b u} (path : Path s a t b) (h : Step t u) : Path s a u b
  | hop {s a t b} (path : Path s a t b) (dst writer) :
      Path s a (mark t dst (join (t.labels b) (t.labels (.agent writer)))) dst

  | control {s a t writer} (path : Path s a t (.agent writer)) (src dst) :
      Path s a (mark t dst (join (t.labels src) (t.labels (.agent writer)))) dst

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

theorem spentMonotone {s t} (h : Step s t) {i} (old : i ∈ s.spent) : i ∈ t.spent := by
  cases h with
  | ingest | transfer | deny => exact old
  | @invoke p a n l g t ok tool => cases g <;> simp_all [stage, mark]

theorem spentDenies {s p a n l g} (h : g.serial ∈ s.spent) :
    decideCall s p a n l (.signed g) = false := by
  cases ht : resolve a <;> cases l <;> simp [decideCall, ht, policy, gateOK, h]

theorem consumeOnUse (s p g t) : g.serial ∈ (stage s p (.signed g) t).spent := by
  simp [stage]

-- Only the trusted control plane mints root leases. Delegation has no endorsement path.
inductive Delegates (s : State) (n : Nat) (parent child : Lease) : Prop where
  | issue (fresh : parent.serial ≠ child.serial) (fromAgent : active parent.holder = true)
      (toAgent : active child.holder = true) (context : s.labels (.agent parent.holder) = clean)
      (sameTool : child.name = parent.name) (sameTarget : child.target = parent.target)
      (live : n < child.expiry) (shorter : child.expiry ≤ parent.expiry) : Delegates s n parent child

inductive Chain : Lease → Lease → Prop where
  | root (l) : Chain l l
  | next {root p c s n} (path : Chain root p) (grant : Delegates s n p c) : Chain root c

theorem authorityAttenuation {a b} (h : Chain a b) :
    b.name = a.name ∧ b.target = a.target ∧ b.expiry ≤ a.expiry := by
  induction h with
  | root => simp
  | next path grant ih => cases grant; grind

theorem gateBindsAction {s p a n l g} (ok : gateOK s p a n l g = true) :
    g.issuer = .founder ∧ g.holder = p ∧ g.lease = l.serial ∧ g.action = a ∧
    n < g.expiry ∧ g.serial ∉ s.spent := by simpa [gateOK, and_assoc] using ok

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

-- A public execution event is emitted only by this reference monitor. Private operations
-- above are memory transitions; the atomic reservation precedes the trusted backend.
def dispatch (s : State) (p : Principal) (a : Action) (n : Nat) (l : Option Lease)
    (g : Presented) : State × Option Action :=
  match resolve a with
  | some t => if decideCall s p a n l g then (stage s p g t, some a) else (s, none)
  | none => (s, none)

theorem effectRequiresAuthorization {s p a n l g observed}
    (h : (dispatch s p a n l g).2 = some observed) :
    observed = a ∧ decideCall s p a n l g = true := by
  cases ht : resolve a <;> cases ok : decideCall s p a n l g <;> simp_all [dispatch]

-- An issuance models a personal authenticated action on the separate Founder port.
def endorse (issuer : Principal) (s : State) (p : Principal) (a : Action)
    (n serial expiry : Nat) (l : Lease) : Option Gate :=
  if issuer == .founder && !(s.labels (.agent p)).secret && !(s.labels (.agent p)).unknown &&
     leaseOK p a n l && decide (n < expiry ∧ expiry ≤ l.expiry) then
    some ⟨serial, issuer, p, l.serial, a, expiry⟩
  else none

theorem onlyFounderEndorses {issuer s p a n serial expiry l g}
    (h : endorse issuer s p a n serial expiry l = some g) :
    issuer = .founder ∧ g.action = a ∧ g.holder = p ∧ g.lease = l.serial := by
  unfold endorse at h
  split at h <;> simp_all <;> grind

inductive Steps : State → State → Prop where
  | refl (s) : Steps s s
  | next {s t u} (path : Steps s t) (step : Step t u) : Steps s u

theorem spentPersists {s t} (path : Steps s t) {i} (h : i ∈ s.spent) : i ∈ t.spent := by
  induction path with
  | refl => exact h
  | next _ st ih => exact spentMonotone st ih

theorem consumedCannotReplay {s p gate tool later} (path : Steps (stage s p (.signed gate) tool) later)
    (q a n l) : decideCall later q a n l (.signed gate) = false :=
  spentDenies (spentPersists path (consumeOnUse s p gate tool))

theorem invalidSignedDenies {s p a n l g} (h : gateOK s p a n l g = false) :
    decideCall s p a n (some l) (.signed g) = false := by
  cases ht : resolve a <;> simp [decideCall, ht, policy, h]

end Broker

#print axioms Broker.noTaintedEscalation
#print axioms Broker.multiHopConfinement
#print axioms Broker.writerConfinement
#print axioms Broker.secretConfinement
#print axioms Broker.secretPayloadIndependence
#print axioms Broker.unknownOriginDenies
#print axioms Broker.unknownToolDenies
#print axioms Broker.badLeaseDenies
#print axioms Broker.expiredLeaseDenies
#print axioms Broker.badGateDenies
#print axioms Broker.consumeOnUse
#print axioms Broker.spentMonotone
#print axioms Broker.spentDenies
#print axioms Broker.authorityAttenuation

#print axioms Broker.gateBindsAction
#print axioms Broker.causalPrivilegeConfinement
#print axioms Broker.causalSecretConfinement

#print axioms Broker.effectRequiresAuthorization
#print axioms Broker.onlyFounderEndorses

#print axioms Broker.consumedCannotReplay
#print axioms Broker.invalidSignedDenies
