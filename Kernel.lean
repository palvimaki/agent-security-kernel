import Std

namespace Broker

inductive Principal where
  | operator | orchestrator (id : Nat) | worker (id : Nat) | external
  deriving DecidableEq, Repr

inductive Channel where | agent (p : Principal) | scratch (id : String)
  | memory (id : String) | summary (id : String) | message (id : String)
  | answer (p : Principal)  -- a reader's answer slot, apart from its input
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
  | read | write | shell | push | deploy | outbound | vault | log | prompt | quarantine
  deriving DecidableEq, Repr, Inhabited

-- Stage 2 scopes. Every endpoint owns one root segment. A subtree endpoint accepts any
-- canonical path under its lease scope; an exact endpoint accepts only the lease scope itself,
-- so the scope acts as a typed argument (one job, one thread, one model).
structure Endpoint where
  name : String
  root : String
  tool : Tool
  subtree : Bool
  deriving DecidableEq, Repr

def catalog : List Endpoint := [
  ⟨"workspace.read", "workspace", .read, true⟩, ⟨"worktree.write", "worktree", .write, true⟩,
  ⟨"shell.run", "job", .shell, false⟩, ⟨"git.push", "repo", .push, false⟩,
  ⟨"deploy", "service", .deploy, false⟩, ⟨"message.send", "channel", .outbound, false⟩,
  ⟨"secret.read", "vault", .vault, false⟩, ⟨"log.emit", "log", .log, false⟩,
  ⟨"prompt.send", "model", .prompt, false⟩, ⟨"quarantine.prompt", "model", .quarantine, false⟩]

def entry (name : String) : Option Endpoint := catalog.find? (·.name == name)
def subtree (name : String) : Bool := (entry name).any (·.subtree)

-- Canonical path segment: 1..64 ASCII characters from [A-Za-z0-9._-], not starting with a dot.
-- This rejects "", ".", "..", hidden names such as ".git", separators and percent escapes.
def safeChar (c : Char) : Bool := c.isAlphanum || c == '-' || c == '_' || c == '.'
def segOK (x : String) : Bool :=
  match x.toList with
  | [] => false
  | c :: cs => c != '.' && (c :: cs).all safeChar && decide (x.length ≤ 64)
def pathOK (path : List String) : Bool := decide (path.length ≤ 16) && path.all segOK

structure Action where
  name : String
  target : List String
  body : List UInt8
  deriving DecidableEq, Repr

def resolve (a : Action) : Option Tool :=
  match entry a.name with
  | some e => if pathOK a.target && a.target.head? == some e.root then some e.tool else none
  | none => none

def dataTool (t : Tool) := [Tool.write, .outbound, .log, .prompt, .quarantine].contains t
def active (p : Principal) := p != .external
-- Reader tools touch nothing outside the broker: a scoped read and a tool-free model call.
def readerTool (t : Tool) := t == .read || t == .quarantine
def privileged (t : Tool) := !readerTool t
def resultLabel : Tool → Label
  | .vault => ⟨false, true, false⟩
  | .read | .shell | .quarantine => ⟨true, false, false⟩
  | _ => clean

-- Authenticated decoding is a trusted boundary. Unissued/invalid leases decode to none.
structure Lease where
  serial : Nat
  holder : Principal
  name : String
  scope : List String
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

-- A plan is committed by a clean planner before its quarantined reader answers.
structure Plan where
  id : Nat
  owner : Principal
  reader : Principal
  options : List (List UInt8)
  deriving DecidableEq, Repr

structure State where
  labels  : Channel → Label
  leases  : List Lease
  gates   : List Gate
  spent   : List Nat
  readers : Principal → Bool
  values  : Channel → List UInt8
  plans   : List Plan
  choices : List (Nat × Nat)

def inScope (l : Lease) (a : Action) : Bool :=
  l.name == a.name && l.scope.isPrefixOf a.target && (subtree a.name || l.scope == a.target)

def leaseOK (p : Principal) (a : Action) (n : Nat) (l : Lease) : Bool :=
  active p && l.holder == p && inScope l a && decide (n < l.expiry)

-- Quarantined readers may use only reader tools; nobody else may use the quarantined model.
def roleOK (s : State) (p : Principal) (t : Tool) : Bool :=
  if s.readers p then readerTool t else t != .quarantine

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
    roleOK s p t && decide (a.body.length ≤ 65536) && (dataTool t || a.body.isEmpty) &&
      policy (s.labels (.agent p)) t (leaseOK p a n l) valid
  | _, _ => false

-- Delegation may only narrow: same endpoint, a scope under the parent scope, an earlier expiry.
def delegate (s : State) (p : Principal) (parent : Lease) (dst : Principal) (scope : List String)
    (n serial expiry : Nat) : Option Lease :=
  if active p && active dst && !s.readers p && !s.readers dst && s.leases.contains parent &&
     s.labels (.agent p) == clean && parent.holder == p &&
     parent.scope.isPrefixOf scope && (subtree parent.name || scope == parent.scope) &&
     pathOK scope && decide (n < expiry ∧ expiry ≤ parent.expiry) &&
     !(s.leases.any fun l => l.serial == serial) then
    some ⟨serial, dst, parent.name, scope, expiry⟩
  else none

-- An endorsement models a personal authenticated action on the separate operator UI.
def endorse (issuer : Principal) (s : State) (p : Principal) (a : Action)
    (n serial expiry : Nat) (l : Lease) : Option Gate :=
  match resolve a with
  | some t =>
    if issuer == .operator && s.leases.contains l && !s.readers p && roleOK s p t &&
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

-- Clearing the answer slot binds an answer to one plan: commit clears it, a release consumes it.
-- The reader's input slot is untouched.
def clearAnswer (s : State) (r : Principal) : Channel → List UInt8 :=
  fun c => if c = .answer r then [] else s.values c

-- A plan is pending until the broker records its one released answer.
def pending (s : State) (r : Principal) : Bool :=
  s.plans.any fun q => q.reader == r && !(s.choices.any fun c => c.1 == q.id)

-- Dual-LLM split. A clean, non-reader planner commits a short list of non-empty options for one
-- reader that has no other pending plan. The reader must answer after the commit.
def commit (s : State) (p : Principal) (pl : Plan) : Option State :=
  if active p && !s.readers p && s.readers pl.reader && pl.owner == p &&
     s.labels (.agent p) == clean && !pl.options.isEmpty && decide (pl.options.length ≤ 16) &&
     pl.options.all (fun o => !o.isEmpty && decide (o.length ≤ 1024)) &&
     !(s.plans.any fun q => q.id == pl.id) && !(s.choices.any fun c => c.1 == pl.id) &&
     !pending s pl.reader then
    some {s with plans := pl :: s.plans, values := clearAnswer s pl.reader}
  else none

def firstIndex {α : Type} [DecidableEq α] (x : α) : List α → Option Nat
  | [] => none
  | y :: ys => if y = x then some 0 else (firstIndex x ys).map (· + 1)

-- The broker, not the planner, compares the reader's bytes with the committed options and
-- releases only an index, once per plan, and consumes the answer. Labels, leases and gates do
-- not change.
def extract (s : State) (r : Principal) (id : Nat) : Option (State × Nat) :=
  match s.plans.find? (·.id == id) with
  | none => none
  | some pl =>
    if pl.reader == r && s.readers r && !(s.labels (.agent r)).secret &&
       !(s.labels (.agent r)).unknown && !(s.choices.any fun c => c.1 == id) then
      (firstIndex (s.values (.answer r)) pl.options).map
        fun i => ({s with choices := (id, i) :: s.choices, values := clearAnswer s r}, i)
    else none

-- The broker stores the result of an authorized quarantined model call in the answer slot.
def setAnswer (s : State) (r : Principal) (bytes : List UInt8) : State :=
  {s with values := fun c => if c = .answer r then bytes else s.values c}

-- Mediated read channel. A worker sees bytes only through the broker, only from its own slot or
-- a store record, never from a secret or unknown record, and takes the record's label first.
def viewable (p : Principal) : Channel → Bool
  | .agent q => q == p
  | .answer _ => false
  | _ => true

def view (s : State) (p : Principal) (ch : Channel) : State × Option (List UInt8) :=
  if active p && viewable p ch && !(s.labels ch).secret && !(s.labels ch).unknown then
    (mark s (.agent p) (join (s.labels ch) (s.labels (.agent p))), some (s.values ch))
  else (s, none)

-- Each constructor describes a broker transition. Denials are stuttering steps.
-- A transfer includes the producer's implicit control context even if its bytes are constant.
inductive Step : State → State → Prop where
  | ingest (s dst origin) : Step s (mark s dst origin)
  | transfer (s src dst writer) :
      Step s (mark s dst (join (s.labels src) (s.labels (.agent writer))))
  | invoke {s p a n l g t} (ok : decideCall s p a n l g = true) (tool : resolve a = some t) :
      Step s (stage s p g t)
  | delegate {s p parent dst scope n serial expiry child}
      (ok : delegate s p parent dst scope n serial expiry = some child) :
      Step s {s with leases := child :: s.leases}
  | endorse {issuer s p a n serial expiry l g}
      (ok : endorse issuer s p a n serial expiry l = some g) :
      Step s {s with gates := g :: s.gates}
  | commit {s p pl s'} (ok : commit s p pl = some s') : Step s s'
  | extract {s r id s' i} (ok : extract s r id = some (s', i)) : Step s s'
  | answer {s r a n l g} (ok : decideCall s r a n l g = true)
      (tool : resolve a = some .quarantine) (bytes) :
      Step s (setAnswer (stage s r g .quarantine) r bytes)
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

private theorem commitFrame {s p pl s'} (h : commit s p pl = some s') :
    s' = {s with plans := pl :: s.plans, values := clearAnswer s pl.reader} ∧
      s.labels (.agent p) = clean ∧ pl.owner = p ∧ s.readers p = false ∧
      (s.plans.any fun q => q.id == pl.id) = false ∧ (∀ o ∈ pl.options, o ≠ []) ∧
      s.readers pl.reader = true ∧ (s.choices.any fun c => c.1 == pl.id) = false := by
  unfold commit at h
  split at h
  · rename_i cond
    simp only [Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
               decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at cond
    refine ⟨rfl, by grind, by grind, by grind, by grind, fun o ho => ?_, by grind, by grind⟩
    have := cond.1.1.1.2 o ho
    intro hnil
    simp [hnil] at this
  · contradiction

private theorem firstIndex_spec {α : Type} [DecidableEq α] {x : α} :
    ∀ {xs : List α} {i : Nat}, firstIndex x xs = some i → ∃ h : i < xs.length, xs[i] = x
  | [], _, h => by simp [firstIndex] at h
  | y :: ys, i, h => by
    unfold firstIndex at h
    split at h
    · rename_i hy
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨by simp, hy⟩
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨j, hj, rfl⟩ := h
      obtain ⟨hlt, hget⟩ := firstIndex_spec hj
      exact ⟨by simp; omega, by simpa using hget⟩

private theorem extractFrame {s r id s' i} (h : extract s r id = some (s', i)) :
    ∃ pl, s.plans.find? (·.id == id) = some pl ∧ pl.reader = r ∧ s.readers r = true ∧
      (s.labels (.agent r)).secret = false ∧ (s.labels (.agent r)).unknown = false ∧
      (s.choices.any fun c => c.1 == id) = false ∧
      firstIndex (s.values (.answer r)) pl.options = some i ∧
      s' = {s with choices := (id, i) :: s.choices, values := clearAnswer s r} := by
  unfold extract at h
  split at h
  · contradiction
  · rename_i pl hfind
    split at h
    · rename_i cond
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨j, hj, rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at cond
      exact ⟨pl, hfind, by grind, by grind, by grind, by grind, by grind, hj, rfl⟩
    · contradiction

theorem stepMonotone {s s'} (h : Step s s') (ch) : Flows (s.labels ch) (s'.labels ch) := by
  cases h with
  | ingest => apply markMonotone
  | transfer => apply markMonotone
  | invoke => apply markMonotone
  | delegate => apply flows_refl
  | endorse => apply flows_refl
  | commit ok =>
    obtain ⟨rfl, _⟩ := commitFrame ok
    apply flows_refl
  | extract ok =>
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := extractFrame ok
    apply flows_refl
  | answer => apply markMonotone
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
  | @answer s r a n l g ok tool bytes => cases g <;> simp_all [setAnswer, stage, mark]
  | commit ok =>
    obtain ⟨rfl, _⟩ := commitFrame ok
    exact old
  | extract ok =>
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := extractFrame ok
    exact old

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
  ∃ r ∈ roots, l.name = r.name ∧ r.scope <+: l.scope ∧ l.expiry ≤ r.expiry

theorem taintedCannotDelegate {s p parent dst scope n serial expiry}
    (h : (s.labels (.agent p)).taint = true ∨ (s.labels (.agent p)).secret = true ∨
         (s.labels (.agent p)).unknown = true) :
    delegate s p parent dst scope n serial expiry = none := by
  unfold delegate
  have hne : (s.labels (.agent p) == clean) = false := by
    cases hl : s.labels (.agent p) with
    | mk ta se un =>
      simp [hl] at h
      rcases h with rfl | rfl | rfl <;> simp [clean]
  simp [hne]

theorem readerCannotDelegate {s p parent dst scope n serial expiry}
    (h : s.readers p = true ∨ s.readers dst = true) :
    delegate s p parent dst scope n serial expiry = none := by
  unfold delegate
  rcases h with h | h <;> simp [h]

theorem delegatedAuthorityAttenuation {roots s₀ s}
    (hinit : ∀ l ∈ s₀.leases, BoundedBy roots l) (path : Steps s₀ s) :
    ∀ l ∈ s.leases, BoundedBy roots l := by
  induction path with
  | refl => exact hinit
  | next _ st ih =>
    cases st with
    | ingest | transfer | invoke | endorse | answer | deny => exact ih
    | commit ok =>
      obtain ⟨rfl, _⟩ := commitFrame ok
      exact ih
    | extract ok =>
      obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := extractFrame ok
      exact ih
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
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hmem⟩, _⟩, _⟩, hpre⟩, _⟩, _⟩, ⟨_, hexp⟩⟩, _⟩ := cond
          have hpar := List.mem_of_elem_eq_true hmem
          rcases ih _ hpar with ⟨r, hr, hname, hscope, hrexp⟩
          refine ⟨r, hr, hname, hscope.trans ?_, Nat.le_trans hexp hrexp⟩
          exact (List.isPrefixOf_iff_prefix.mp hpre)
        · contradiction
      · exact ih l hold

-- Stage 2 scope theorems: an authorized target is canonical, lies under the lease scope, equals
-- it for exact endpoints, and therefore under the root lease of any delegation chain.

private theorem resolvePath {a t} (h : resolve a = some t) : pathOK a.target = true := by
  unfold resolve at h
  split at h
  · split at h
    · rename_i c
      simp only [Bool.and_eq_true] at c
      exact c.1
    · contradiction
  · contradiction

private theorem decideParts {s p a n l g} (h : decideCall s p a n (some l) g = true) :
    ∃ t, resolve a = some t ∧ roleOK s p t = true ∧ leaseOK p a n l = true := by
  cases ht : resolve a with
  | none => simp [decideCall, ht] at h
  | some t =>
    simp only [decideCall, ht, policy, Bool.and_eq_true] at h
    exact ⟨t, rfl, h.1.1.1, h.2.1.1.1.1⟩

theorem authorizedPathConfined {s p a n l g} (h : decideCall s p a n (some l) g = true) :
    l.scope <+: a.target ∧ (∀ x ∈ a.target, segOK x = true) ∧
      (subtree a.name = false → a.target = l.scope) := by
  obtain ⟨t, ht, _, hl⟩ := decideParts h
  have hp := resolvePath ht
  simp only [pathOK, Bool.and_eq_true, List.all_eq_true] at hp
  simp only [leaseOK, inScope, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hl
  obtain ⟨⟨_, ⟨⟨_, hpre⟩, hsub⟩⟩, _⟩ := hl
  refine ⟨List.isPrefixOf_iff_prefix.mp hpre, hp.2, fun hs => ?_⟩
  rcases hsub with hsub | hsub
  · simp [hs] at hsub
  · exact hsub.symm

theorem noTraversal {s p a n l g} (h : decideCall s p a n (some l) g = true) :
    ".." ∉ a.target ∧ "." ∉ a.target ∧ "" ∉ a.target := by
  have hseg := (authorizedPathConfined h).2.1
  refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
  · have := hseg _ hm; revert this; decide
  · have := hseg _ hm; revert this; decide
  · have := hseg _ hm; revert this; decide

theorem attenuatedPathWithinRoot {roots s p a n l g} (hb : BoundedBy roots l)
    (h : decideCall s p a n (some l) g = true) : ∃ r ∈ roots, r.scope <+: a.target := by
  obtain ⟨r, hr, _, hscope, _⟩ := hb
  exact ⟨r, hr, hscope.trans (authorizedPathConfined h).1⟩

-- Stage 2 Dual-LLM theorems.

theorem readerNoSideEffects {s p a n l g} (hr : s.readers p = true)
    (h : decideCall s p a n l g = true) : ∃ t, resolve a = some t ∧ readerTool t = true := by
  cases ht : resolve a with
  | none => simp [decideCall, ht] at h
  | some t =>
    cases l with
    | none => simp [decideCall, ht] at h
    | some cap =>
      simp only [decideCall, ht, roleOK, hr, ite_true, Bool.and_eq_true] at h
      exact ⟨t, rfl, h.1.1.1⟩

theorem quarantineReaderOnly {s p a n l g} (hr : s.readers p = false)
    (ht : resolve a = some .quarantine) : decideCall s p a n l g = false := by
  cases l <;> simp [decideCall, ht, roleOK, hr]

theorem endorseRefusesReader {issuer s p a n serial expiry l} (hr : s.readers p = true) :
    endorse issuer s p a n serial expiry l = none := by
  unfold endorse
  cases resolve a <;> simp [hr]

theorem commitRequiresClean {s p pl s'} (h : commit s p pl = some s') :
    s.labels (.agent p) = clean ∧ pl.owner = p ∧ s.readers p = false ∧ s'.labels = s.labels := by
  obtain ⟨rfl, hc, ho, hr, _⟩ := commitFrame h
  exact ⟨hc, ho, hr, rfl⟩

-- An answer given before a commit cannot be released for it: the reader must answer again.
theorem freshAnswerRequired {s p pl s₁} (hc : commit s p pl = some s₁) (r) :
    extract s₁ r pl.id = none := by
  obtain ⟨rfl, _, _, _, _, hne, _⟩ := commitFrame hc
  cases hx : extract {s with plans := pl :: s.plans, values := clearAnswer s pl.reader} r pl.id with
  | none => rfl
  | some res =>
    obtain ⟨pl', hfind, hreader, _, _, _, _, hidx, _⟩ := extractFrame hx
    simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq] at hfind
    subst hfind
    subst hreader
    obtain ⟨hi, hget⟩ := firstIndex_spec hidx
    simp only [clearAnswer, ite_true] at hget
    exact absurd hget (hne _ (List.getElem_mem hi))

private theorem stepKeepsPlan {s t} (h : Step s t) {id pl}
    (hf : s.plans.find? (·.id == id) = some pl) : t.plans.find? (·.id == id) = some pl := by
  cases h with
  | ingest | transfer | delegate | endorse | answer | deny => exact hf
  | invoke => exact hf
  | extract ok =>
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := extractFrame ok
    exact hf
  | @commit s p pl' s' ok =>
    obtain ⟨rfl, _, _, _, hfresh, _⟩ := commitFrame ok
    have hmem := List.mem_of_find?_eq_some hf
    have hid := List.find?_some hf
    simp only [beq_iff_eq] at hid
    have hne : (pl'.id == id) = false := by
      rw [List.any_eq_false] at hfresh
      have := hfresh pl hmem
      rw [beq_eq_false_iff_ne]
      intro heq
      exact this (by simp [hid, heq])
    simp [hne, hf]

private theorem stepsKeepPlan {s t} (path : Steps s t) {id pl}
    (hf : s.plans.find? (·.id == id) = some pl) : t.plans.find? (·.id == id) = some pl := by
  induction path with
  | refl => exact hf
  | next _ st ih => exact stepKeepsPlan st ih

theorem extractBounded {s r id s' i} (h : extract s r id = some (s', i)) :
    ∃ pl ∈ s.plans, pl.id = id ∧ pl.reader = r ∧
      ∃ hi : i < pl.options.length, pl.options[i] = s.values (.answer r) := by
  obtain ⟨pl, hfind, hreader, _, _, _, _, hidx, _⟩ := extractFrame h
  have hmem := List.mem_of_find?_eq_some hfind
  have hid := List.find?_some hfind
  simp only [beq_iff_eq] at hid
  exact ⟨pl, hmem, hid, hreader, firstIndex_spec hidx⟩

theorem extractPreservesAuthority {s r id s' i} (h : extract s r id = some (s', i)) :
    s'.labels = s.labels ∧ s'.leases = s.leases ∧ s'.gates = s.gates ∧ s'.spent = s.spent ∧
      s'.plans = s.plans ∧ s'.values (.answer r) = [] := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := extractFrame h
  exact ⟨rfl, rfl, rfl, rfl, rfl, by simp [clearAnswer]⟩

theorem extractRefusesSecretOrUnknown {s r id}
    (h : (s.labels (.agent r)).secret = true ∨ (s.labels (.agent r)).unknown = true) :
    extract s r id = none := by
  cases hx : extract s r id with
  | none => rfl
  | some res =>
    obtain ⟨_, _, _, _, hs, hu, _⟩ := extractFrame hx
    rcases h with h | h <;> simp_all

theorem extractOnce {s r id s' i} (h : extract s r id = some (s', i)) (r') :
    extract s' r' id = none := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := extractFrame h
  cases hx : extract {s with choices := (id, i) :: s.choices, values := clearAnswer s r} r' id with
  | none => rfl
  | some res =>
    obtain ⟨_, _, _, _, _, _, hc, _⟩ := extractFrame hx
    simp at hc

-- End-to-end Dual-LLM run: a planner commits while clean; after any later steps, a release
-- changes no label and gives only an index into the options that planner committed.
theorem dualLLMPlannerClean {s p pl s₁ s₂ r s₃ i} (hc : commit s p pl = some s₁)
    (path : Steps s₁ s₂) (hx : extract s₂ r pl.id = some (s₃, i)) :
    s.labels (.agent p) = clean ∧ s₃.labels = s₂.labels ∧ pl.reader = r ∧
      ∃ hi : i < pl.options.length, pl.options[i] = s₂.values (.answer r) := by
  obtain ⟨rfl, hclean, _⟩ := commitFrame hc
  have hf : (pl :: s.plans).find? (·.id == pl.id) = some pl := by simp
  have hkeep := stepsKeepPlan path hf
  obtain ⟨pl', hfind, hreader, _, _, _, _, hidx, rfl⟩ := extractFrame hx
  rw [hkeep] at hfind
  simp only [Option.some.injEq] at hfind
  subst hfind
  exact ⟨hclean, rfl, hreader, firstIndex_spec hidx⟩

private theorem firstIndex_complete {α : Type} [DecidableEq α] {x : α} :
    ∀ {xs : List α}, x ∈ xs → ∃ i, firstIndex x xs = some i
  | [], h => by simp at h
  | y :: ys, h => by
    unfold firstIndex
    split
    · exact ⟨0, rfl⟩
    · rename_i hy
      have hmem : x ∈ ys := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hy
        · exact h
      obtain ⟨i, hi⟩ := firstIndex_complete hmem
      exact ⟨i + 1, by simp [hi]⟩

private theorem decideClean {s p a n l g} (h : decideCall s p a n l g = true) :
    (s.labels (.agent p)).secret = false ∧ (s.labels (.agent p)).unknown = false := by
  cases ht : resolve a <;> cases l <;> simp_all [decideCall, policy]

-- The split is usable: after a commit, one authorized quarantined model call that returns a
-- committed option lets the broker release that option's index for the same plan.
theorem commitAnswerRelease {s p pl s₁ a n l g o} (hc : commit s p pl = some s₁)
    (call : decideCall s₁ pl.reader a n l g = true) (tool : resolve a = some .quarantine)
    (ho : o ∈ pl.options) :
    Step s₁ (setAnswer (stage s₁ pl.reader g .quarantine) pl.reader o) ∧
      ∃ s₂ i, extract (setAnswer (stage s₁ pl.reader g .quarantine) pl.reader o) pl.reader pl.id =
        some (s₂, i) ∧ pl.options[i]? = some o := by
  refine ⟨.answer call tool o, ?_⟩
  obtain ⟨hs, hu⟩ := decideClean call
  obtain ⟨rfl, _, _, _, _, _, hrd, hch⟩ := commitFrame hc
  simp only at hs hu
  obtain ⟨i, hi⟩ := firstIndex_complete ho
  obtain ⟨hlt, hget⟩ := firstIndex_spec hi
  let c := setAnswer (stage {s with plans := pl :: s.plans, values := clearAnswer s pl.reader}
    pl.reader g .quarantine) pl.reader o
  let s₂ : State := {c with choices := (pl.id, i) :: c.choices, values := clearAnswer c pl.reader}
  refine ⟨s₂, i, ?_, by simp [hlt, hget]⟩
  cases g <;> simp [s₂, c, extract, setAnswer, stage, mark, join, resultLabel, hrd, hs, hu, hch, hi]

-- Stage 2 mediated read theorems.

theorem viewConfinement {s p ch b} (h : (view s p ch).2 = some b) :
    b = s.values ch ∧ (s.labels ch).secret = false ∧ (s.labels ch).unknown = false ∧
      Flows (s.labels ch) ((view s p ch).1.labels (.agent p)) := by
  unfold view at h ⊢
  split at h
  · rename_i cond
    simp only [Option.some.injEq] at h
    split
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at cond
      refine ⟨h.symm, cond.1.2, cond.2, ?_⟩
      simp only [mark, ite_true]
      exact flows_trans (join_left _ _) (join_right _ _)
    · contradiction
  · contradiction

theorem viewRefusesSecretOrUnknown {s p ch}
    (h : (s.labels ch).secret = true ∨ (s.labels ch).unknown = true) : view s p ch = (s, none) := by
  unfold view
  rcases h with h | h <;> simp [h]

theorem viewStep (s p ch) : Step s (view s p ch).1 := by
  unfold view
  split
  · exact .transfer s ch (.agent p) p
  · exact .deny s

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
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hissuer, _⟩, _⟩, hrole⟩, hsec⟩, hunk⟩, hlen⟩, hdata⟩, hlease⟩,
        ⟨hexp, _⟩⟩, hnotspent⟩, _⟩ := cond
      have hgate : gateOK s p a n l ⟨serial, issuer, p, l.serial, a, expiry⟩ = true := by
        simp only [gateOK, hissuer, hexp, hnotspent, beq_self_eq_true, Bool.true_and,
                   decide_true, Bool.not_false]
      refine ⟨hissuer, hgate, ?_⟩
      simp [decideCall, ht, hlen, hdata, policy, hlease, hunk, hsec, hgate, hrole]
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
#print axioms Broker.authorizedPathConfined
#print axioms Broker.noTraversal
#print axioms Broker.attenuatedPathWithinRoot
#print axioms Broker.readerCannotDelegate
#print axioms Broker.readerNoSideEffects
#print axioms Broker.quarantineReaderOnly
#print axioms Broker.endorseRefusesReader
#print axioms Broker.commitRequiresClean
#print axioms Broker.freshAnswerRequired
#print axioms Broker.commitAnswerRelease
#print axioms Broker.extractBounded
#print axioms Broker.extractPreservesAuthority
#print axioms Broker.extractRefusesSecretOrUnknown
#print axioms Broker.extractOnce
#print axioms Broker.dualLLMPlannerClean
#print axioms Broker.viewConfinement
#print axioms Broker.viewRefusesSecretOrUnknown
#print axioms Broker.viewStep
