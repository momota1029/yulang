import Goal.Lexical
import Goal.SubtypeWitness
import Goal.PaletteWalk
import Goal.ProjectionGraph
import Goal.SharedInferenceWitness
import Goal.BottomCertificateC711
import Goal.FiniteGraphPacket
import Goal.ProducerBranchBounds
import Goal.JoinCallableProposal
import Goal.GraphNormalize
import Goal.FiniteTypeSyntax
import Goal.FiniteTreeDecision

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.LexicalWitness

open Lexical

private def anyModel {n : Nat} : Assignment n := fun _ _ => .any

private def setFunction {n : Nat} (a : Assignment n) (key : Fin n)
    (fn : MonoTy) : Assignment n :=
  fun p i => if i = key then
    match p with
    | .producer => fn
    | .demand => .never
  else a p i

private theorem setFunction_compatible {n : Nat} (a : Assignment n) (key : Fin n)
    (fn : MonoTy) (compatible : Intro.Compatible a) : Intro.Compatible (setFunction a key fn) := by
  intro i casts k q held
  by_cases same : i = key
  · simp [setFunction, same]
    exact FunctionOrder.neverProbe casts k q
  · simp [setFunction, same] at held ⊢
    exact compatible i casts k q held

/-- One source-directed witness proposal: a variable required to be callable
is instantiated with that particular arrow. Its demand view can be bottom.
This is a witness construction, not a restriction on the represented models. -/
def step {n : Nat} (a : Assignment n) : Bound (Fin n) → Assignment n
  | .subtype (.param name) (.arrow input output) =>
    setFunction a name (.arrow (input.subst a) (output.subst a))
  | .subtype (.param name) (.record (.cons label payload .nil)) =>
    setFunction a name (.record (.cons label (payload.subst a) .nil))
  | .subtype (.param name) (.nominal family) =>
    setFunction a name (.nominal family)
  | _ => a

private theorem step_compatible {n : Nat} (a : Assignment n) (b : Bound (Fin n))
    (good : Intro.Compatible a) : Intro.Compatible (step a b) := by
  unfold step
  split
  · exact setFunction_compatible _ _ _ good
  · exact setFunction_compatible _ _ _ good
  · exact setFunction_compatible _ _ _ good
  · exact good

private theorem passes_compatible {n : Nat} (bs : List (Bound (Fin n)))
    (a : Assignment n) (ok : Intro.Compatible a) :
    Intro.Compatible (bs.foldl step a) := by
  induction bs generalizing a with
  | nil => exact ok
  | cons b bs ih => exact ih _ (step_compatible a b ok)

/-- The finite pass is bounded by the number of generated source constraints.
The subsequent independent check is decisive only for the proposed assignment. -/
def proposal (scheme : Scheme) : Assignment scheme.parameters :=
  scheme.bounds.reverse.foldl step anyModel

def checks {n : Nat} (a : Assignment n) : Bound (Fin n) → Bool
  | .subtype p q => SubtypeWitness.check (p.subst a) (q.subst a)
  | .accepts p d => Apply.checkDemand (p.subst a) (d.subst a)

theorem checks_sound {n : Nat} (a : Assignment n) (b : Bound (Fin n))
    (ok : checks a b = true) : Apply.Holds a b := by
  cases b with
  | subtype p q => exact SubtypeWitness.check_sound _ _ ok
  | accepts p d => exact Apply.checkDemand_sound _ _ ok


private def install {n : Nat} (a : Assignment n) (key : Fin n)
    (input : Demand) (output : MonoTy) : Assignment n :=
  fun p i => if i = key then
    match p with
    | .producer => output
    | .demand => input
  else a p i

private theorem install_ok {n : Nat} (a : Assignment n) (key : Fin n)
    (input : Demand) (output : MonoTy) (coherent : Intro.Compatible a)
    (correct : ∀ (casts : CastTable) (depth : Nat) (q : Probe),
      q.holdsAt casts depth output → q.holdsAt casts depth input) :
    Intro.Compatible (install a key input output) := by
  intro i casts k q h
  by_cases same : i = key
  · simp [install,same] at h ⊢
    exact correct casts k q h
  · simp [install,same] at h ⊢
    exact coherent i casts k q h

private theorem coversAny (input : Demand) (casts : CastTable) (depth : Nat) (q : Probe)
    (h : q.holdsAt casts depth (.any : MonoTy)) : q.holdsAt casts depth input := by
  cases depth <;> cases q <;> simp_all [Probe.holdsAt,Probe.step]

private def retainCallable {n : Nat} (a : Assignment n) (shape : Ty (Fin n) .producer)
    (callable : MonoTy) : Assignment n :=
  match shape with
  | .param i => install a i (PolarView.demandView callable) callable
  | _ => a

private theorem retainCallable_ok {n : Nat} (a : Assignment n) (shape : Ty (Fin n) .producer)
    (callable : MonoTy) (coherent : Intro.Compatible a) :
    Intro.Compatible (retainCallable a shape callable) := by
  unfold retainCallable
  split
  · exact install_ok _ _ _ _ coherent (PolarView.demandView_guarantees _)
  · exact coherent

/-- Copy the input and output of an already instantiated callable into the
fresh call slots. The later constraint check, not this heuristic, licenses the result. -/
def feedArrow {n : Nat} (a : Assignment n) : Bound (Fin n) → Assignment n
  | .subtype f (.arrow (.param ik) (.param ok)) =>
    match f.subst a with
    | .arrow actual out =>
      let keep := retainCallable a f (.arrow actual out)
      install (install keep ik actual .any) ok (PolarView.demandView out) out
    | _ => a
  | .subtype f (.record (.cons label (.param needed) .nil)) =>
    match f.subst a with
    | .record fields =>
      match CastExtension.fieldAt fields label with
      | some visible =>
        install (retainCallable a f (.record fields)) needed (PolarView.demandView visible) visible
      | none => a
    | _ => a
  | _ => a

private theorem feedArrow_ok {n : Nat} (a : Assignment n) (bound : Bound (Fin n))
    (coherent : Intro.Compatible a) : Intro.Compatible (feedArrow a bound) := by
  unfold feedArrow
  split
  · split
    · exact install_ok _ _ _ _ (install_ok _ _ _ _
        (retainCallable_ok _ _ _ coherent) (coversAny _))
        (PolarView.demandView_guarantees _)
    · exact coherent
  · split
    · split
      · exact install_ok _ _ _ _ (retainCallable_ok _ _ _ coherent) (PolarView.demandView_guarantees _)
      · exact coherent
    · exact coherent
  · exact coherent

/-- Propagate a concrete output demand through an input producer template.
Some intersections or scope correlations can require a different solution:
the proposal must pass the complete closed demand check on its final values. -/
private def pushDemandFor {n : Nat} :
    Nat → Assignment n → Ty (Fin n) .producer → Demand → Assignment n
  | 0, a, _, _ => a
  | fuel+1, a, p, d =>
    match p,d with
    | .param i, demand =>
      let value := PolarView.producerView demand
      install a i (PolarView.demandView value) value
    | .arrow _ result, .arrow _ demanded => pushDemandFor fuel a result demanded
    | .union left right, target =>
      pushDemandFor fuel (pushDemandFor fuel a left target) right target
    | _, _ => a

def pushDemand {n : Nat} (a : Assignment n)
    (p : Ty (Fin n) .producer) (d : Demand) : Assignment n :=
  pushDemandFor (GroundCheck.nodeCount p) a p d

private theorem pushDemandFor_ok {n : Nat} (fuel : Nat) (a : Assignment n)
    (p : Ty (Fin n) .producer) (d : Demand) (coherent : Intro.Compatible a) :
    Intro.Compatible (pushDemandFor fuel a p d) := by
  induction fuel generalizing a p d with
  | zero => exact coherent
  | succ fuel ih =>
    unfold pushDemandFor
    split <;> first
    | exact coherent
    | exact install_ok _ _ _ _ coherent (PolarView.demandView_guarantees _)
    | exact ih _ _ _ coherent
    | exact ih _ _ _ (ih _ _ _ coherent)

private theorem pushDemand_ok {n : Nat} (a : Assignment n)
    (p : Ty (Fin n) .producer) (d : Demand) (coherent : Intro.Compatible a) :
    Intro.Compatible (pushDemand a p d) :=
  pushDemandFor_ok _ _ _ _ coherent

def feedArgument {n : Nat} (a : Assignment n) : Bound (Fin n) → Assignment n
  | .accepts p d => pushDemand a p (d.subst a)
  | _ => a

private theorem feedArgument_ok {n : Nat} (a : Assignment n) (b : Bound (Fin n))
    (coherent : Intro.Compatible a) : Intro.Compatible (feedArgument a b) := by
  cases b with
  | subtype => exact coherent
  | accepts p d => exact pushDemand_ok a p (d.subst a) coherent

private theorem fold_ok {n : Nat} (update : Assignment n → Bound (Fin n) → Assignment n)
    (safe : ∀ a b, Intro.Compatible a → Intro.Compatible (update a b))
    (todo : List (Bound (Fin n))) (a : Assignment n) (good : Intro.Compatible a) :
    Intro.Compatible (todo.foldl update a) := by
  induction todo generalizing a with
  | nil => exact good
  | cons b bs ih => exact ih _ (safe _ _ good)

/-- A second finite witness proposal, propagating actual callable domains
before specializing argument views. It never replaces an already valid first
witness, and it supplies no extra premise to the returned instance relation. -/
def guidedProposal (scheme : Scheme) : Assignment scheme.parameters :=
  let heads := scheme.bounds.reverse.foldl feedArrow (proposal scheme)
  scheme.bounds.foldl feedArgument heads

private theorem guided_ok (scheme : Scheme) : Intro.Compatible (guidedProposal scheme) :=
  fold_ok feedArgument feedArgument_ok _ _
    (fold_ok feedArrow feedArrow_ok _ _ (passes_compatible _ _ Intro.anyCompatible))


/-- If the output of one application is itself called, the later call has
already proposed a concrete witness for that output. Try sending it back to
the variable result of the earlier callable before copying the arrow views. -/
def feedResultBack {n : Nat} (a : Assignment n) (bound : Bound (Fin n)) : Assignment n :=
  match bound with
  | .subtype (.arrow _ (.param result)) (.arrow _ (.param wanted)) =>
    match a .producer wanted with
    | .any => feedArrow a bound
    | hint => feedArrow (install a result (PolarView.demandView hint) hint) bound
  | _ => feedArrow a bound

private theorem feedResultBack_ok {n : Nat} (a : Assignment n) (b : Bound (Fin n))
    (coherent : Intro.Compatible a) : Intro.Compatible (feedResultBack a b) := by
  unfold feedResultBack
  split
  · split
    · exact feedArrow_ok _ _ coherent
    · exact feedArrow_ok _ _ (install_ok _ _ _ _ coherent (PolarView.demandView_guarantees _))
  · exact feedArrow_ok _ _ coherent

def backwardsProposal (scheme : Scheme) : Assignment scheme.parameters :=
  let heads := scheme.bounds.reverse.foldl feedResultBack (proposal scheme)
  scheme.bounds.foldl feedArgument heads

private theorem backwards_ok (scheme : Scheme) : Intro.Compatible (backwardsProposal scheme) :=
  fold_ok feedArgument feedArgument_ok _ _
    (fold_ok feedResultBack feedResultBack_ok _ _ (passes_compatible _ _ Intro.anyCompatible))

def verifies (scheme : Scheme) (a : Assignment scheme.parameters) : Bool :=
  scheme.bounds.all (checks a)

theorem checked_instance (scheme : Scheme) (a : Assignment scheme.parameters)
    (good : Intro.Compatible a) (ok : verifies scheme a = true) :
    scheme.Instance (scheme.body.subst a) := by
  refine ⟨a,good,?_,rfl⟩
  intro b mem
  have satisfied := checks_sound a b (List.all_eq_true.mp ok b mem)
  cases b <;> exact satisfied

theorem guided_instance (scheme : Scheme) (ok : verifies scheme (guidedProposal scheme) = true) :
    scheme.Instance (scheme.body.subst (guidedProposal scheme)) :=
  checked_instance scheme _ (guided_ok scheme) ok

/-- A second traversal order for chains of selections: a result further
out can already be known to be record-shaped before its source is visited.
The two orders are candidates, not a search-depth assumption. -/
def sourceOrderProposal (scheme : Scheme) : Assignment scheme.parameters :=
  scheme.bounds.foldl step anyModel

/-- A retained RHS constraint can carry a concrete producer into the
shared variable. Try it before visiting projections/calls. This is only a
proposal: the entire packet must still pass the independent finite check. -/
def feedEvidence {n : Nat} (a : Assignment n) : Bound (Fin n) → Assignment n
  | .accepts source (.param key) =>
    match source.subst a with
    | .any => a
    | data => install a key (PolarView.demandView data) data
  | _ => a

private theorem feedEvidence_ok {n : Nat} (a : Assignment n) (b : Bound (Fin n))
    (good : Intro.Compatible a) : Intro.Compatible (feedEvidence a b) := by
  unfold feedEvidence
  split
  · split <;> first | exact good | exact install_ok _ _ _ _ good (PolarView.demandView_guarantees _)
  · exact good

def seededProposal (scheme : Scheme) : Assignment scheme.parameters :=
  let seeded := scheme.bounds.foldl feedEvidence anyModel
  let guided := scheme.bounds.reverse.foldl feedArrow seeded
  scheme.bounds.foldl feedArgument guided

private theorem seeded_ok (scheme : Scheme) : Intro.Compatible (seededProposal scheme) :=
  fold_ok feedArgument feedArgument_ok _ _ (fold_ok feedArrow feedArrow_ok _ _
    (fold_ok feedEvidence feedEvidence_ok _ _ Intro.anyCompatible))

theorem seeded_instance (scheme : Scheme) (ok : verifies scheme (seededProposal scheme) = true) :
    scheme.Instance (scheme.body.subst (seededProposal scheme)) :=
  checked_instance scheme _ (seeded_ok scheme) ok


/-- Packet composition can put an outer relay before its inner ground source.
Keep the original candidate, and also try evidence in dependency-reversed
packet order. The complete packet is independently checked either way. -/
def reverseSeededProposal (scheme : Scheme) : Assignment scheme.parameters :=
  let seeded := scheme.bounds.reverse.foldl feedEvidence anyModel
  let guided := scheme.bounds.reverse.foldl feedArrow seeded
  scheme.bounds.foldl feedArgument guided

private theorem reverseSeeded_ok (scheme : Scheme) : Intro.Compatible (reverseSeededProposal scheme) :=
  fold_ok feedArgument feedArgument_ok _ _ (fold_ok feedArrow feedArrow_ok _ _
    (fold_ok feedEvidence feedEvidence_ok _ _ Intro.anyCompatible))

theorem reverseSeeded_instance (scheme : Scheme)
    (ok : verifies scheme (reverseSeededProposal scheme) = true) :
    scheme.Instance (scheme.body.subst (reverseSeededProposal scheme)) :=
  checked_instance scheme _ (reverseSeeded_ok scheme) ok

private def rigidDemand : Demand → Option Head
  | .int => some .int
  | .bool => some .bool
  | .unit => some .unit
  | .nominal family => some (.nominal family)
  | _ => none

private def requestedHead {n : Nat} (a : Assignment n) (key : Fin n) : Bound (Fin n) → Option Head
  | .accepts (.param fromSlot) toType =>
    if fromSlot = key then rigidDemand (toType.subst a) else none
  | _ => none

private def sameHead : Head → Head → Bool
  | .int,.int | .bool,.bool | .unit,.unit => true
  | .nominal a,.nominal b => a == b
  | _,_ => false

private def differsAmong : List Head → Bool
  | [] => false
  | head::rest => rest.any (fun other => !sameHead head other)

private def sees {n : Nat} (seen : List (Fin n)) (key : Fin n) : Bool :=
  seen.any (fun known => known.val == key.val)

private def addFresh {n : Nat} (seen : List (Fin n)) (key : Fin n) : List (Fin n) :=
  if sees seen key then seen else key::seen

private def parameterKey {n : Nat} {p : Polarity} : Ty (Fin n) p → Option (Fin n)
  | .param i => some i
  | _ => none

private def arrowKeys {n : Nat} : Ty (Fin n) .producer → Option (Fin n × Fin n)
  | .arrow d r => do
    let left ← parameterKey d
    let right ← parameterKey r
    some (left,right)
  | _ => none

/-- A bottom tentative assignment can flow back through an actual shared
variable edge or an identity-arrow packet. Each shape test is separately
computable; every polar constraint is still checked on the result. -/
private def relayBottom {n : Nat} (seen : List (Fin n)) : Bound (Fin n) → List (Fin n)
  | .accepts p d =>
    match parameterKey p,parameterKey d with
    | some source,some destination =>
      if sees seen destination then addFresh seen source else seen
    | _,_ => seen
  | .subtype p q =>
    match arrowKeys p,arrowKeys q with
    | some (d,r),some (input,output) =>
      if d.val == r.val && sees seen output then addFresh (addFresh seen d) input else seen
    | _,_ => seen

private def propagateBottom {n : Nat} (bounds : List (Bound (Fin n))) :
    Nat → List (Fin n) → List (Fin n)
  | 0,seen => seen
  | _+1,[] => []
  | fuel+1,first::rest =>
    let seen := first::rest
    let next := bounds.foldl relayBottom seen
    if next.length = seen.length then seen else propagateBottom bounds fuel next

def bottomSlots (scheme : Scheme) : List (Fin scheme.parameters) :=
  let heads := scheme.bounds.reverse.foldl feedArrow (proposal scheme)
  let roots := (List.finRange scheme.parameters).filter
    (fun slot => differsAmong (scheme.bounds.filterMap (requestedHead heads slot)))
  propagateBottom scheme.bounds scheme.parameters roots

private def installBottom {n : Nat} (a : Assignment n) (i : Fin n) : Assignment n :=
  install a i .never .never

private theorem installBottom_ok {n : Nat} (a : Assignment n) (i : Fin n)
    (ok : Intro.Compatible a) : Intro.Compatible (installBottom a i) :=
  install_ok _ _ _ _ ok (fun c k q _ => FunctionOrder.neverProbe c k q)

private theorem foldBottom_ok {n : Nat} (xs : List (Fin n)) (a : Assignment n)
    (well : Intro.Compatible a) : Intro.Compatible (xs.foldl installBottom a) := by
  induction xs generalizing a with
  | nil => exact well
  | cons i rest ih => exact ih _ (installBottom_ok a i well)

def bottomRepair (scheme : Scheme) : Option (Assignment scheme.parameters) :=
  let chosen := bottomSlots scheme
  if chosen.isEmpty then none
  else some (chosen.foldl installBottom (guidedProposal scheme))

def checksBottom (scheme : Scheme) : Bool :=
  match bottomRepair scheme with
  | none => false
  | some candidate => verifies scheme candidate

theorem bottomRepair_compatible (scheme : Scheme) (a : Assignment scheme.parameters)
    (found : bottomRepair scheme = some a) : Intro.Compatible a := by
  unfold bottomRepair at found
  dsimp only at found
  split at found
  · contradiction
  · cases found
    exact foldBottom_ok _ _ (guided_ok scheme)

theorem checkedBottom_instance (scheme : Scheme) (test : checksBottom scheme = true) :
    ∃ t, scheme.Instance t := by
  unfold checksBottom at test
  cases read : bottomRepair scheme with
  | none => simp [read] at test
  | some a =>
    exact ⟨_,checked_instance scheme a (bottomRepair_compatible _ _ read) (by simpa [read] using test)⟩

private def projectedFields {n : Nat} (a : Assignment n) (source : Fin n) :
    List (Bound (Fin n)) → List (Nat × MonoTy)
  | [] => []
  | .subtype (.param i) (.record (.cons label value .nil))::tail =>
    if i.val == source.val then (label,value.subst a)::projectedFields a source tail
    else projectedFields a source tail
  | _::tail => projectedFields a source tail

private def combineFields {n : Nat} (s : List (Bound (Fin n))) (a : Assignment n) (source : Fin n) :
    Assignment n :=
  let wanted := projectedFields a source s
  if (wanted.map Prod.fst).eraseDups.length ≥ 2 then
    let fields := wanted.foldr (fun (label,t) rest => RecordTy.cons label t rest) RecordTy.nil
    let chosen : MonoTy := .record fields
    install a source (PolarView.demandView chosen) chosen
  else a

private theorem combineFields_ok {n : Nat} (s : List (Bound (Fin n))) (a : Assignment n) (source : Fin n)
    (well : Intro.Compatible a) : Intro.Compatible (combineFields s a source) := by
  unfold combineFields
  dsimp only
  split
  · exact install_ok _ _ _ _ well (PolarView.demandView_guarantees _)
  · exact well

private theorem combineFields_fold_ok {n : Nat} (s : List (Bound (Fin n))) (a : Assignment n)
    (keys : List (Fin n)) (well : Intro.Compatible a) :
    Intro.Compatible (keys.foldl (combineFields s) a) := by
  induction keys generalizing a with
  | nil => exact well
  | cons h t ih => exact ih _ (combineFields_ok s a h well)

/-- A shared producer may be projected at several distinct labels. The old
single-projection passes overwrite one field with another. Keep all the
visible labels in a witness proposal and propagate it back through calls. -/
def combinedProjectionProposal (s : Scheme) : Assignment s.parameters :=
  let seeded := (List.finRange s.parameters).foldl (combineFields s.bounds) (guidedProposal s)
  let backwards := s.bounds.reverse.foldl feedResultBack seeded
  s.bounds.foldl feedArgument backwards

theorem combinedProjection_compatible (s : Scheme) : Intro.Compatible (combinedProjectionProposal s) :=
  fold_ok feedArgument feedArgument_ok _ _
    (fold_ok feedResultBack feedResultBack_ok _ _
      (combineFields_fold_ok _ _ _ (guided_ok _)))

theorem combinedProjection_instance (s : Scheme) (okay : verifies s (combinedProjectionProposal s) = true) :
    ∃ u, s.Instance u :=
  ⟨_,checked_instance _ _ (combinedProjection_compatible _) okay⟩

private def copyProjectionGraph {n : Nat} (plan : Fin n → Option MonoTy)
    (a : Assignment n) (i : Fin n) : Assignment n :=
  match plan i with
  | some t => install a i (PolarView.demandView t) t
  | none => a

private theorem copyProjectionGraph_compatible {n : Nat} (plan : Fin n → Option MonoTy)
    (keys : List (Fin n)) (a : Assignment n) (good : Intro.Compatible a) :
    Intro.Compatible (keys.foldl (copyProjectionGraph plan) a) := by
  induction keys generalizing a with
  | nil => exact good
  | cons i tail ih =>
    apply ih
    unfold copyProjectionGraph
    split
    · exact install_ok _ _ _ _ good (PolarView.demandView_guarantees _)
    · exact good

namespace NestedTable

structure Table (n : Nat) where
  lower : Vector MonoTy n
  upper : Vector Demand n

@[inline] def Table.lookup {n : Nat} (s : Table n) : Lexical.Assignment n
  | .producer, i => s.lower[i.val]
  | .demand, i => s.upper[i.val]

@[inline] def blank (n : Nat) : Table n := ⟨Vector.replicate n .any,Vector.replicate n .any⟩

def install {n : Nat} (s : Table n) (i : Fin n) (upper : Demand) (lower : MonoTy) : Table n :=
  ⟨s.lower.set i.val lower i.isLt,s.upper.set i.val upper i.isLt⟩

theorem lookup_install {n : Nat} (s : Table n) (i : Fin n) (upper : Demand) (lower : MonoTy) :
    (install s i upper lower).lookup = LexicalWitness.install s.lookup i upper lower := by
  funext p j
  unfold LexicalWitness.install
  by_cases same : j = i
  · subst j
    cases p <;> simp [install,Table.lookup]
  · have val : i.val ≠ j.val := fun h => same (Fin.ext h.symm)
    cases p <;> simp [install,Table.lookup,Vector.getElem_set_ne _ _ val,same]

theorem blank_lookup (n : Nat) : (blank n).lookup = LexicalWitness.anyModel := by
  funext p i
  unfold LexicalWitness.anyModel
  cases p <;> simp [blank,Table.lookup]

def step {n : Nat} (s : Table n) : Bound (Fin n) → Table n
  | .subtype (.param i) (.arrow d o) =>
    install s i .never (.arrow (d.subst s.lookup) (o.subst s.lookup))
  | .subtype (.param i) (.record (.cons l value .nil)) =>
    install s i .never (.record (.cons l (value.subst s.lookup) .nil))
  | .subtype (.param i) (.nominal f) => install s i .never (.nominal f)
  | _ => s

private theorem set_eq {n : Nat} (a : Lexical.Assignment n) (i : Fin n) (t : MonoTy) :
    LexicalWitness.setFunction a i t = LexicalWitness.install a i (.never : Demand) t :=
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem step_exact {n : Nat} (s : Table n) (b : Bound (Fin n)) :
    (step s b).lookup = LexicalWitness.step s.lookup b := by
  cases b with
  | accepts => rfl
  | subtype src dst =>
    cases src <;> try rfl
    case param i =>
      cases dst <;> try rfl
      case arrow input output =>
        exact (lookup_install _ _ _ _).trans (set_eq _ _ _).symm
      case nominal f =>
        exact (lookup_install _ _ _ _).trans (set_eq _ _ _).symm
      case record row =>
        cases row with
        | nil => rfl
        | cons lab child rest =>
          cases rest with
          | nil => exact (lookup_install _ _ _ _).trans (set_eq _ _ _).symm
          | cons => rfl

private def retain {n : Nat} (s : Table n) (p : Ty (Fin n) .producer) (type : MonoTy) : Table n :=
  match p with
  | .param i => install s i (PolarView.demandView type) type
  | _ => s

private theorem retain_exact {n : Nat} (s : Table n) (p : Ty (Fin n) .producer) (t : MonoTy) :
    (retain s p t).lookup = LexicalWitness.retainCallable s.lookup p t := by
  cases p <;> first | rfl | exact lookup_install _ _ _ _

def arrows {n : Nat} (s : Table n) : Bound (Fin n) → Table n
  | .subtype f (.arrow (.param a) (.param z)) =>
    match f.subst s.lookup with
    | .arrow d out =>
      let keep := retain s f (.arrow d out)
      install (install keep a d .any) z (PolarView.demandView out) out
    | _ => s
  | .subtype f (.record (.cons label (.param i) .nil)) =>
    match f.subst s.lookup with
    | .record row =>
      match CastExtension.fieldAt row label with
      | some seen =>
        install (retain s f (.record row)) i (PolarView.demandView seen) seen
      | none => s
    | _ => s
  | _ => s

set_option backward.isDefEq.respectTransparency false in
theorem arrows_exact {n : Nat} (s : Table n) (b : Bound (Fin n)) :
    (arrows s b).lookup = LexicalWitness.feedArrow s.lookup b := by
  cases b with
  | accepts => rfl
  | subtype f target =>
    cases target <;> try rfl
    case arrow arg out =>
      cases arg <;> try rfl
      case param i =>
        cases out <;> try rfl
        case param j =>
          simp only [arrows,LexicalWitness.feedArrow]
          cases h : f.subst s.lookup <;> simp only [lookup_install,retain_exact]
    case record row =>
      cases row with
      | nil => rfl
      | cons lab value rest =>
        cases rest <;> try (simp [arrows,LexicalWitness.feedArrow]; done)
        cases value <;> try rfl
        case param i =>
          simp only [arrows,LexicalWitness.feedArrow]
          cases h : f.subst s.lookup <;> try rfl
          case record fields =>
            cases e : CastExtension.fieldAt fields lab <;> simp only [e,lookup_install,retain_exact]

private def push {n : Nat} : Nat → Table n → Ty (Fin n) .producer → Demand → Table n
  | 0,s,_,_ => s
  | k+1,s,p,d =>
    match p,d with
    | .param i, d =>
      let u := PolarView.producerView d
      install s i (PolarView.demandView u) u
    | .arrow _ result, .arrow _ demand => push k s result demand
    | .union left right, d => push k (push k s left d) right d
    | _,_ => s

set_option backward.isDefEq.respectTransparency false in
private theorem push_exact {n : Nat} (k : Nat) (s : Table n) (p : Ty (Fin n) .producer)
    (d : Demand) : (push k s p d).lookup = LexicalWitness.pushDemandFor k s.lookup p d := by
  induction k generalizing s p d with
  | zero => rfl
  | succ k ih =>
    cases p <;> try rfl
    case param i =>
      exact lookup_install _ _ _ _
    case arrow arg result =>
      cases d <;> try rfl
      case arrow arg' result' =>
        exact ih _ _ _
    case union left right =>
      unfold push
      unfold LexicalWitness.pushDemandFor
      rw [ih,ih]

def arguments {n : Nat} (s : Table n) : Bound (Fin n) → Table n
  | .accepts p d => push (GroundCheck.nodeCount p) s p (d.subst s.lookup)
  | _ => s

theorem arguments_exact {n : Nat} (s : Table n) (b : Bound (Fin n)) :
    (arguments s b).lookup = LexicalWitness.feedArgument s.lookup b := by
  cases b
  · rfl
  · exact push_exact _ _ _ _

theorem fold_exact {n : Nat} {α : Type} (a : Table n) (todo : List α)
    (stepTable : Table n → α → Table n)
    (stepAssignment : Lexical.Assignment n → α → Lexical.Assignment n)
    (compat : ∀ a b, (stepTable a b).lookup = stepAssignment a.lookup b) :
    (todo.foldl stepTable a).lookup = todo.foldl stepAssignment a.lookup := by
  induction todo generalizing a with
  | nil => rfl
  | cons b tail ih =>
    simp only [List.foldl_cons]
    rw [ih,compat]

def proposal (s : Scheme) : Table s.parameters :=
  s.bounds.reverse.foldl step (blank s.parameters)

theorem proposal_exact (s : Scheme) : (proposal s).lookup = LexicalWitness.proposal s := by
  unfold proposal LexicalWitness.proposal
  rw [fold_exact _ _ _ _ step_exact,blank_lookup]

def guided (s : Scheme) : Table s.parameters :=
  s.bounds.foldl arguments (s.bounds.reverse.foldl arrows (proposal s))

theorem guided_exact (s : Scheme) : (guided s).lookup = LexicalWitness.guidedProposal s := by
  unfold guided LexicalWitness.guidedProposal
  rw [fold_exact _ _ _ _ arguments_exact,fold_exact _ _ _ _ arrows_exact,proposal_exact]

def backwards {n : Nat} (s : Table n) (b : Bound (Fin n)) : Table n :=
  match b with
  | .subtype (.arrow _ (.param result)) (.arrow _ (.param wanted)) =>
    match s.lookup .producer wanted with
    | .any => arrows s b
    | hint => arrows (install s result (PolarView.demandView hint) hint) b
  | _ => arrows s b

theorem backwards_exact {n : Nat} (s : Table n) (b : Bound (Fin n)) :
    (backwards s b).lookup = LexicalWitness.feedResultBack s.lookup b := by
  cases b with
  | accepts => rfl
  | subtype p q =>
    cases p <;> try exact arrows_exact _ _
    case arrow d r =>
      cases r <;> try exact arrows_exact _ _
      case param result =>
        cases q <;> try exact arrows_exact _ _
        case arrow d' r' =>
          cases r' <;> try exact arrows_exact _ _
          case param wanted =>
            simp only [backwards,LexicalWitness.feedResultBack]
            cases seen : s.lookup .producer wanted <;> simp only [lookup_install,arrows_exact]

def copyProjection {n : Nat} (plan : Fin n → Option MonoTy) (s : Table n) (i : Fin n) : Table n :=
  match plan i with
  | none => s
  | some t => install s i (PolarView.demandView t) t

theorem copy_exact {n : Nat} (plan : Fin n → Option MonoTy) (s : Table n) (i : Fin n) :
    (copyProjection plan s i).lookup = LexicalWitness.copyProjectionGraph plan s.lookup i := by
  unfold copyProjection
  unfold LexicalWitness.copyProjectionGraph
  cases plan i <;> simp only [lookup_install]

def recover (s : Scheme) (plan : Fin s.parameters → Option MonoTy) (initial : Table s.parameters) :
    Table s.parameters :=
  s.bounds.foldl arguments
    (s.bounds.reverse.foldl backwards ((List.finRange s.parameters).foldl (copyProjection plan) initial))

theorem recover_exact (s : Scheme) (plan : Fin s.parameters → Option MonoTy) (initial : Table s.parameters) :
    (recover s plan initial).lookup =
      s.bounds.foldl LexicalWitness.feedArgument
        (s.bounds.reverse.foldl LexicalWitness.feedResultBack
          ((List.finRange s.parameters).foldl (LexicalWitness.copyProjectionGraph plan) initial.lookup)) := by
  unfold recover
  rw [fold_exact _ _ _ _ arguments_exact,fold_exact _ _ _ _ backwards_exact,
    fold_exact _ _ _ _ (copy_exact plan)]

end NestedTable

private def previousNestedProjection (s : Scheme) : Option (Assignment s.parameters) := do
  let initial := guidedProposal s
  let plan ← ProjectionGraph.propose s.bounds (initial .producer)
  let chosen := (List.finRange s.parameters).foldl (copyProjectionGraph plan) initial
  let backwards := s.bounds.reverse.foldl feedResultBack chosen
  some (s.bounds.foldl feedArgument backwards)

/-- Merge the shared projections, then recover the propagated assignment in
finite tables. The table bounds the number of rounds; individual shapes
are assembled from available children and are still checked against every original row. -/
def nestedProjectionProposal (s : Scheme) : Option (Assignment s.parameters) := do
  let initial : Thunk (NestedTable.Table s.parameters) := ⟨fun _ => NestedTable.guided s⟩
  let plan ← ProjectionGraph.proposeAllEdges s.bounds (fun i => initial.get.lookup .producer i)
  some (NestedTable.recover s plan initial.get).lookup

theorem nested_projection_previous_exact (s : Scheme) :
    previousNestedProjection s =
      if (s.bounds.filterMap ProjectionGraph.decode).length ≤ 48 then
        nestedProjectionProposal s else none := by
  unfold previousNestedProjection nestedProjectionProposal
  dsimp only [Thunk.get]
  rw [ProjectionGraph.propose_edge_previous_exact, ← NestedTable.guided_exact]
  split
  · cases ready : ProjectionGraph.proposeAllEdges s.bounds ((NestedTable.guided s).lookup .producer) with
    | none => rfl
    | some plan => exact congrArg some (NestedTable.recover_exact s plan _).symm
  · rfl

private theorem recovered_compatible (s : Scheme) (plan : Fin s.parameters → Option MonoTy) :
    Intro.Compatible (NestedTable.recover s plan (NestedTable.guided s)).lookup := by
  rw [NestedTable.recover_exact,NestedTable.guided_exact]
  exact fold_ok feedArgument feedArgument_ok _ _
    (fold_ok feedResultBack feedResultBack_ok _ _
      (copyProjectionGraph_compatible _ _ _ (guided_ok _)))

theorem nestedProjection_compatible (s : Scheme) (a : Assignment s.parameters)
    (chosen : nestedProjectionProposal s = some a) : Intro.Compatible a := by
  cases plan : ProjectionGraph.proposeAllEdges s.bounds ((NestedTable.guided s).lookup .producer) with
  | none => simp [nestedProjectionProposal,Thunk.get,plan] at chosen
  | some model =>
    have fresh : (NestedTable.recover s model (NestedTable.guided s)).lookup = a :=
      Option.some.inj (by simpa [nestedProjectionProposal,Thunk.get,plan] using chosen)
    rw [← fresh]
    exact recovered_compatible s model

/-- The fixed-point record table now covers the former certified
fallback exactly. The live checker needs only one recovered proposal. -/
def certifiedNestedProjection (s : Scheme) : Option (Assignment s.parameters) :=
  nestedProjectionProposal s

theorem certified_nested_exact (s : Scheme) :
    certifiedNestedProjection s = (nestedProjectionProposal s).orElse (fun _ =>
      (ProjectionGraph.CertifiedExpansion.certPlan s.bounds
        ((NestedTable.guided s).lookup .producer)).map (fun plan =>
          (NestedTable.recover s plan (NestedTable.guided s)).lookup)) := by
  unfold certifiedNestedProjection nestedProjectionProposal
  dsimp only [Thunk.get]
  cases prior : ProjectionGraph.proposeAllEdges s.bounds ((NestedTable.guided s).lookup .producer) with
  | some p => rfl
  | none =>
    cases fallback : ProjectionGraph.CertifiedExpansion.certPlan s.bounds
        ((NestedTable.guided s).lookup .producer) with
    | none => rfl
    | some p =>
      have existsAlong := ProjectionGraph.CertifiedExpansion.uncapped_plan_subsumes_cert
        s.bounds ((NestedTable.guided s).lookup .producer) p fallback
      rw [prior] at existsAlong
      contradiction

theorem certified_nested_preserves (s : Scheme) (a : Assignment s.parameters)
    (previous : nestedProjectionProposal s = some a) : certifiedNestedProjection s = some a :=
  previous

theorem certified_nested_compatible (s : Scheme) (a : Assignment s.parameters)
    (chosen : certifiedNestedProjection s = some a) : Intro.Compatible a :=
  nestedProjection_compatible s a chosen

theorem certified_nested_instance (s : Scheme) (a : Assignment s.parameters)
    (chosen : certifiedNestedProjection s = some a) (checked : verifies s a = true) :
    ∃ t, s.Instance t :=
  ⟨_,checked_instance s a (certified_nested_compatible _ _ chosen) checked⟩

def checksNested (s : Scheme) : Bool :=
  (certifiedNestedProjection s).any (verifies s)

theorem checksNested_instance (s : Scheme) (hit : checksNested s = true) :
    ∃ t, s.Instance t := by
  cases plan : certifiedNestedProjection s with
  | none => simp [checksNested,plan] at hit
  | some a =>
    exact certified_nested_instance s a plan (by simpa [checksNested,plan] using hit)

private def legacy_identityRecord {n : Nat} (a : Assignment n) :
    Bound (Fin n) → Option (Fin n × Fin n × RecordTy Empty .producer)
  | .subtype (.arrow (.param first) (.param last)) (.arrow (.param input) (.param output)) =>
    if first = last then
      match a .producer input with
      | .record row => some (first,output,row)
      | _ => none
    else none
  | _ => none

private def legacy_replayIdentityRecord {n : Nat} (a : Assignment n) (b : Bound (Fin n)) : Assignment n :=
  match legacy_identityRecord a b with
  | none => feedArrow a b
  | some (key,out,row) =>
    let ty : MonoTy := .record row
    install (install a key (PolarView.demandView ty) ty) out (PolarView.demandView ty) ty

private theorem legacy_replayIdentity_ok {n : Nat} (a : Assignment n) (b : Bound (Fin n))
    (good : Intro.Compatible a) : Intro.Compatible (legacy_replayIdentityRecord a b) := by
  unfold legacy_replayIdentityRecord
  split
  · exact feedArrow_ok _ _ good
  · exact install_ok _ _ _ _ (install_ok _ _ _ _ good (PolarView.demandView_guarantees _))
      (PolarView.demandView_guarantees _)

/-- When an identity-shaped actual constraint has concrete record input,
keep the entire input record on the two shared polar endpoints, and read
the real first-visible fields in dependency order. This is a proposal:
even this exact syntactic pattern still has all its constraints checked. -/
private def legacy_replayRecordProposal (s : Scheme) : Option (Assignment s.parameters) :=
  let evidence := s.bounds.reverse.foldl feedEvidence anyModel
  if s.bounds.any (fun b => (legacy_identityRecord evidence b).isSome) then
    let passed := s.bounds.reverse.foldl legacy_replayIdentityRecord evidence
    some (s.bounds.foldl feedArgument passed)
  else none

private theorem legacy_replayRecord_compatible (s : Scheme) (a : Assignment s.parameters)
    (got : legacy_replayRecordProposal s = some a) : Intro.Compatible a := by
  unfold legacy_replayRecordProposal at got
  dsimp only at got
  split at got
  · have same := Option.some.inj got
    rw [← same]
    exact fold_ok feedArgument feedArgument_ok _ _
      (fold_ok legacy_replayIdentityRecord legacy_replayIdentity_ok _ _
        (fold_ok feedEvidence feedEvidence_ok _ _ Intro.anyCompatible))
  · contradiction

private def legacy_hasRecordInput {n : Nat} : Bound (Fin n) → Bool
  | .accepts (.record _) (.param _) => true
  | _ => false

private def legacy_checksReplayRecord (s : Scheme) : Bool :=
  s.bounds.any legacy_hasRecordInput && (legacy_replayRecordProposal s).any (verifies s)

private theorem legacy_checksReplayRecord_instance (s : Scheme) (checked : legacy_checksReplayRecord s = true) :
    ∃ t, s.Instance t := by
  have heard := (Bool.and_eq_true_iff.mp checked).2
  cases planned : legacy_replayRecordProposal s with
  | none => simp [planned] at heard
  | some a =>
    exact ⟨_,checked_instance _ _ (legacy_replayRecord_compatible s a planned)
      (by simpa [planned] using heard)⟩

private def identityRecord {n : Nat} (a : Assignment n) :
    Bound (Fin n) → Option (Fin n × Fin n × MonoTy)
  | .subtype (.arrow (.param first) (.param last)) (.arrow (.param input) (.param output)) =>
    if first = last then
      match a .producer input with
      | .record row => some (first,output,.record row)
      | .arrow d r => some (first,output,.arrow d r)
      | _ => none
    else none
  | _ => none

private def replayIdentityRecord {n : Nat} (a : Assignment n) (b : Bound (Fin n)) : Assignment n :=
  match identityRecord a b with
  | none => feedArrow a b
  | some (key,out,ty) =>
    install (install a key (PolarView.demandView ty) ty) out (PolarView.demandView ty) ty

private theorem replayIdentity_ok {n : Nat} (a : Assignment n) (b : Bound (Fin n))
    (good : Intro.Compatible a) : Intro.Compatible (replayIdentityRecord a b) := by
  unfold replayIdentityRecord
  split
  · exact feedArrow_ok _ _ good
  · exact install_ok _ _ _ _ (install_ok _ _ _ _ good (PolarView.demandView_guarantees _))
      (PolarView.demandView_guarantees _)

private def feedIfNeeded {n : Nat} (a : Assignment n) (b : Bound (Fin n)) : Assignment n :=
  match b with
  | .accepts actual need =>
    if Apply.checkDemand (actual.subst a) (need.subst a) then a else feedArgument a b
  | _ => a

private theorem feedIfNeeded_ok {n : Nat} (a : Assignment n) (b : Bound (Fin n))
    (good : Intro.Compatible a) : Intro.Compatible (feedIfNeeded a b) := by
  unfold feedIfNeeded
  split
  · split
    · exact good
    · exact feedArgument_ok _ _ good
  · exact good

/-- Replay a concrete record or function through an actual identity
edge, preserving its complete closed shape. Do not overwrite a shared
value merely because the current call asks for a less capable view it
already satisfies. The independent checker still checks every bound. -/
def replayRecordProposal (s : Scheme) : Option (Assignment s.parameters) :=
  let evidence := s.bounds.reverse.foldl feedEvidence anyModel
  let passed := s.bounds.reverse.foldl replayIdentityRecord evidence
  some (s.bounds.foldl feedIfNeeded passed)

theorem replayRecord_compatible (s : Scheme) (a : Assignment s.parameters)
    (got : replayRecordProposal s = some a) : Intro.Compatible a := by
  have same := Option.some.inj got
  rw [← same]
  exact fold_ok feedIfNeeded feedIfNeeded_ok _ _
    (fold_ok replayIdentityRecord replayIdentity_ok _ _
      (fold_ok feedEvidence feedEvidence_ok _ _ Intro.anyCompatible))

private def hasStructuredInput {n : Nat} : Bound (Fin n) → Bool
  | .accepts (.record _) (.param _) | .accepts (.arrow _ _) (.param _) => true
  | _ => false

def checksReplayRecord (s : Scheme) : Bool :=
  s.bounds.any hasStructuredInput && (replayRecordProposal s).any (verifies s)

theorem checksReplayRecord_instance (s : Scheme) (checked : checksReplayRecord s = true) :
    ∃ t, s.Instance t := by
  have heard := (Bool.and_eq_true_iff.mp checked).2
  cases planned : replayRecordProposal s with
  | none => simp [planned] at heard
  | some a =>
    exact ⟨_,checked_instance _ _ (replayRecord_compatible s a planned)
      (by simpa [planned] using heard)⟩

structure View where
  positive : MonoTy
  negative : Demand
  deriving DecidableEq

def View.Coherent (v : View) : Prop :=
  ∀ c k q, Probe.holdsAt c k v.positive q → Probe.holdsAt c k v.negative q

def views {n : Nat} (a : Assignment n) (i : Fin n) : View :=
  ⟨a .producer i,a .demand i⟩

def installViews {n : Nat} (a : Fin n → View) : Assignment n :=
  fun
  | .producer,i => (a i).positive
  | .demand,i => (a i).negative

theorem viewsCompatible {n : Nat} (a : Fin n → View)
    (valid : ∀ i, (a i).Coherent) : Intro.Compatible (installViews a) := valid

def proposals (s : Scheme) : List (Assignment s.parameters) :=
  [proposal s,guidedProposal s,backwardsProposal s,sourceOrderProposal s,seededProposal s,
   reverseSeededProposal s] ++ (bottomRepair s).toList

theorem proposals_compatible (s : Scheme) (a : Assignment s.parameters)
    (seen : a ∈ proposals s) : Intro.Compatible a := by
  simp only [proposals,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with (((rfl | rfl | rfl | rfl | rfl | rfl)) | via)
  · exact passes_compatible _ _ Intro.anyCompatible
  · exact guided_ok _
  · exact backwards_ok _
  · exact passes_compatible _ _ Intro.anyCompatible
  · exact seeded_ok _
  · exact reverseSeeded_ok _
  · exact bottomRepair_compatible _ _ (by simpa using via)

def palette (s : Scheme) (i : Fin s.parameters) : List View :=
  ((proposals s).map (fun a => views a i)).eraseDups

theorem palette_coherent (s : Scheme) (i : Fin s.parameters)
    (v : View) (seen : v ∈ palette s i) : v.Coherent := by
  obtain ⟨a,h,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp seen)
  exact proposals_compatible s a h i

private def exactMixedRow {n : Nat} (a : Assignment n) : Bound (Fin n) → Bool
  | .subtype p q =>
    let p := p.subst a
    let q := q.subst a
    SubtypeWitness.check p q || ConstraintLanguage.ResidualComponents.checkClosedSubtype p q
  | .accepts p q => GroundCheck.accepts (p.subst a) (q.subst a)

private theorem mixed_row_exact {n : Nat} (a : Assignment n) (b : Bound (Fin n)) :
    exactMixedRow a b = true ↔ Apply.Holds a b := by
  cases b with
  | subtype p q =>
    change (SubtypeWitness.check (p.subst a) (q.subst a) ||
      ConstraintLanguage.ResidualComponents.checkClosedSubtype (p.subst a) (q.subst a)) = true ↔
        Subtype (p.subst a) (q.subst a)
    rw [Bool.or_eq_true,ConstraintLanguage.ResidualComponents.check_closed_subtype_exact]
    exact ⟨fun some => some.elim (SubtypeWitness.check_sound _ _) id,Or.inr⟩
  | accepts p q => exact GroundCheck.accepts_iff _ _

/-- The two views of a variable stay together, even if the occurrence
is in a function domain or in a nested record. -/
private def scopedBound {n : Nat} (b : Bound (Fin n)) :
    PaletteWalk.ScopedCheck View n :=
  ⟨ConstraintLanguage.ResidualComponents.support b,fun a => exactMixedRow (installViews a) b⟩

private theorem scoped_bound_respects {n : Nat} (b : Bound (Fin n)) :
    (scopedBound b).Respects := by
  intro a c agrees
  change (∀ i ∈ ConstraintLanguage.ResidualComponents.support b, a i = c i) at agrees
  change exactMixedRow (installViews a) b = exactMixedRow (installViews c) b
  let mask : Fin n → Bool := fun i =>
    decide (i ∉ ConstraintLanguage.ResidualComponents.support b)
  have exterior : ConstraintLanguage.ResidualFibre.exterior mask b = true :=
    (ConstraintLanguage.ResidualComponents.exterior_iff_support mask b).mpr
      (fun i used => by simp [mask,used])
  have same : ∀ p i, mask i = false → installViews a p i = installViews c p i := by
    intro p i used
    have here : i ∈ ConstraintLanguage.ResidualComponents.support b := by
      simpa [mask] using used
    cases p <;> simp only [installViews,agrees i here]
  cases b <;>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp exterior <;>
    simp only [exactMixedRow,ConstraintLanguage.subst_agrees_away
      (fun _ => mask) (installViews a) (installViews c) same _ l,
      ConstraintLanguage.subst_agrees_away
      (fun _ => mask) (installViews a) (installViews c) same _ r]

private def PaletteModel {n : Nat} (pool : PaletteWalk.Pool View n)
    (rows : List (Bound (Fin n))) : Prop :=
  ∃ a, PaletteWalk.permitted pool a ∧ ∀ b ∈ rows, (scopedBound b).test a = true

open ConstraintLanguage.ResidualComponents in
private theorem split_palette_model {n : Nat} (pool : PaletteWalk.Pool View n)
    (rows : List (Bound (Fin n))) (seed : Fin n) :
    PaletteModel pool rows ↔
      PaletteModel pool (outsideRows rows seed) ∧ PaletteModel pool (insideRows rows seed) := by
  constructor
  · rintro ⟨a,chosen,solves⟩
    exact ⟨⟨a,chosen,fun b h => solves b ((mem_component_split rows seed b).mpr (.inl h))⟩,
      ⟨a,chosen,fun b h => solves b ((mem_component_split rows seed b).mpr (.inr h))⟩⟩
  · rintro ⟨⟨a,permittedA,solvesA⟩,⟨b,permittedB,solvesB⟩⟩
    let mixed : PaletteWalk.Assignment View n := fun i =>
      if maskOf rows seed i then b i else a i
    refine ⟨mixed,?_,?_⟩
    · intro i
      cases zone : maskOf rows seed i
      · simpa [mixed,zone] using permittedA i
      · simpa [mixed,zone] using permittedB i
    · intro row written
      rcases (mem_component_split rows seed row).mp written with out | inner
      · have safe := (exterior_iff_support _ _).mp (outside_rows_avoid_component rows seed row out)
        exact (scoped_bound_respects row mixed a (fun i member => by
          change i ∈ support row at member
          simp [mixed,safe i member])).trans (solvesA row out)
      · have safe := (exterior_iff_support _ _).mp
          (inside_rows_do_not_use_the_exterior rows seed row inner)
        exact (scoped_bound_respects row mixed b (fun i member => by
          change i ∈ support row at member
          have found : maskOf rows seed i = true := by simpa using safe i member
          simp [mixed,found])).trans (solvesB row inner)

private def checksPaletteRows {n : Nat} (pool : PaletteWalk.Pool View n)
    (seed : PaletteWalk.Assignment View n) (rows : List (Bound (Fin n))) : Bool :=
  PaletteWalk.runActive pool (rows.map scopedBound) seed

private theorem checks_palette_rows_exact {n : Nat} (pool : PaletteWalk.Pool View n)
    (seed : PaletteWalk.Assignment View n) (allowed : PaletteWalk.permitted pool seed)
    (rows : List (Bound (Fin n))) : checksPaletteRows pool seed rows = true ↔ PaletteModel pool rows := by
  rw [checksPaletteRows,PaletteWalk.active_exact _ _ _ allowed (fun c used => by
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp used
    exact scoped_bound_respects b)]
  simp only [List.forall_mem_map,PaletteModel]

/-- Keep the existing coherent per-slot choices but solve disjoint
residual components independently. Each original row is checked exactly,
as soon as all its slots are assigned; there is no numerical budget. -/
def checksMixed (s : Scheme) : Bool :=
  let proposals := proposals s
  let pool := fun i => (proposals.map (fun a => views a i)).eraseDups
  let seed := views (proposal s)
  let parts := ConstraintLanguage.ResidualComponents.factorAll s.bounds
  parts.closed.all (fun b => (scopedBound b).test seed) &&
    parts.factors.all (checksPaletteRows pool seed)

theorem checks_mixed_exact_on_palette (s : Scheme) :
    checksMixed s = true ↔ ∃ a, PaletteWalk.permitted (palette s) a ∧
      ∀ b ∈ s.bounds, Apply.Holds (installViews a) b := by
  have allowed : PaletteWalk.permitted (palette s) (views (proposal s)) := by
    intro i
    exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨proposal s,by simp [proposals],rfl⟩)
  let parts := ConstraintLanguage.ResidualComponents.factorAll s.bounds
  have checkClosed :
      parts.closed.all (fun b => (scopedBound b).test (views (proposal s))) = true ↔
        PaletteModel (palette s) parts.closed := by
    rw [List.all_eq_true]
    constructor
    · exact fun yes => ⟨_,allowed,yes⟩
    · rintro ⟨a,_,valid⟩ b member
      have exterior := ConstraintLanguage.ResidualComponents.factor_all_closed_residue _ b member
      have noVars := (ConstraintLanguage.ResidualComponents.exterior_iff_support _ _).mp exterior
      have eq := scoped_bound_respects b (views (proposal s)) a (fun i used => by
        change i ∈ ConstraintLanguage.ResidualComponents.support b at used
        exact False.elim (Bool.noConfusion (noVars i used)))
      exact eq.trans (valid b member)
  change (parts.closed.all (fun b => (scopedBound b).test (views (proposal s))) &&
    parts.factors.all (checksPaletteRows (palette s) (views (proposal s)))) = true ↔ _
  rw [Bool.and_eq_true_iff,checkClosed,List.all_eq_true]
  simp only [checks_palette_rows_exact _ _ allowed]
  rw [← ConstraintLanguage.ResidualComponents.factor_all_by s.bounds _
    (split_palette_model (palette s))]
  simp only [PaletteModel,scopedBound,mixed_row_exact]

theorem checks_mixed_preserves_success (s : Scheme)
    (hit : PaletteWalk.bounded 64 (palette s) (fun a => verifies s (installViews a)) = true) :
    checksMixed s = true := by
  obtain ⟨_,a,chosen,verified⟩ := (PaletteWalk.bounded_exact 64 _ _).mp hit
  exact (checks_mixed_exact_on_palette s).mpr
    ⟨a,chosen,fun b used => checks_sound _ _ ((List.all_eq_true.mp verified) b used)⟩

theorem checksMixed_instance (s : Scheme) (hit : checksMixed s = true) :
    ∃ u, s.Instance u := by
  obtain ⟨a,chosen,verified⟩ := (checks_mixed_exact_on_palette s).mp hit
  have compatible := viewsCompatible a (fun i => palette_coherent s i _ (chosen i))
  refine ⟨_,installViews a,compatible,?_,rfl⟩
  intro b member
  cases b <;> exact verified _ member

/-- Try a compact closed model for an actual multiply-read projection.
The authored bounds and finite slot list determine the work. The old
384/384 gate did not make the returned witness any more trustworthy. -/
def checksSharedProjection (scheme : Scheme) : Bool :=
  SharedInferenceWitness.coalesces scheme

private def previouslyGatedSharedProjection (s : Scheme) : Bool :=
  s.parameters ≤ 384 && s.bounds.length ≤ 384 && checksSharedProjection s

theorem shared_projection_preserves_in_range (s : Scheme)
    (slots : s.parameters ≤ 384) (rows : s.bounds.length ≤ 384) :
    checksSharedProjection s = previouslyGatedSharedProjection s := by
  simp [previouslyGatedSharedProjection,slots,rows]

theorem shared_projection_preserves_success (s : Scheme)
    (prior : previouslyGatedSharedProjection s = true) : checksSharedProjection s = true :=
  (Bool.and_eq_true_iff.mp prior).2

theorem sharedProjection_instance (scheme : Scheme)
    (ok : checksSharedProjection scheme = true) : ∃ t, scheme.Instance t :=
  SharedInferenceWitness.coalesces_sound scheme ok

private def hasWrittenCall {n : Nat} : Bound (Fin n) → Bool
  | .subtype (.arrow _ _) (.arrow (.param _) (.param _)) => true
  | _ => false

/-- Try the existing shared certificates on every authored call packet.
The chosen order is finite and the dependency sorter consumes its pending
list. The old width and row limits are not needed for certification. -/
def checksSharedCall (scheme : Scheme) : Bool :=
  scheme.bounds.any hasWrittenCall &&
    (SharedInferenceWitness.either scheme || SharedInferenceWitness.ordered scheme)

private def previouslyGatedSharedCall (scheme : Scheme) : Bool :=
  scheme.parameters ≤ 128 && scheme.bounds.length ≤ 96 &&
    scheme.bounds.any hasWrittenCall &&
    (SharedInferenceWitness.either scheme || SharedInferenceWitness.ordered scheme)

theorem shared_call_previous_exact (s : Scheme) :
    previouslyGatedSharedCall s =
      (s.parameters ≤ 128 && s.bounds.length ≤ 96 && checksSharedCall s) := by
  simp only [previouslyGatedSharedCall,checksSharedCall,Bool.and_assoc]

theorem shared_call_preserves_previous (s : Scheme)
    (prior : previouslyGatedSharedCall s = true) : checksSharedCall s = true := by
  rw [shared_call_previous_exact] at prior
  exact (Bool.and_eq_true_iff.mp prior).2

theorem sharedCall_instance (scheme : Scheme)
    (ok : checksSharedCall scheme = true) : ∃ t, scheme.Instance t :=
  (Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).elim
    (SharedInferenceWitness.witnessed _) (SharedInferenceWitness.ordered_sound _)

/-- Pass a concrete callback or record from the actual argument to the
formal slot of a lambda. Unlike identity replay, its result is free to
be another slot. This is a candidate, not a substitution rule. -/
def relayFormal {n : Nat} (a : Assignment n) : Bound (Fin n) → Assignment n
  | .subtype (.arrow (.param formal) _) (.arrow (.param received) _) =>
    match a .producer received with
    | ty@(.arrow _ _) | ty@(.record _) =>
      install a formal (PolarView.demandView ty) ty
    | _ => a
  | _ => a

theorem relayFormal_compatible {n : Nat} (a : Assignment n) (b : Bound (Fin n))
    (ok : Intro.Compatible a) : Intro.Compatible (relayFormal a b) := by
  unfold relayFormal
  split
  · split <;> first | exact ok | exact install_ok _ _ _ _ ok (PolarView.demandView_guarantees _)
  · exact ok

def formalProposalFrom (scheme : Scheme) (seed : Assignment scheme.parameters) :
    Assignment scheme.parameters :=
  let before := scheme.bounds.reverse.foldl feedEvidence seed
  let withFormals := scheme.bounds.foldl relayFormal before
  let replay := scheme.bounds.reverse.foldl replayIdentityRecord withFormals
  let replayAgain := scheme.bounds.reverse.foldl feedArrow replay
  scheme.bounds.foldl feedIfNeeded replayAgain

theorem formalProposal_compatible (scheme : Scheme) (seed : Assignment scheme.parameters)
    (good : Intro.Compatible seed) : Intro.Compatible (formalProposalFrom scheme seed) := by
  exact fold_ok feedIfNeeded feedIfNeeded_ok _ _
    (fold_ok feedArrow feedArrow_ok _ _
      (fold_ok replayIdentityRecord replayIdentity_ok _ _
        (fold_ok relayFormal relayFormal_compatible _ _
          (fold_ok feedEvidence feedEvidence_ok _ _ good))))

/-- Take the same exact finite-graph verdict at every input size.
An unsupported grammar never becomes a negative verdict. -/
def exactGraph (scheme : Scheme) : Option Bool :=
  FiniteGraphPacket.check scheme

/-- The raw finite lower/upper language is decided at the lexical entry,
not merely at a diagnostic call to the lower-level checker. -/
theorem exact_graph_covered (scheme : Scheme) (supported : FiniteGraphPacket.supported scheme = true) :
    exactGraph scheme = some true ↔ ∃ t, scheme.Instance t :=
  FiniteGraphPacket.supported_check_exact scheme supported

theorem exact_graph_defined (scheme : Scheme) :
    (exactGraph scheme).isSome = FiniteGraphPacket.supported scheme :=
  FiniteGraphPacket.supported_is_decision scheme

def graphOrMixed (scheme : Scheme) : Bool :=
  match exactGraph scheme with
  | some verdict => verdict
  | none => (GraphNormalize.decision scheme).getD (checksMixed scheme)

theorem graph_or_mixed_instance (scheme : Scheme)
    (yes : graphOrMixed scheme = true) : ∃ t, scheme.Instance t := by
  cases result : exactGraph scheme with
  | none =>
    cases next : GraphNormalize.decision scheme with
    | none => exact checksMixed_instance scheme (by simpa [graphOrMixed,result,next] using yes)
    | some verdict =>
      have hit : verdict = true := by simpa [graphOrMixed,result,next] using yes
      exact GraphNormalize.yes_has_model scheme (by simpa [hit] using next)
  | some verdict =>
    have good : verdict = true := by simpa [graphOrMixed,result] using yes
    exact FiniteGraphPacket.positive_model scheme (good ▸ result)

theorem exact_graph_negative (scheme : Scheme) (no : exactGraph scheme = some false) :
    ¬ ∃ t, scheme.Instance t :=
  FiniteGraphPacket.negative_impossibility scheme no

#print axioms exact_graph_covered
#print axioms exact_graph_defined

private def joinedProjection {n : Nat} : Bound (Fin n) → Bool
  | .subtype (.union _ _) (.record _) => true
  | _ => false

/-- Keep the original return scheme. The finite witness search uses the
exactly equivalent branch-wise obligations in their original order. -/
def checksSplitProjection (scheme : Scheme) : Bool :=
  scheme.bounds.any joinedProjection &&
    (let branches := ProducerBranchBounds.proposalView scheme
     checksSharedProjection branches || checksSharedCall branches)

private def previouslyGatedSplitProjection (scheme : Scheme) : Bool :=
  scheme.parameters ≤ 128 && scheme.bounds.length ≤ 96 &&
    scheme.bounds.any joinedProjection &&
    (let branches := ProducerBranchBounds.proposalView scheme
     branches.bounds.length ≤ 128 &&
       (checksSharedProjection branches || checksSharedCall branches))

theorem split_projection_previous_exact (scheme : Scheme) :
    previouslyGatedSplitProjection scheme =
      (scheme.parameters ≤ 128 && scheme.bounds.length ≤ 96 &&
        (ProducerBranchBounds.proposalView scheme).bounds.length ≤ 128 &&
        checksSplitProjection scheme) := by
  simp only [previouslyGatedSplitProjection, checksSplitProjection]
  ac_rfl

theorem split_projection_preserves_previous (scheme : Scheme)
    (yes : previouslyGatedSplitProjection scheme = true) :
    checksSplitProjection scheme = true := by
  rw [split_projection_previous_exact] at yes
  exact (Bool.and_eq_true_iff.mp yes).2

theorem split_projection_instance (scheme : Scheme)
    (yes : checksSplitProjection scheme = true) : ∃ t, scheme.Instance t := by
  let branches := ProducerBranchBounds.proposalView scheme
  have ran : checksSharedProjection branches || checksSharedCall branches = true :=
    (Bool.and_eq_true_iff.mp yes).2
  obtain ⟨type,member⟩ := (Bool.or_eq_true_iff.mp ran).elim
    (sharedProjection_instance branches) (sharedCall_instance branches)
  exact ⟨type,(ProducerBranchBounds.same_instances scheme type).mp member⟩

private def callableField {n : Nat} : RecordTy (Fin n) .producer → Bool
  | .nil => false
  | .cons _ (.arrow _ _) _ => true
  | .cons _ _ rest => callableField rest

private def guardedRecord {n : Nat} : Bound (Fin n) → Bool
  | .accepts (.record (.cons _ (.record fields) _)) (.param _) => callableField fields
  | _ => false

/-- The checked record retained by copied value lets is a useful clue to
try the compact call certificate before materializing larger candidates. -/
def preferSharedCall (scheme : Scheme) : Bool :=
  scheme.bounds.any guardedRecord

private def treeCandidates (scheme : Scheme) : Bool :=
  legacy_checksReplayRecord scheme || verifies scheme (proposal scheme) ||
    verifies scheme (guidedProposal scheme) || verifies scheme (backwardsProposal scheme) ||
    verifies scheme (sourceOrderProposal scheme) || verifies scheme (seededProposal scheme) ||
    verifies scheme (reverseSeededProposal scheme) || checksBottom scheme ||
    verifies scheme (combinedProjectionProposal scheme) || checksNested scheme ||
    checksReplayRecord scheme

def proposeRigidJoined (scheme : Scheme) : Assignment scheme.parameters :=
  let offered := scheme.bounds.foldl feedArrow (sourceOrderProposal scheme)
  let replayed := JoinCallableProposal.proposeCommon scheme offered
  scheme.bounds.foldl feedArrow replayed

private theorem rigid_join_compatible (scheme : Scheme) :
    Intro.Compatible (proposeRigidJoined scheme) :=
  fold_ok feedArrow feedArrow_ok _ _
    (JoinCallableProposal.propose_common_compatible _ _
      (fold_ok feedArrow feedArrow_ok _ _ (passes_compatible _ _ Intro.anyCompatible)))

/-- Restrict each of the five authored-row traversals, including the
initial source-order pass. The final check always visits original rows. -/
private def rigidFromPrefix (s : Scheme) (limit : Nat) : Assignment s.parameters :=
  let rows := s.bounds.take limit
  let seen := rows.foldl step anyModel
  let offered := rows.foldl feedArrow seen
  let joined := rows.foldl JoinCallableProposal.seedCommon offered
  let replayed := rows.foldl JoinCallableProposal.replay joined
  rows.foldl feedArrow replayed

/-- The authored bound length, not the number of allocated variables,
is sufficient for each pass to produce exactly the same assignment. -/
theorem rigid_join_bound_length_sufficient (s : Scheme) (limit : Nat)
    (enough : s.bounds.length ≤ limit) :
    rigidFromPrefix s limit = proposeRigidJoined s := by
  simp only [rigidFromPrefix,List.take_of_length_le enough,proposeRigidJoined,
    sourceOrderProposal,JoinCallableProposal.proposeCommon]

private theorem step_outside {n : Nat} :
    JoinCallableProposal.AssignmentTable.Outside (n := n) step := by
  intro a b i outside
  unfold step
  split
  · rename_i name input output
    have avoid : i ≠ name := by
      intro h; subst i; exact outside (by simp [JoinCallableProposal.AssignmentTable.rowKeys,GraphFreeDemand.keys])
    intro p; simp [setFunction,avoid]
  · rename_i name label payload
    have avoid : i ≠ name := by
      intro h; subst i; exact outside (by simp [JoinCallableProposal.AssignmentTable.rowKeys,GraphFreeDemand.keys])
    intro p; simp [setFunction,avoid]
  · rename_i name family
    have avoid : i ≠ name := by
      intro h; subst i; exact outside (by simp [JoinCallableProposal.AssignmentTable.rowKeys,GraphFreeDemand.keys])
    intro p; simp [setFunction,avoid]
  · intro p; rfl

private theorem install_outside {n : Nat} (a : Assignment n) (key i : Fin n)
    (d : Demand) (t : MonoTy) (outside : i.val ≠ key.val) :
    JoinCallableProposal.AssignmentTable.SameAt (install a key d t) a i := by
  have h : i ≠ key := fun same => outside (congrArg Fin.val same)
  intro p; simp [install,h]

private theorem retain_callable_outside {n : Nat} (a : Assignment n) (t : Ty (Fin n) .producer)
    (callable : MonoTy) (i : Fin n) (outside : i.val ∉ GraphFreeDemand.keys t) :
    JoinCallableProposal.AssignmentTable.SameAt (retainCallable a t callable) a i := by
  cases t <;> try (intro p; rfl)
  exact install_outside _ _ _ _ _ (by simpa [GraphFreeDemand.keys] using outside)

private theorem feed_arrow_outside {n : Nat} :
    JoinCallableProposal.AssignmentTable.Outside (n := n) feedArrow := by
  intro a b i outside
  unfold feedArrow
  split
  · rename_i f ik ok
    have clear : i.val ∉ GraphFreeDemand.keys f ∧ i.val ≠ ik.val ∧ i.val ≠ ok.val := by
      simpa [JoinCallableProposal.AssignmentTable.rowKeys,GraphFreeDemand.keys] using outside
    split
    · rename_i actual out _
      intro p
      let keep := retainCallable a f (.arrow actual out)
      exact (install_outside (install keep ik actual .any) ok i
        (PolarView.demandView out) out clear.2.2 p).trans
          ((install_outside keep ik i actual .any clear.2.1 p).trans
            (retain_callable_outside a f (.arrow actual out) i clear.1 p))
    · intro p; rfl
  · rename_i f label key
    have clear : i.val ∉ GraphFreeDemand.keys f ∧ i.val ≠ key.val := by
      simpa [JoinCallableProposal.AssignmentTable.rowKeys,GraphFreeDemand.keys,GraphFreeDemand.rowKeys] using outside
    split
    · split
      · intro p
        rw [install_outside _ _ _ _ _ clear.2,retain_callable_outside _ _ _ _ clear.1]
      · intro p; rfl
    · intro p; rfl
  · intro p; rfl

private theorem read_empty_assignment {n : Nat} :
    JoinCallableProposal.AssignmentTable.read (n := n) ∅ = anyModel := by
  funext p i
  simp [JoinCallableProposal.AssignmentTable.read,anyModel]

/-- Feed the two existing joined-call models through the same row-local
table as the joined-record models. No range of reserved slots is enumerated. -/
private def joinedCallableTable (scheme : Scheme) (rigid : Bool) :
    JoinCallableProposal.AssignmentTable.Table :=
  let rows := scheme.bounds
  let source := JoinCallableProposal.AssignmentTable.pass ∅ step rows
  if rigid then
    let offered := JoinCallableProposal.AssignmentTable.pass source feedArrow rows
    let seeded := JoinCallableProposal.AssignmentTable.pass offered JoinCallableProposal.seedCommon rows
    let replayed := JoinCallableProposal.AssignmentTable.pass seeded JoinCallableProposal.replay rows
    JoinCallableProposal.AssignmentTable.pass replayed feedArrow rows
  else
    let seeded := JoinCallableProposal.AssignmentTable.pass source JoinCallableProposal.seed rows
    JoinCallableProposal.AssignmentTable.pass seeded JoinCallableProposal.replay rows

theorem joined_callable_table_exact (s : Scheme) :
    JoinCallableProposal.AssignmentTable.read (joinedCallableTable s false) =
      JoinCallableProposal.propose s (sourceOrderProposal s) := by
  simp (disch := (repeat apply JoinCallableProposal.AssignmentTable.pass_wf); exact Std.TreeMap.Raw.WF.emptyc)
    only [joinedCallableTable,Bool.false_eq_true,ite_false,
      JoinCallableProposal.AssignmentTable.read_pass _ _ step_outside,
      JoinCallableProposal.AssignmentTable.read_pass _ _ JoinCallableProposal.seed_outside,
      JoinCallableProposal.AssignmentTable.read_pass _ _ JoinCallableProposal.replay_outside,
      read_empty_assignment,JoinCallableProposal.propose,sourceOrderProposal]

theorem rigid_callable_table_exact (s : Scheme) :
    JoinCallableProposal.AssignmentTable.read (joinedCallableTable s true) =
      proposeRigidJoined s := by
  simp (disch := (repeat apply JoinCallableProposal.AssignmentTable.pass_wf); exact Std.TreeMap.Raw.WF.emptyc)
    only [joinedCallableTable,ite_true,
      JoinCallableProposal.AssignmentTable.read_pass _ _ step_outside,
      JoinCallableProposal.AssignmentTable.read_pass _ _ feed_arrow_outside,
      JoinCallableProposal.AssignmentTable.read_pass _ _ JoinCallableProposal.seed_common_outside,
      JoinCallableProposal.AssignmentTable.read_pass _ _ JoinCallableProposal.replay_outside,
      read_empty_assignment,proposeRigidJoined,JoinCallableProposal.proposeCommon,sourceOrderProposal]

/-- Try only authored joined-arrow arguments. Both assignments are checked
against every original bound and no width or row-count test precedes them. -/
def checksJoinedCallable (s : Scheme) : Bool :=
  JoinCallableProposal.eligible s &&
    (verifies s (JoinCallableProposal.AssignmentTable.read (joinedCallableTable s false)) ||
      verifies s (JoinCallableProposal.AssignmentTable.read (joinedCallableTable s true)))

private def callCheckedByPureFolds (s : Scheme) : Bool :=
  JoinCallableProposal.eligible s &&
    (verifies s (JoinCallableProposal.propose s (sourceOrderProposal s)) ||
      verifies s (proposeRigidJoined s))

private def previouslyOuterGatedCallable (s : Scheme) : Bool :=
  s.parameters ≤ 128 && s.bounds.length ≤ 96 && callCheckedByPureFolds s

/-- No change to the two authored candidates, at any size. -/
theorem joined_callable_same_folds (s : Scheme) :
    checksJoinedCallable s = callCheckedByPureFolds s := by
  simp only [checksJoinedCallable,callCheckedByPureFolds,joined_callable_table_exact,
    rigid_callable_table_exact]

/-- The former predicate is exactly the new predicate restricted by its
two historical numeric tests. These tests are used in the statement only. -/
theorem joined_callable_previous_exact (s : Scheme) :
    previouslyOuterGatedCallable s =
      (s.parameters ≤ 128 && s.bounds.length ≤ 96 && checksJoinedCallable s) := by
  rw [joined_callable_same_folds]
  rfl

theorem joined_callable_preserves_previous (s : Scheme)
    (ok : previouslyOuterGatedCallable s = true) : checksJoinedCallable s = true := by
  rw [joined_callable_previous_exact] at ok
  exact (Bool.and_eq_true_iff.mp ok).2

private def previouslyGatedJoinedCallable (s : Scheme) : Bool :=
  s.parameters ≤ 128 && s.bounds.length ≤ 96 && JoinCallableProposal.eligible s &&
    (verifies s (JoinCallableProposal.propose s (sourceOrderProposal s)) ||
      (s.parameters ≤ 64 && s.bounds.length ≤ 64 && verifies s (proposeRigidJoined s)))

/-- Removing the gate cannot remove a verified result. Where the old
gate allowed both proposals their verdicts are identical. -/
theorem rigid_join_preserves_eligible_checks (s : Scheme)
    (slots : s.parameters ≤ 64) (rows : s.bounds.length ≤ 64) :
    checksJoinedCallable s = previouslyGatedJoinedCallable s := by
  have smallSlots : s.parameters ≤ 128 := Nat.le_trans slots (by decide)
  have smallRows : s.bounds.length ≤ 96 := Nat.le_trans rows (by decide)
  simp [joined_callable_same_folds,callCheckedByPureFolds,previouslyGatedJoinedCallable,
    smallSlots,smallRows,slots,rows]

theorem rigid_join_preserves_success (s : Scheme)
    (old : previouslyGatedJoinedCallable s = true) : checksJoinedCallable s = true := by
  rw [joined_callable_same_folds]
  obtain ⟨header,checked⟩ := Bool.and_eq_true_iff.mp old
  refine Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp header).2,?_⟩
  rcases Bool.or_eq_true_iff.mp checked with first | second
  · exact Bool.or_eq_true_iff.mpr (.inl first)
  · exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mp second).2)

theorem joined_callable_instance (scheme : Scheme) (yes : checksJoinedCallable scheme = true) :
    ∃ type, scheme.Instance type := by
  rw [joined_callable_same_folds] at yes
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp yes).2 with roomy | rigid
  · let a := JoinCallableProposal.propose scheme (sourceOrderProposal scheme)
    have good : Intro.Compatible a :=
      JoinCallableProposal.propose_compatible scheme _
        (passes_compatible _ _ Intro.anyCompatible)
    exact ⟨_,checked_instance scheme a good roomy⟩
  · exact ⟨_,checked_instance scheme _ (rigid_join_compatible scheme) rigid⟩

#print axioms joined_callable_same_folds
#print axioms joined_callable_preserves_previous
#print axioms joined_callable_instance

/-- Keep only written slots and materialize after each authored row.
The next row reads cached values instead of replaying previous passes
on every lookup. Reading an unallocated table entry gives the retained
all-top default, regardless of the scheme's reserved width. -/
private def joinedRecordTable (scheme : Scheme) (formal : Bool) :
    JoinCallableProposal.AssignmentTable.Table :=
  let rows := scheme.bounds
  let source := JoinCallableProposal.AssignmentTable.pass ∅ step rows
  let offered := JoinCallableProposal.AssignmentTable.pass source feedArrow rows
  let seeded := JoinCallableProposal.AssignmentTable.pass offered JoinCallableProposal.seedRecord rows
  let replayed := JoinCallableProposal.AssignmentTable.pass seeded JoinCallableProposal.replay rows
  let aligned := if formal then JoinCallableProposal.AssignmentTable.pass replayed JoinCallableProposal.relayFormalRecord rows else replayed
  JoinCallableProposal.AssignmentTable.pass (JoinCallableProposal.AssignmentTable.pass aligned feedArrow rows.reverse) feedArrow rows

def proposeJoinedRecord (scheme : Scheme) : Assignment scheme.parameters :=
  JoinCallableProposal.AssignmentTable.read (joinedRecordTable scheme false)

theorem propose_joined_record_exact (scheme : Scheme) :
    proposeJoinedRecord scheme =
      let offered := scheme.bounds.foldl feedArrow (sourceOrderProposal scheme)
      let replayed := JoinCallableProposal.proposeRecord scheme offered
      let fields := scheme.bounds.reverse.foldl feedArrow replayed
      scheme.bounds.foldl feedArrow fields := by
  simp (disch := (repeat apply JoinCallableProposal.AssignmentTable.pass_wf); exact Std.TreeMap.Raw.WF.emptyc) only [proposeJoinedRecord,joinedRecordTable,Bool.false_eq_true,ite_false,
    JoinCallableProposal.AssignmentTable.read_pass _ _ step_outside,
    JoinCallableProposal.AssignmentTable.read_pass _ _ feed_arrow_outside,
    JoinCallableProposal.AssignmentTable.read_pass _ _ JoinCallableProposal.seed_record_outside,
    JoinCallableProposal.AssignmentTable.read_pass _ _ JoinCallableProposal.replay_outside,
    read_empty_assignment,JoinCallableProposal.proposeRecord,sourceOrderProposal]

private theorem joined_record_compatible (scheme : Scheme) :
    Intro.Compatible (proposeJoinedRecord scheme) := by
  rw [propose_joined_record_exact]
  exact fold_ok feedArrow feedArrow_ok _ _
    (fold_ok feedArrow feedArrow_ok _ _
      (JoinCallableProposal.propose_record_compatible _ _
        (fold_ok feedArrow feedArrow_ok _ _ (passes_compatible _ _ Intro.anyCompatible))))

def proposeViaRecordFormal (scheme : Scheme) : Assignment scheme.parameters :=
  JoinCallableProposal.AssignmentTable.read (joinedRecordTable scheme true)

theorem propose_via_record_formal_exact (scheme : Scheme) :
    proposeViaRecordFormal scheme =
      let offered := scheme.bounds.foldl feedArrow (sourceOrderProposal scheme)
      let evidence := JoinCallableProposal.proposeRecord scheme offered
      let formal := scheme.bounds.foldl JoinCallableProposal.relayFormalRecord evidence
      let fields := scheme.bounds.reverse.foldl feedArrow formal
      scheme.bounds.foldl feedArrow fields := by
  simp (disch := (repeat apply JoinCallableProposal.AssignmentTable.pass_wf); exact Std.TreeMap.Raw.WF.emptyc) only [proposeViaRecordFormal,joinedRecordTable,ite_true,
    JoinCallableProposal.AssignmentTable.read_pass _ _ step_outside,
    JoinCallableProposal.AssignmentTable.read_pass _ _ feed_arrow_outside,
    JoinCallableProposal.AssignmentTable.read_pass _ _ JoinCallableProposal.seed_record_outside,
    JoinCallableProposal.AssignmentTable.read_pass _ _ JoinCallableProposal.replay_outside,
    JoinCallableProposal.AssignmentTable.read_pass _ _ JoinCallableProposal.relay_formal_record_outside,
    read_empty_assignment,JoinCallableProposal.proposeRecord,sourceOrderProposal]

private theorem record_formal_compatible (scheme : Scheme) :
    Intro.Compatible (proposeViaRecordFormal scheme) := by
  rw [propose_via_record_formal_exact]
  exact fold_ok feedArrow feedArrow_ok _ _
    (fold_ok feedArrow feedArrow_ok _ _
      (fold_ok _ JoinCallableProposal.relay_formal_record_compatible _ _
        (JoinCallableProposal.propose_record_compatible _ _
          (fold_ok feedArrow feedArrow_ok _ _ (passes_compatible _ _ Intro.anyCompatible)))))

def checksJoinedRecord (scheme : Scheme) : Bool :=
  JoinCallableProposal.eligibleRecord scheme &&
    (verifies scheme (JoinCallableProposal.AssignmentTable.read (joinedRecordTable scheme false)) ||
      verifies scheme (JoinCallableProposal.AssignmentTable.read (joinedRecordTable scheme true)))

/-- The old outer check with explicit allocation and traversal limits.
This is a specification of the removed guard, not an inference path. -/
private def gatedJoinedRecord (width rows : Nat) (s : Scheme) : Bool :=
  s.parameters ≤ width && s.bounds.length ≤ rows && checksJoinedRecord s

/-- At input-derived bounds the old wrapper and the unrestricted check
agree. Both candidates and the final checker traverse the original rows. -/
theorem joined_record_bounds_sufficient (width rows : Nat) (s : Scheme)
    (w : s.parameters ≤ width) (r : s.bounds.length ≤ rows) :
    gatedJoinedRecord width rows s = checksJoinedRecord s := by
  simp [gatedJoinedRecord, w, r]

/-- Relaxing the wrapper preserves every prior witness, not just cases
from a test panel. Its check still uses the same two candidates. -/
theorem joined_record_preserves_success (width rows : Nat) (s : Scheme)
    (old : gatedJoinedRecord width rows s = true) : checksJoinedRecord s = true :=
  (Bool.and_eq_true_iff.mp old).2

theorem joined_record_instance (scheme : Scheme) (yes : checksJoinedRecord scheme = true) :
    ∃ type, scheme.Instance type := by
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp yes).2 with relay | projected
  · exact ⟨_,checked_instance scheme _ (joined_record_compatible scheme) relay⟩
  · exact ⟨_,checked_instance scheme _ (record_formal_compatible scheme) projected⟩

private theorem feed_evidence_outside {n : Nat} :
    JoinCallableProposal.AssignmentTable.Outside (n := n) feedEvidence := by
  intro a b i outside
  unfold feedEvidence
  split
  · rename_i source key
    have clear : i.val ≠ key.val := by
      simpa [JoinCallableProposal.AssignmentTable.rowKeys,GraphFreeDemand.keys] using
        (fun eq : i.val = key.val => outside (by simp [JoinCallableProposal.AssignmentTable.rowKeys,GraphFreeDemand.keys,eq]))
    split
    · intro p; rfl
    · exact install_outside _ _ _ _ _ clear
  · intro p; rfl

private theorem relay_formal_outside {n : Nat} :
    JoinCallableProposal.AssignmentTable.Outside (n := n) relayFormal := by
  intro a b i outside
  unfold relayFormal
  split
  · rename_i formal received lhs rhs
    have clear : i.val ≠ formal.val := by
      intro eq
      exact outside (by simp [JoinCallableProposal.AssignmentTable.rowKeys,GraphFreeDemand.keys,eq])
    split <;> first | exact install_outside _ _ _ _ _ clear | (intro p; rfl)
  · intro p; rfl

private theorem push_demand_fuel_sufficient {n : Nat} (p : Ty (Fin n) .producer)
    (a : Assignment n) (d : Demand) (f g : Nat)
    (left : GroundCheck.nodeCount p ≤ f) (right : GroundCheck.nodeCount p ≤ g) :
    pushDemandFor f a p d = pushDemandFor g a p d := by
  cases f with
  | zero => cases p <;> simp [GroundCheck.nodeCount] at left
  | succ f =>
    cases g with
    | zero => cases p <;> simp [GroundCheck.nodeCount] at right
    | succ g =>
      cases p with
      | arrow input out =>
        cases d <;> try rfl
        case arrow need cod =>
          apply push_demand_fuel_sufficient out a cod f g
          all_goals simp [GroundCheck.nodeCount] at left right; omega
      | union p q =>
        change pushDemandFor f (pushDemandFor f a p d) q d =
          pushDemandFor g (pushDemandFor g a p d) q d
        have smaller : pushDemandFor f a p d = pushDemandFor g a p d := by
          apply push_demand_fuel_sufficient p a d f g
          all_goals simp [GroundCheck.nodeCount] at left right; omega
        rw [smaller]
        apply push_demand_fuel_sufficient q _ d f g
        all_goals simp [GroundCheck.nodeCount] at left right; omega
      | _ => rfl
termination_by GroundCheck.nodeCount p
decreasing_by all_goals simp_wf; simp_all [GroundCheck.nodeCount]; omega

private theorem push_demand_for_outside {n : Nat} (fuel : Nat) (a : Assignment n)
    (p : Ty (Fin n) .producer) (d : Demand) (i : Fin n)
    (outside : i.val ∉ GraphFreeDemand.keys p) :
    JoinCallableProposal.AssignmentTable.SameAt (pushDemandFor fuel a p d) a i := by
  induction fuel generalizing a p d with
  | zero => intro sign; rfl
  | succ fuel ih =>
    unfold pushDemandFor
    split
    · exact install_outside _ _ _ _ _ (by simpa [GraphFreeDemand.keys] using outside)
    · apply ih
      exact fun mem => outside (by simp [GraphFreeDemand.keys,mem])
    · have clear := (by simpa [GraphFreeDemand.keys] using outside : _ ∧ _)
      intro sign
      exact (ih _ _ _ clear.2 sign).trans (ih _ _ _ clear.1 sign)
    · intro sign; rfl

private theorem feed_argument_outside {n : Nat} :
    JoinCallableProposal.AssignmentTable.Outside (n := n) feedArgument := by
  intro a b i outside
  cases b with
  | subtype => intro p; rfl
  | accepts v d =>
    apply push_demand_for_outside
    intro mem
    exact outside (by simp [JoinCallableProposal.AssignmentTable.rowKeys,mem])

private theorem feed_if_needed_outside {n : Nat} :
    JoinCallableProposal.AssignmentTable.Outside (n := n) feedIfNeeded := by
  intro a b i outside
  unfold feedIfNeeded
  split
  · split
    · intro p; rfl
    · exact feed_argument_outside a _ i outside
  · intro p; rfl

private theorem identity_record_written {n : Nat} (a : Assignment n) (b : Bound (Fin n))
    (key out : Fin n) (ty : MonoTy) (got : identityRecord a b = some (key,out,ty)) :
    key.val ∈ JoinCallableProposal.AssignmentTable.rowKeys b ∧
      out.val ∈ JoinCallableProposal.AssignmentTable.rowKeys b := by
  unfold identityRecord at got
  split at got
  · split at got
    · split at got
      · cases got
        simp [JoinCallableProposal.AssignmentTable.rowKeys,GraphFreeDemand.keys]
      · cases got
        simp [JoinCallableProposal.AssignmentTable.rowKeys,GraphFreeDemand.keys]
      · contradiction
    · contradiction
  · contradiction

private theorem replay_identity_outside {n : Nat} :
    JoinCallableProposal.AssignmentTable.Outside (n := n) replayIdentityRecord := by
  intro a b i outside
  unfold replayIdentityRecord
  cases h : identityRecord a b with
  | none => exact feed_arrow_outside a b i outside
  | some tuple =>
    rcases tuple with ⟨key,out,ty⟩
    obtain ⟨left,right⟩ := identity_record_written a b key out ty h
    have ht : i.val ≠ key.val := fun eq => outside (eq.symm ▸ left)
    have hp : i.val ≠ out.val := fun eq => outside (eq.symm ▸ right)
    intro p
    exact (install_outside _ _ _ _ _ hp p).trans (install_outside _ _ _ _ _ ht p)

private def formalTable (s : Scheme) (source : Bool) :
    JoinCallableProposal.AssignmentTable.Table :=
  let early := if source then JoinCallableProposal.AssignmentTable.pass ∅ step s.bounds else ∅
  let before := JoinCallableProposal.AssignmentTable.pass early feedEvidence s.bounds.reverse
  let formals := JoinCallableProposal.AssignmentTable.pass before relayFormal s.bounds
  let replay := JoinCallableProposal.AssignmentTable.pass formals replayIdentityRecord s.bounds.reverse
  let again := JoinCallableProposal.AssignmentTable.pass replay feedArrow s.bounds.reverse
  JoinCallableProposal.AssignmentTable.pass again feedIfNeeded s.bounds

private theorem formal_table_direct (s : Scheme) :
    JoinCallableProposal.AssignmentTable.read (formalTable s false) =
      formalProposalFrom s anyModel := by
  simp (disch := (repeat apply JoinCallableProposal.AssignmentTable.pass_wf); exact Std.TreeMap.Raw.WF.emptyc)
    only [formalTable,Bool.false_eq_true,ite_false,
      JoinCallableProposal.AssignmentTable.read_pass _ _ feed_if_needed_outside,
      JoinCallableProposal.AssignmentTable.read_pass _ _ feed_arrow_outside,
      JoinCallableProposal.AssignmentTable.read_pass _ _ replay_identity_outside,
      JoinCallableProposal.AssignmentTable.read_pass _ _ relay_formal_outside,
      JoinCallableProposal.AssignmentTable.read_pass _ _ feed_evidence_outside,
      read_empty_assignment,formalProposalFrom]

private theorem formal_table_source (s : Scheme) :
    JoinCallableProposal.AssignmentTable.read (formalTable s true) =
      formalProposalFrom s (sourceOrderProposal s) := by
  simp (disch := (repeat apply JoinCallableProposal.AssignmentTable.pass_wf); exact Std.TreeMap.Raw.WF.emptyc)
    only [formalTable,ite_true,
      JoinCallableProposal.AssignmentTable.read_pass _ _ feed_if_needed_outside,
      JoinCallableProposal.AssignmentTable.read_pass _ _ feed_arrow_outside,
      JoinCallableProposal.AssignmentTable.read_pass _ _ replay_identity_outside,
      JoinCallableProposal.AssignmentTable.read_pass _ _ relay_formal_outside,
      JoinCallableProposal.AssignmentTable.read_pass _ _ feed_evidence_outside,
      JoinCallableProposal.AssignmentTable.read_pass _ _ step_outside,
      read_empty_assignment,formalProposalFrom,sourceOrderProposal]

/-- Try the original two formal relay assignments without an outer size cap.
The structure test and verification of every original bound are unchanged. -/
def checksFormal (s : Scheme) : Bool :=
  s.bounds.any hasStructuredInput &&
    (verifies s (JoinCallableProposal.AssignmentTable.read (formalTable s false)) ||
      verifies s (JoinCallableProposal.AssignmentTable.read (formalTable s true)))

private def previouslyGatedFormal (scheme : Scheme) : Bool :=
  scheme.parameters ≤ 128 && scheme.bounds.length ≤ 96 &&
    scheme.bounds.any hasStructuredInput &&
    (verifies scheme (formalProposalFrom scheme anyModel) ||
      verifies scheme (formalProposalFrom scheme (sourceOrderProposal scheme)))

theorem formal_previous_exact (s : Scheme) :
    previouslyGatedFormal s = (s.parameters ≤ 128 && s.bounds.length ≤ 96 && checksFormal s) := by
  simp [previouslyGatedFormal,checksFormal,formal_table_direct,formal_table_source,Bool.and_assoc]

theorem formal_preserves_previous (s : Scheme)
    (yes : previouslyGatedFormal s = true) : checksFormal s = true := by
  rw [formal_previous_exact] at yes
  exact (Bool.and_eq_true_iff.mp yes).2

theorem checked_formal_instance (s : Scheme) (yes : checksFormal s = true) :
    ∃ t, s.Instance t := by
  simp only [checksFormal,formal_table_direct,formal_table_source] at yes
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp yes).2 with empty | shaped
  · exact ⟨_,checked_instance s _ (formalProposal_compatible s _ Intro.anyCompatible) empty⟩
  · exact ⟨_,checked_instance s _
      (formalProposal_compatible s _ (passes_compatible _ _ Intro.anyCompatible)) shaped⟩


private def formalTaut {n : Nat} : Bound (Fin n) := .subtype .unit .unit

private abbrev formalPad (s : Scheme) (k : Nat) : Scheme :=
  ⟨s.parameters,s.bounds ++ List.replicate k formalTaut,s.body⟩

private theorem fold_formal_taut {n : Nat}
    (u : Assignment n → Bound (Fin n) → Assignment n)
    (inert : ∀ a, u a formalTaut = a) (k : Nat) (a : Assignment n) :
    (List.replicate k formalTaut).foldl u a = a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,inert,ih]

private theorem formal_folds_ignore_taut (s : Scheme) (k : Nat) (a : Assignment s.parameters) :
    formalProposalFrom (formalPad s k) a = formalProposalFrom s a := by
  unfold formalProposalFrom
  simp only [formalPad,List.reverse_append,List.reverse_replicate,List.foldl_append]
  repeat' first
    | rw [fold_formal_taut feedEvidence (by intro; rfl)]
    | rw [fold_formal_taut relayFormal (by intro; rfl)]
    | rw [fold_formal_taut replayIdentityRecord (by intro; rfl)]
    | rw [fold_formal_taut feedArrow (by intro; rfl)]
    | rw [fold_formal_taut feedIfNeeded (by intro; rfl)]

private theorem formal_source_ignore_taut (s : Scheme) (k : Nat) :
    sourceOrderProposal (formalPad s k) = sourceOrderProposal s := by
  unfold sourceOrderProposal
  simp only [formalPad,List.foldl_append]
  rw [fold_formal_taut step (by intro; rfl)]

private theorem formal_verify_taut (s : Scheme) (k : Nat) (a : Assignment s.parameters) :
    verifies (formalPad s k) a = verifies s a := by
  have ok : checks a formalTaut = true := by
    change SubtypeWitness.check .unit .unit = true
    decide +kernel
  simp [verifies,formalPad,List.all_append,ok]

theorem checks_formal_ignores_tautologies (s : Scheme) (k : Nat) :
    checksFormal (formalPad s k) = checksFormal s := by
  simp only [checksFormal,formal_table_direct,formal_table_source,
    formal_folds_ignore_taut,formal_source_ignore_taut,formal_verify_taut]
  simp [List.any_append,hasStructuredInput,formalTaut]

theorem formal_real_row_cap_failure (s : Scheme) (k : Nat)
    (positive : checksFormal s = true) (beyond : 96 < s.bounds.length + k) :
    previouslyGatedFormal (formalPad s k) = false ∧ checksFormal (formalPad s k) = true ∧
      ∃ t, (formalPad s k).Instance t := by
  have ok := (checks_formal_ignores_tautologies s k).trans positive
  refine ⟨?_,ok,checked_formal_instance _ ok⟩
  rw [formal_previous_exact]
  simp [formalPad,Nat.not_le_of_gt beyond]


def previousCandidateOrder (scheme : Scheme) : Bool :=
  checksSharedProjection scheme || BottomCertificateC711.allUpper scheme || checksJoinedCallable scheme || checksJoinedRecord scheme ||
    (treeCandidates scheme || checksSharedCall scheme) ||
    checksFormal scheme || checksSplitProjection scheme || graphOrMixed scheme

private def heuristicOrder (scheme : Scheme) : Bool :=
  checksSharedProjection scheme || BottomCertificateC711.allUpper scheme || checksJoinedCallable scheme || checksJoinedRecord scheme ||
    (if preferSharedCall scheme then checksSharedCall scheme || treeCandidates scheme
      else treeCandidates scheme || checksSharedCall scheme) ||
    checksFormal scheme || checksSplitProjection scheme || checksMixed scheme

/-- Changing priority does not add/remove any witness or adjust the
meaning of rejection. The Boolean result is identical on every scheme. -/
private theorem heuristic_order_eq (scheme : Scheme)
    (direct : exactGraph scheme = none) (normalized : GraphNormalize.decision scheme = none) :
    heuristicOrder scheme = previousCandidateOrder scheme := by
  unfold heuristicOrder previousCandidateOrder
  simp only [graphOrMixed,direct,normalized,Option.getD_none]
  by_cases early : preferSharedCall scheme = true
  · simp only [early,ite_true]
    rw [Bool.or_comm (checksSharedCall scheme) (treeCandidates scheme)]
  · simp [early]

private theorem previous_witnessed (scheme : Scheme) (ok : previousCandidateOrder scheme = true) :
    ∃ type, scheme.Instance type := by
  simp only [previousCandidateOrder,treeCandidates,Bool.or_eq_true] at ok
  repeat' rcases ok with ok | ok
  all_goals first
    | exact sharedProjection_instance scheme ok
    | exact BottomCertificateC711.witnessed scheme ok
    | exact joined_callable_instance scheme ok
    | exact joined_record_instance scheme ok
    | exact legacy_checksReplayRecord_instance scheme ok
    | exact ⟨_,checked_instance scheme _ (passes_compatible _ _ Intro.anyCompatible) ok⟩
    | exact ⟨_,guided_instance scheme ok⟩
    | exact ⟨_,checked_instance scheme _ (backwards_ok scheme) ok⟩
    | exact ⟨_,seeded_instance scheme ok⟩
    | exact ⟨_,reverseSeeded_instance scheme ok⟩
    | exact checkedBottom_instance scheme ok
    | exact combinedProjection_instance scheme ok
    | exact checksNested_instance scheme ok
    | exact checksReplayRecord_instance scheme ok
    | exact sharedCall_instance scheme ok
    | exact checked_formal_instance scheme ok
    | exact split_projection_instance scheme ok
    | exact graph_or_mixed_instance scheme ok

/-- Inl is a two-sided, semantically exact verdict. Inr reports
only whether an older witness candidate succeeded. In particular
an inr false is not evidence of impossibility. -/
private def legacyInspect (scheme : Scheme) : Sum Bool Bool :=
  match exactGraph scheme with
  | some v => .inl v
  | none =>
    match GraphNormalize.decision scheme with
    | some v => .inl v
    | none => .inr (heuristicOrder scheme)

private def legacyHasWitness (scheme : Scheme) : Bool :=
  match legacyInspect scheme with
  | .inl result | .inr result => result

private theorem legacy_inspect_exact_negative (scheme : Scheme) (no : legacyInspect scheme = .inl false) :
    ¬ ∃ t, scheme.Instance t := by
  cases direct : exactGraph scheme with
  | some verdict =>
    have value : verdict = false := by simpa [legacyInspect,direct] using no
    exact exact_graph_negative scheme (value ▸ direct)
  | none =>
    cases normalized : GraphNormalize.decision scheme with
    | none => simp [legacyInspect,direct,normalized] at no
    | some verdict =>
      have value : verdict = false := by simpa [legacyInspect,direct,normalized] using no
      exact GraphNormalize.no_has_no_model scheme (value ▸ normalized)

private theorem legacy_priority_preserves_result (scheme : Scheme) :
    legacyHasWitness scheme = previousCandidateOrder scheme := by
  cases first : exactGraph scheme with
  | none =>
    cases second : GraphNormalize.decision scheme with
    | none => simpa [legacyHasWitness,legacyInspect,first,second] using heuristic_order_eq scheme first second
    | some verdict =>
      cases verdict
      · have no : previousCandidateOrder scheme = false :=
          Bool.eq_false_iff.mpr (fun yes =>
            GraphNormalize.no_has_no_model scheme second (previous_witnessed scheme yes))
        simp [legacyHasWitness,legacyInspect,first,second,no]
      · simp [legacyHasWitness,legacyInspect,previousCandidateOrder,graphOrMixed,first,second]
  | some verdict =>
    cases verdict
    · have no : previousCandidateOrder scheme = false :=
        Bool.eq_false_iff.mpr (fun yes =>
          exact_graph_negative scheme first (previous_witnessed scheme yes))
      simp [legacyHasWitness,legacyInspect,first,no]
    · simp [legacyHasWitness,legacyInspect,previousCandidateOrder,graphOrMixed,first]

private theorem legacy_decided_original (scheme : Scheme) (answer : Bool)
    (known : exactGraph scheme = some answer) : legacyHasWitness scheme = answer := by
  simp [legacyHasWitness,legacyInspect,known]

private theorem legacy_decided_normalized (scheme : Scheme) (answer : Bool)
    (none : exactGraph scheme = Option.none) (known : GraphNormalize.decision scheme = some answer) :
    legacyHasWitness scheme = answer := by
  simp [legacyHasWitness,legacyInspect,none,known]


/-- The old exact graph is a fast presentation of the same existence
question. When it does not read the packet, the finite-tree decision
settles every eligible packet without trying an arbitrary depth. -/
private def exactDecision (scheme : Scheme) : Option Bool :=
  (ConstraintLanguage.checkWrittenOutputGraph scheme).orElse (fun _ =>
    if FiniteTree.eligible scheme then some (FiniteTree.totalDecision scheme) else none)

private theorem exact_decision_semantics (scheme : Scheme) (answer : Bool)
    (found : exactDecision scheme = some answer) :
    answer = true ↔ ∃ t, scheme.Instance t := by
  cases prior : ConstraintLanguage.checkWrittenOutputGraph scheme with
  | some x =>
    have eq : x = answer := by simpa [exactDecision,prior] using found
    exact eq ▸ ConstraintLanguage.check_written_output_graph_exact scheme x prior
  | none =>
    by_cases allowed : FiniteTree.eligible scheme = true
    · have eq : FiniteTree.totalDecision scheme = answer := by
        simpa [exactDecision,prior,allowed] using found
      exact eq ▸ FiniteTree.totalDecision_iff scheme allowed
    · simp [exactDecision,prior,allowed] at found

theorem exact_decision_of_eligible (scheme : Scheme) (allowed : FiniteTree.eligible scheme = true) :
    exactDecision scheme = some (FiniteTree.totalDecision scheme) := by
  cases prior : ConstraintLanguage.checkWrittenOutputGraph scheme with
  | none => simp [exactDecision,prior,allowed]
  | some v =>
    have eq : v = FiniteTree.totalDecision scheme := Bool.eq_iff_iff.mpr
      ((ConstraintLanguage.check_written_output_graph_exact scheme v prior).trans
        (FiniteTree.totalDecision_iff scheme allowed).symm)
    simp [exactDecision,prior,eq]

/-- Only a packet outside the finite-tree theorem can reach the old
candidate search. Failure of a legacy witness stays inconclusive. -/
def inspect (scheme : Scheme) : Sum Bool Bool :=
  match exactDecision scheme with
  | some answer => .inl answer
  | none => legacyInspect scheme

def hasWitness (scheme : Scheme) : Bool :=
  match inspect scheme with
  | .inl result | .inr result => result

private theorem decided_exact (scheme : Scheme) (answer : Bool)
    (found : exactDecision scheme = some answer) :
    inspect scheme = .inl answer ∧ hasWitness scheme = answer := by
  simp [inspect,hasWitness,found]

theorem decided_common (scheme : Scheme) (answer : Bool)
    (found : ConstraintLanguage.checkWrittenOutputGraph scheme = some answer) :
    inspect scheme = .inl answer ∧ hasWitness scheme = answer :=
  decided_exact scheme answer (by simp [exactDecision,found])

theorem inspect_of_eligible (scheme : Scheme) (allowed : FiniteTree.eligible scheme = true) :
    inspect scheme = .inl (FiniteTree.totalDecision scheme) :=
  (decided_exact scheme _ (exact_decision_of_eligible scheme allowed)).1

theorem has_witness_iff_eligible (scheme : Scheme) (allowed : FiniteTree.eligible scheme = true) :
    hasWitness scheme = true ↔ ∃ t, scheme.Instance t := by
  rw [(decided_exact scheme _ (exact_decision_of_eligible scheme allowed)).2]
  exact FiniteTree.totalDecision_iff scheme allowed

/-- This entry is used only with the emitted-language eligibility
theorem. Its computational dependency graph contains no legacy retry. -/
def decideEmitted (scheme : Scheme) : Bool := (exactDecision scheme).getD false

theorem decide_emitted_eq_total (s : Scheme) (eligible : FiniteTree.eligible s = true) :
    decideEmitted s = FiniteTree.totalDecision s := by
  simp [decideEmitted,exact_decision_of_eligible s eligible]

theorem decide_emitted_eq_witness (s : Scheme) (eligible : FiniteTree.eligible s = true) :
    decideEmitted s = hasWitness s := by
  rw [decide_emitted_eq_total s eligible,
    (decided_exact s _ (exact_decision_of_eligible s eligible)).2]

theorem decide_emitted_exact (s : Scheme) (eligible : FiniteTree.eligible s = true) :
    decideEmitted s = true ↔ ∃ t, s.Instance t := by
  rw [decide_emitted_eq_total s eligible]
  exact FiniteTree.totalDecision_iff s eligible

theorem inspect_exact_negative (scheme : Scheme) (no : inspect scheme = .inl false) :
    ¬ ∃ t, scheme.Instance t := by
  cases h : exactDecision scheme with
  | none => exact legacy_inspect_exact_negative scheme (by simpa [inspect,h] using no)
  | some answer =>
    have falseAnswer : answer = false := by simpa [inspect,h] using no
    subst answer
    exact fun model => Bool.false_ne_true ((exact_decision_semantics scheme false h).mpr model)

theorem witnessed (scheme : Scheme) (ok : hasWitness scheme = true) :
    ∃ t, scheme.Instance t := by
  cases h : exactDecision scheme with
  | none =>
    have old : legacyHasWitness scheme = true := by simpa [hasWitness,legacyHasWitness,inspect,h] using ok
    exact previous_witnessed scheme ((legacy_priority_preserves_result scheme).symm ▸ old)
  | some answer =>
    exact (exact_decision_semantics scheme answer h).mp ((decided_exact scheme answer h).2.symm.trans ok)

theorem priority_preserves_result (scheme : Scheme)
    (unknown : ConstraintLanguage.checkWrittenOutputGraph scheme = none)
    (uncovered : FiniteTree.eligible scheme = false) :
    hasWitness scheme = previousCandidateOrder scheme := by
  have absent : exactDecision scheme = none := by simp [exactDecision,unknown,uncovered]
  simpa [legacyHasWitness,hasWitness,inspect,absent] using legacy_priority_preserves_result scheme

/-- An earlier, independently certified positive is never lost. -/
theorem legacy_acceptance_preserved (scheme : Scheme)
    (old : previousCandidateOrder scheme = true) : hasWitness scheme = true := by
  cases h : exactDecision scheme with
  | none =>
    simpa [legacyHasWitness,hasWitness,inspect,h] using (legacy_priority_preserves_result scheme).trans old
  | some a =>
    exact (decided_exact scheme a h).2.trans
      ((exact_decision_semantics scheme a h).mpr (previous_witnessed scheme old))

private theorem accept_exact (scheme : Scheme) (answer : Bool)
    (exactAnswer : answer = true ↔ ∃ t, scheme.Instance t)
    (legacy : legacyHasWitness scheme = answer) :
    hasWitness scheme = answer := by
  cases seen : exactDecision scheme with
  | none => simpa [hasWitness,inspect,legacyHasWitness,seen] using legacy
  | some actual =>
    have agree : actual = true ↔ answer = true :=
      (exact_decision_semantics scheme actual seen).trans exactAnswer.symm
    exact (decided_exact scheme actual seen).2.trans (Bool.eq_iff_iff.mpr agree)

theorem decided_original (scheme : Scheme) (answer : Bool)
    (known : exactGraph scheme = some answer) : hasWitness scheme = answer := by
  apply accept_exact scheme answer _ (legacy_decided_original scheme answer known)
  cases answer with
  | true =>
    refine ⟨fun _ => graph_or_mixed_instance scheme (by simp [graphOrMixed,known]), fun _ => rfl⟩
  | false =>
    exact ⟨fun no => False.elim (Bool.false_ne_true no),
      fun model => False.elim (exact_graph_negative scheme known model)⟩

theorem decided_normalized (scheme : Scheme) (answer : Bool)
    (none : exactGraph scheme = Option.none) (known : GraphNormalize.decision scheme = some answer) :
    hasWitness scheme = answer := by
  apply accept_exact scheme answer _ (legacy_decided_normalized scheme answer none known)
  cases answer with
  | true => exact ⟨fun _ => GraphNormalize.yes_has_model scheme known,fun _ => rfl⟩
  | false =>
    exact ⟨fun no => False.elim (Bool.false_ne_true no),
      fun model => False.elim (GraphNormalize.no_has_no_model scheme known model)⟩

theorem first_proposal_accepts (scheme : Scheme) (ready : verifies scheme (proposal scheme) = true) :
    hasWitness scheme = true := by
  apply legacy_acceptance_preserved
  simp [previousCandidateOrder,treeCandidates,ready]

/-- The lexical path used at the fixed entry. A failed witness proposal
is not a proof that the source is untypable. -/
def run (env : Env) (e : Expr) : Option Scheme :=
  match generate env e with
  | some scheme => if hasWitness scheme then some scheme else none
  | none => none

theorem run_sound (env : Env) (e : Expr) (scheme : Scheme)
    (ok : run env e = some scheme) :
    (∃ type, scheme.Instance type) ∧
      ∀ type, scheme.Instance type → Typing env e type := by
  unfold run at ok
  cases h : generate env e with
  | none => simp [h] at ok
  | some pack =>
    by_cases w : hasWitness pack = true
    · simp [h,w] at ok
      subst scheme
      exact ⟨witnessed _ w,fun type inst => generated_sound env e _ h type inst⟩
    · simp [h,w] at ok

private def emptyEnv : Env := ⟨[],[]⟩

def selfApplication : Expr := .lam (.app (.var 0) (.var 0))
def selfScheme : Scheme := ⟨4,
  [.subtype (.param 2) (.arrow (.param 0) (.param 1))],
  .arrow (.inter (.param 0) (.param 2)) (.param 1)⟩

/-- The AST goes through the same variable, lambda and call generator and
witness checker as all other accepted expressions. -/
theorem self_application_returns :
    run emptyEnv selfApplication = some selfScheme := by
  have yes := legacy_acceptance_preserved selfScheme rfl
  have generated : generate emptyEnv selfApplication = some selfScheme := rfl
  simp [run,generated,yes]

private def selfModel (p : Polarity) (i : Fin 4) : Ty Empty p :=
  if i.val = 0 then .int
  else if i.val = 1 then .bool
  else if i.val = 2 then .arrow .int .bool
  else .any

private theorem mirrorInt (casts : CastTable) (k : Nat) (q : Probe)
    (holds : q.holdsAt casts k (.int : MonoTy)) :
    q.holdsAt casts k (.int : Demand) := by
  cases k <;> cases q <;> exact holds

private theorem mirrorBool (casts : CastTable) (k : Nat) (q : Probe)
    (holds : q.holdsAt casts k (.bool : MonoTy)) :
    q.holdsAt casts k (.bool : Demand) := by
  cases k <;> cases q <;> exact holds

private theorem mirrorArrow (casts : CastTable) (k : Nat) (q : Probe)
    (holds : q.holdsAt casts k (.arrow .int .bool : MonoTy)) :
    q.holdsAt casts k (.arrow .int .bool : Demand) := by
  cases k <;> cases q <;> try exact holds
  case zero.call a r => exact ⟨True.intro,mirrorBool casts 0 r holds.2⟩
  case succ.call k a r => exact ⟨fun p h => holds.1 p (mirrorInt CastTable.empty k p h),
    mirrorBool casts (k+1) r holds.2⟩

private theorem selfCompatible : Intro.Compatible selfModel := by
  intro i casts k q held
  by_cases x : i.val = 0
  · simp [selfModel,x] at held ⊢
    exact mirrorInt casts k q held
  · by_cases z : i.val = 1
    · simp [selfModel,z] at held ⊢
      exact mirrorBool casts k q held
    · by_cases f : i.val = 2
      · simp [selfModel,f] at held ⊢
        exact mirrorArrow casts k q held
      · simp [selfModel,x,z,f] at held ⊢
        exact Intro.anyCompatible i casts k q held

/-- The actually returned scheme has the same specified finite self-application
instance as the frozen declarative smoke test. -/
theorem self_application_has_finite_instance :
    selfScheme.Instance (.arrow (.inter .int (.arrow .int .bool)) .bool) := by
  refine ⟨selfModel,selfCompatible,?_,rfl⟩
  intro b used
  change b ∈ [Bound.subtype (Ty.param (2 : Fin 4))
       (Ty.arrow (p := .producer) (Ty.param 0) (Ty.param 1))] at used
  have equal := List.mem_singleton.mp used
  subst b
  exact Order.subtype_refl (.arrow .int .bool)

end Yulang.Goal.LexicalWitness

namespace Yulang.Goal.LexicalAllocation
open Lexical ProjectionGraph

def InWindow {n : Nat} (start width : Nat) (i : Fin n) : Prop :=
  start ≤ i.val ∧ i.val < start + width

structure ForestAt {n : Nat} (start width : Nat) (edges : List (Edge n)) : Prop where
  endpoints : ∀ e ∈ edges, InWindow start width e.receiver ∧ InWindow start width e.payload
  parent : ∀ e ∈ edges, ∀ f ∈ edges, e.payload = f.payload → e = f
  rank : ∃ r : Fin n → Nat, ∀ e ∈ edges, r e.receiver < r e.payload

private theorem empty {n : Nat} (start width : Nat) : ForestAt start width ([] : List (Edge n)) := by
  exact ⟨by simp, by simp, ⟨fun _ => 0, by simp⟩⟩

private theorem widen {n : Nat} {s w a b : Nat} {edges : List (Edge n)}
    (h : ForestAt s w edges) (lo : a ≤ s) (hi : s+w ≤ a+b) : ForestAt a b edges := by
  refine ⟨?_,h.parent,h.rank⟩
  intro e used
  obtain ⟨⟨l₁,h₁⟩,⟨l₂,h₂⟩⟩ := h.endpoints e used
  exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩

private theorem append {n : Nat} {s a b : Nat} {l r : List (Edge n)}
    (hl : ForestAt s a l) (hr : ForestAt (s+a) b r) :
    ForestAt s (a+b) (l++r) := by
  have left : ForestAt s (a+b) l := widen hl (by omega) (by omega)
  have right : ForestAt s (a+b) r := widen hr (by omega) (by omega)
  constructor
  · intro e mem
    rcases List.mem_append.mp mem with h | h
    · exact left.endpoints e h
    · exact right.endpoints e h
  · intro e he f hf eq
    rcases List.mem_append.mp he with el | er <;> rcases List.mem_append.mp hf with fl | fr
    · exact hl.parent e el f fl eq
    · have le := (hl.endpoints e el).2.2
      have ge := (hr.endpoints f fr).2.1
      have q := congrArg Fin.val eq
      omega
    · have ge := (hr.endpoints e er).2.1
      have le := (hl.endpoints f fl).2.2
      have q := congrArg Fin.val eq
      omega
    · exact hr.parent e er f fr eq
  · obtain ⟨rl, pl⟩ := hl.rank
    obtain ⟨rr, pr⟩ := hr.rank
    refine ⟨fun i => if i.val < s+a then rl i else rr i, ?_⟩
    intro e mem
    rcases List.mem_append.mp mem with el | er
    · obtain ⟨lhs,rhs⟩ := hl.endpoints e el
      simp only [ite_eq_left lhs.2, ite_eq_left rhs.2]
      exact pl e el
    · obtain ⟨lhs,rhs⟩ := hr.endpoints e er
      simp only [ite_eq_right (Nat.not_lt_of_ge lhs.1), ite_eq_right (Nat.not_lt_of_ge rhs.1)]
      exact pr e er

private theorem push {n : Nat} {s w label : Nat} {edges : List (Edge n)}
    {parent child : Fin n} (old : ForestAt (s+1) w edges)
    (receiver : InWindow (s+1) w parent) (result : child.val = s) :
    ForestAt s (1+w) (⟨parent,label,child⟩ :: edges) := by
  let wider : ForestAt s (1+w) edges := widen old (by omega) (by omega)
  have fresh : ∀ e ∈ edges, e.payload ≠ child := by
    intro e he eq
    have prev := (old.endpoints e he).2.1
    have q := congrArg Fin.val eq
    omega
  have notParent : parent ≠ child := by
    intro eq
    have prev := receiver.1
    have q := congrArg Fin.val eq
    omega
  constructor
  · intro e he
    rcases List.mem_cons.mp he with rfl | later
    · change InWindow s (1+w) parent ∧ InWindow s (1+w) child
      exact ⟨⟨by have h := receiver.1; omega,by have h := receiver.2; omega⟩,
        ⟨by omega,by omega⟩⟩
    · exact wider.endpoints e later
  · intro e he f hf eq
    rcases List.mem_cons.mp he with rfl | h <;> rcases List.mem_cons.mp hf with rfl | k
    · rfl
    · exact False.elim (fresh f k eq.symm)
    · exact False.elim (fresh e h eq)
    · exact old.parent e h f k eq
  · obtain ⟨r, ranks⟩ := old.rank
    refine ⟨fun i => if i = child then r parent + 1 else r i, ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | later
    · change (if parent = child then _ else _) < (if child = child then _ else _)
      simp [notParent]
    · have hrec : e.receiver ≠ child := by
        intro eq
        have ge := (old.endpoints e later).1.1
        have q := congrArg Fin.val eq
        omega
      simp only [ite_eq_right hrec, ite_eq_right (fresh e later)]
      exact ranks e later

private def BoundEdges {n : Nat} (xs : List (Bound (Fin n))) : List (Edge n) :=
  xs.filterMap ProjectionGraph.decode

private structure PacketAt {n : Nat} (s w : Nat) (packet : Packet n) : Prop where
  key : ∀ i, packet.body = .param i → InWindow s w i
  forest : ForestAt s w (BoundEdges packet.bounds)

private theorem renamed_key {n : Nat} (sig : Signature) (s : Nat)
    (h : s+sig.parameters ≤ n) {i : Fin n}
    (eq : renamedSignature sig s h = .param i) : InWindow s sig.parameters i := by
  unfold renamedSignature at eq
  cases b : sig.body <;> simp [b,AnnotationTy.toTy,Ty.subst] at eq
  subst i
  rename_i q
  exact ⟨by simp, by have lt := q.isLt; dsimp; omega⟩

private theorem project_at {n : Nat} {s w label : Nat} {source : Packet n} {result : Fin n}
    (small : result.val = s) (h : PacketAt (s+1) w source) :
    PacketAt s (1+w) (projection label result source) := by
  refine ⟨?_,?_⟩
  · intro i eq
    change Ty.param (p := .producer) result = Ty.param i at eq
    cases eq
    exact ⟨by omega,by omega⟩
  · cases b : source.body <;> simp [projection,BoundEdges,ProjectionGraph.decode,b]
    all_goals first
      | apply push h.forest (h.key _ b) small
      | exact widen h.forest (by omega) (by omega)

private theorem bind_call_at {n : Nat} {s w : Nat} {func : Packet n} {input output : Fin n}
    {bs : List (Bound (Fin n))} {ns : List (Need n)}
    (key : InWindow s w output)
    (h : ForestAt s w (BoundEdges func.bounds ++ BoundEdges bs)) :
    PacketAt s w (call func input output bs ns) := by
  refine ⟨?_,?_⟩
  · intro i same
    change Ty.param (p := .producer) output = Ty.param i at same
    cases same
    exact key
  · simpa [call,BoundEdges,ProjectionGraph.decode,List.filterMap_append] using h

/-- The plain lexical emitter allocates each decoded projection result
at a fresh site. Its parent's parameter lies in the already-emitted receiver;
a rank follows that allocation event order, not the numeric slot order. -/
private theorem packet_at (env : Env) (bank n : Nat)
    (enough : ∀ sig ∈ env.locals, sig.parameters ≤ bank) (expr : Expr) :
    ∀ depth start packet, emit env.locals bank n depth start expr = some packet →
      PacketAt start (slots bank expr) packet := by
  apply Expr.rec
    (motive_1 := fun e => ∀ depth start packet, emit env.locals bank n depth start e = some packet →
      PacketAt start (slots bank e) packet)
    (motive_2 := fun fields => ∀ depth start row, emitRow env.locals bank n depth start fields = some row →
      ForestAt start (slotsRow bank fields) (BoundEdges row.bounds))
    (motive_3 := fun _ => True)
    (motive_4 := fun pair => ∀ depth start packet, emit env.locals bank n depth start pair.2 = some packet →
      PacketAt start (slots bank pair.2) packet)
    (motive_5 := fun _ => True) (t := expr)
  all_goals try (intros; exact True.intro)
  case lit =>
    intro v depth start packet found
    simp [emit] at found
    subst packet
    refine ⟨?_, empty _ _⟩
    intro i h
    cases v <;> simp [Intro.literalBody] at h
  case var =>
    intro i depth start packet found
    by_cases bound : i < depth
    · by_cases room : start < n
      · simp [emit,bound,room] at found
        subst packet
        refine ⟨?_,empty _ _⟩
        intro j eq
        cases eq
        exact ⟨Nat.le_refl _,by have k := Nat.le_max_left 1 bank; simp only [slots]; omega⟩
      · simp [emit,bound,room] at found
    · cases sign : env.locals[i-depth]? with
      | none => simp [emit,bound,sign] at found
      | some sig =>
        by_cases room : start+sig.parameters ≤ n
        · simp [emit,bound,sign,room] at found
          subst packet
          refine ⟨?_,empty _ _⟩
          intro j eq
          obtain ⟨lo,hi⟩ := renamed_key sig start room eq
          have before := enough sig (List.mem_of_getElem? sign)
          have cap := Nat.le_max_right 1 bank
          exact ⟨lo,by simp only [slots]; omega⟩
        · simp [emit,bound,sign,room] at found
  case lam =>
    intro body ih depth start packet found
    cases sub : emit env.locals bank n (depth+1) start body with
    | none => simp [emit,sub] at found
    | some inner =>
      simp [emit,sub] at found
      subst packet
      exact ⟨by simp, (ih _ _ _ sub).forest⟩
  case field =>
    intro source label ih depth start packet found
    by_cases room : start<n
    · cases sub : emit env.locals bank n depth (start+1) source with
      | none => simp [emit,room,sub] at found
      | some prior =>
        simp [emit,room,sub] at found
        subst packet
        exact project_at rfl (ih _ _ _ sub)
    · simp [emit,room] at found
  case app =>
    intro fn arg fi ai depth start packet found
    by_cases skip : unsupportedArg depth arg = true
    · simp [emit,skip] at found
    · by_cases room : start+1<n
      · let input : Fin n := ⟨start,by omega⟩
        let output : Fin n := ⟨start+1,room⟩
        have out : InWindow start (slots bank (.app fn arg)) output := by
          change start ≤ start+1 ∧ start+1 < start+(2+slots bank fn+slots bank arg)
          omega
        cases head : emit env.locals bank n depth (start+2) fn with
        | none => simp [emit,skip,room,head] at found
        | some f =>
          have ff := (fi _ _ _ head).forest
          cases mode : localPath depth arg with
          | some i =>
            have same : call f input output [] [(i,FieldDemand.pull arg (.param input))] = packet := by
              simpa [emit,skip,room,head,mode,input,output] using found
            subst packet
            apply bind_call_at out
            simp [BoundEdges]
            exact widen ff (by omega) (by simp only [slots]; omega)
          | none =>
            cases tail : emit env.locals bank n depth (start+2+slots bank fn) arg with
            | none => simp [emit,skip,room,head,mode,tail] at found
            | some ar =>
              have same : call f input output (.accepts ar.body (.param input)::ar.bounds) ar.needs = packet := by
                simpa [emit,skip,room,head,mode,tail,input,output] using found
              subst packet
              apply bind_call_at out
              have total := append ff (ai _ _ _ tail).forest
              simp [BoundEdges] at total ⊢
              exact widen total (by omega) (by simp only [slots]; omega)
      · simp [emit,skip,room] at found
  case record =>
    intro fields ih depth start packet found
    cases rowBuilt : emitRow env.locals bank n depth start fields with
    | none => simp [emit,rowBuilt] at found
    | some row =>
      simp [emit,rowBuilt] at found
      subst packet
      exact ⟨by simp [RowPacket.asValue],ih _ _ _ rowBuilt⟩
  case nil =>
    intro depth start row found
    simp [emitRow] at found
    subst row
    exact empty _ _
  case cons =>
    intro field tail hi ti depth start row found
    rcases field with ⟨label,expr⟩
    cases head : emit env.locals bank n depth start expr with
    | none => simp [emitRow,head] at found
    | some prior =>
      cases rest : emitRow env.locals bank n depth (start+slots bank expr) tail with
      | none => simp [emitRow,head,rest] at found
      | some rs =>
        simp [emitRow,head,rest] at found
        subst row
        simpa [slotsRow,rowCons,BoundEdges,List.filterMap_append] using
          append (hi _ _ _ head).forest (ti _ _ _ rest)
  case mk => intro label e ih; exact ih
  all_goals intros; simp [emit] at *

theorem emit_forest (env : Env) (bank n : Nat)
    (enough : ∀ sig ∈ env.locals, sig.parameters ≤ bank)
    (expr : Expr) (depth start : Nat) (packet : Packet n)
    (built : emit env.locals bank n depth start expr = some packet) :
    ForestAt start (slots bank expr) (packet.bounds.filterMap ProjectionGraph.decode) :=
  (packet_at env bank n enough expr depth start packet built).forest

/-- The equation concerns the real emitted, closed source scheme.
No candidate, successful solver run, or well-typedness premise is used. -/
theorem generateCore_forest (env : Env) (expr : Expr) (s : Scheme)
    (built : generateCore env expr = some s) :
    ForestAt 0 s.parameters (s.bounds.filterMap ProjectionGraph.decode) := by
  let bank := Intro.signatureCapacity env.locals
  let n := slots bank expr
  cases got : emit env.locals bank n 0 0 expr with
  | none => simp [generateCore,bank,n,got] at built
  | some pack =>
    by_cases closed : pack.needs.isEmpty = true
    · simp [generateCore,bank,n,got,closed] at built
      subst s
      exact emit_forest env bank n Intro.le_signatureCapacity expr 0 0 pack got
    · simp [generateCore,bank,n,got,closed] at built


/-- Plain lexical source packets satisfy the structural premise upstream of
the size proof. A captured or relocated packet requires its own proof. -/
theorem generateCore_projection_words (env : Env) (expr : Expr) (s : Scheme)
    (built : generateCore env expr = some s) :
    ∃ words, RankedProjection.Written (s.bounds.filterMap ProjectionGraph.decode) words := by
  have graph := generateCore_forest env expr s built
  obtain ⟨r,ordered⟩ := graph.rank
  exact RankedProjection.words_of_single_parent _ graph.parent r ordered

end Yulang.Goal.LexicalAllocation


namespace Yulang.Goal.FiniteTree
open Yulang.Goal Yulang.Goal.Lexical
set_option maxHeartbeats 3000000
variable {n : Nat}

private theorem lexical (locals : List Signature) (bank n d i : Nat) (e : Expr) :
    ∀ p, Lexical.emit locals bank n d i e = some p → eligibleBounds p.bounds := by
  -- 呼び出しと射影が作る右辺を検査し、含まれる行は帰納法で引き継ぐ。
  induction d, i, e using Lexical.emit.induct locals bank n
    (motive_2 := fun d i xs => ∀ p, emitRow locals bank n d i xs = some p → eligibleBounds p.bounds)
  case case16 t _ _ _ _ _ _ _ _ => cases t <;> simp_all [Lexical.emit]
  all_goals
    first | rw [Lexical.emit] | (rename_i p got; revert p; rw [emitRow])
    simp_all [Option.map_eq_some_iff,eligibleBounds,call,projection,RowPacket.asValue,rowNil,rowCons,
      Yulang.Goal.FiniteTree.Lowering.simple,Yulang.Goal.FiniteTree.Lowering.simpleFields]
  all_goals grind

/-- 字句的な発行に成功したスキームは部分型行の右辺が単純である。 -/
theorem lexical_eligible {env : Env} {e : Expr} {s : Scheme}
    (h : Lexical.generate env e = some s) : eligible s = true := by
  unfold Lexical.generate generateCore at h
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  rename_i p got
  split at h <;> try contradiction
  cases h
  exact eligible_of_bounds (lexical _ _ _ _ _ _ p got)

#print axioms lexical_eligible
end Yulang.Goal.FiniteTree

namespace Yulang.Goal.LexicalWitness

/-- Actual lexical compilation only calls the exact checker, since the
generator is known to stay inside its language. -/
def runExact (env : Env) (source : Expr) : Option Scheme :=
  match Lexical.generate env source with
  | none => none
  | some p => if decideEmitted p then some p else none

@[csimp] theorem run_compile_exact : run = runExact := by
  funext env source
  cases h : Lexical.generate env source with
  | none => simp [run,runExact,h]
  | some s => simp [run,runExact,h,decide_emitted_eq_witness s (FiniteTree.lexical_eligible h)]

#print axioms runExact
#print axioms run_compile_exact

end Yulang.Goal.LexicalWitness
