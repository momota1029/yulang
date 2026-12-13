import Fresh.UnionProgramSource

/-! A declarative typing judgment over the original declarations. Every
    member of a component uses one assignment. The rules do not run
    selection, insert handlers, request a schedule or emit an image. -/
namespace Fresh.Interval.UnionFlow.Returns
open Tail (Choices)
variable {n : Nat}

namespace Heads
/-- A branch without a head can supply a tagged result only through
    bottom. The coerced branch introduces no new payload constraints. -/
def CanAdapt (h : Env) (s : UnionFlow.Env Base) (x : Nat) (to : Place) :=
  if (h x).isNone && to.kind != .scalar then s x = never else True

def asPlace (h : Env) (x : Nat) (to : Place) :=
  if (h x).isNone && to.kind != .scalar then to else place h x

def Raw.Check (ds : Catalog) (result : Nat → Nat) (h : Env) (use : Rel)
    (s : UnionFlow.Env Base) : List Place → Raw → Prop
  | ns,.scalar e => Typed (scalars use) s (names ns) e
  | ns,.read x => place h x ∈ ns
  | ns,.bind a b => a.Check ds result h use s ns ∧
      b.Check ds result h use s (place h a.slot :: ns)
  | _,.make x o k none => (ds o).field k = some 0 ∧ s x .bool
  | ns,.make x o k (some e) => Typed (scalars use) s (names ns) e ∧
      ∃ j, (ds o).field k = some j ∧ j ≠ 0 ∧ Sub (s e.slot) (s (x+j))
  | ns,.branch x test a b =>
    let out := place h x
    Typed (scalars use) s (names ns) test ∧ Sub (s test.slot) (atom .bool) ∧
    (a.Check ds result h use s ns ∧ CanAdapt h s a.slot out) ∧
    (b.Check ds result h use s ns ∧ CanAdapt h s b.slot out) ∧
    Fits ds s (asPlace h a.slot out) out ∧ Fits ds s (asPlace h b.slot out) out
  | ns,.jump x i e => Typed (scalars use) s (names ns) e ∧
      use i (place h x).kind (s e.slot) ((place h x).row s)
  | ns,.cases x o fs a =>
    let out := place h x
    let scratch : Place := ⟨.named o,x + (ports ds out.kind).length⟩
    (a.Check ds result h use s ns ∧ CanAdapt h s a.slot scratch) ∧
      (Site.mk out o fs (asPlace h a.slot scratch)
        (fs.map fun i => (h (result i)).isNone)).Check ds use s
  | ns,.abort _ e => Typed (scalars use) s (names ns) e ∧ Sub (s e.slot) (atom .str)

private theorem adapt_place {h x a} (eq : Term.place a = place h x) (out) :
    (adapt h x out a).place = asPlace h x out := by
  unfold adapt asPlace
  split <;> simp only [Term.place,eq]

private theorem adapt_iff {h x a} (eq : Term.place a = place h x) (out ds use s ns) :
    (adapt h x out a).Check ds use s ns ↔ a.Check ds use s ns ∧ CanAdapt h s x out := by
  unfold adapt CanAdapt
  split
  next y =>
    have v := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp y).1
    simp only [Term.Check,eq,place,v,Option.getD_none,true_and]
  simp only [and_true]

theorem Raw.check_iff {m h a} (ok : Rule m h a) (r s ns) :
    (a.lower m h).Check m.catalog r s ns ↔ a.Check m.catalog m.result h r s ns := by
  induction a generalizing ns with
  | make _ _ _ arg => cases arg <;> rfl
  | bind a b ia ib =>
    simp only [lower,Term.Check,Check,placed ok.1,ia ok.1,ib ok.2]
  | branch x c a b ia ib =>
    simp only [lower,Term.Check,Check,adapt_place (placed ok.1),adapt_place (placed ok.2.1),
      adapt_iff (placed ok.1),adapt_iff (placed ok.2.1),ia ok.1,ib ok.2.1]
  | cases x o fs a ih =>
    simp only [lower,Term.Check,Check,adapt_place (placed ok.1),adapt_iff (placed ok.1),ih ok.1]
  | _ => rfl

end Heads

def Body.slot : Body n → Nat
  | .value x => x.slot
  | .tail t => t.slot

def Body.targets : Body n → List Nat
  | .value x => x.targets
  | .tail t => t.targets

def Body.Rule (result : Nat → Nat) (h : Heads.Env) : Body n → Prop
  | .value x => x.Requires result h
  | .tail t => h t.slot = some .scalar

def Body.Check (ds : Catalog) (result : Nat → Nat) (h : Heads.Env) (c : Choices n)
    (fs : Tail.Frames n) (use : Rel) (s : Env Base) (x : Nat) : Body n → Prop
  | .value a => a.Check ds result h use s [.scalar x]
  | .tail t => t.Check c fs (scalars use) s [x]

namespace Program
variable (p : Program n)

def result (i : Nat) := (p.decl i).body.slot

def Rules (h : Heads.Env) := ∀ i ∈ p.names, h (p.decl i).param = some .scalar ∧
  (p.decl i).body.Rule p.result h

def deps : Scc.Program where
  names := p.names
  calls := p.names.flatMap fun i =>
    (p.decl i).body.targets.map fun j => ⟨i,j,.any,.any⟩
  variance := fun _ => .invariant
  captured := []
  arg := fun _ => .any
  bounds := fun _ => []

def Closed := ∀ i ∈ p.names, ∀ j ∈ (p.decl i).body.targets, j ∈ p.names

def InstanceAt (h : Heads.Env) (s : Env Base) : Rel := fun i k a r =>
  let out := Heads.place h (p.result i)
  out.kind = k ∧ Sub a (s (p.decl i).param) ∧ ∀ j ∈ ports p.catalog k, Sub (out.row s j) (r j)

def Group (c : Choices n) (h : Heads.Env) (ids : List Nat) (prev : Rel) (s : Env Base) :=
  let use : Rel := fun i => if i ∈ ids then p.InstanceAt h s i else prev i
  (∀ i ∈ ids, (p.decl i).body.Check p.catalog p.result h c p.frames use s (p.decl i).param) ∧
    p.demands.Holds ids s

def Solution (c : Choices n) (h : Heads.Env) (r : Rel) := ∀ i ∈ p.names,
  let ids := p.deps.members i
  (∃ s, p.Group c h ids r s) ∧
    ∀ k a b, r i k a b ↔ ∃ s, p.Group c h ids r s ∧ p.InstanceAt h s i k a b

def Offered (c : Choices n) (h : Heads.Env) (i k a r) :=
  p.Closed ∧ i ∈ p.names ∧ ∃ rel, p.Solution c h rel ∧ rel i k (atom a) r

def Valid := ∃ c, p.Selected c ∧ ∃ h, Heads.Least p.Rules h ∧ p.Closed ∧ ∃ r, p.Solution c h r

def Supports (i k a r) := ∃ c, p.Selected c ∧ ∃ h, Heads.Least p.Rules h ∧ p.Offered c h i k a r

theorem result_eq (c) : (p.lower c).result = p.result := by
  funext i
  simp only [Heads.Source.result,result,lower]
  cases (p.decl i).body <;> simp only [Body.lower,Body.slot,Heads.Raw.slot,Tail.Part.slot_eq]

theorem rules_eq (c) : (p.lower c).Rules = p.Rules := by
  funext h
  apply propext
  refine forall_congr' fun i => forall_congr' fun _ => and_congr_right' ?_
  rw [Heads.Raw.Rule,p.result_eq]
  simp only [lower]
  cases (p.decl i).body <;> simp only [Body.lower,Body.Rule,Heads.Raw.Requires,Tail.Part.slot_eq]

theorem targets_eq (c h i) :
    (((p.lower c).lower h).defs i).body.targets = (p.decl i).body.targets := by
  simp only [Heads.Source.lower,Heads.Raw.targets_eq,lower]
  cases (p.decl i).body <;> simp only [Body.lower,Body.targets,Heads.Raw.targets,Tail.Part.targets_eq]

theorem deps_eq (c h) : ((p.lower c).lower h).deps = p.deps := by
  simp only [Module.deps,deps,p.targets_eq]
  rfl

theorem closed_iff (c h) : ((p.lower c).lower h).Closed ↔ p.Closed := by
  simp only [Module.Closed,Closed,p.targets_eq]
  rfl

theorem matches_iff (c) {h} (ok : p.Rules h) {i} (mem : i ∈ p.names) (s k a r) :
    matchesAt p.catalog (((p.lower c).lower h).defs i) s k a r ↔ p.InstanceAt h s i k a r := by
  rw [← p.rules_eq c] at ok
  simp only [matchesAt,Heads.Source.lower,Heads.Raw.placed (ok _ mem).2,InstanceAt]
  rw [← p.result_eq c]
  rfl

theorem body_iff (c) {h} (ok : p.Rules h) {i} (mem : i ∈ p.names) (u s) :
    (((p.lower c).lower h).defs i).body.Check p.catalog u s [.scalar (p.decl i).param] ↔
      (p.decl i).body.Check p.catalog p.result h c p.frames u s (p.decl i).param := by
  have rule := (ok _ mem).2
  simp only [Heads.Source.lower,lower]
  cases eq : (p.decl i).body with
  | tail t =>
    simp only [Body.lower,Heads.Raw.lower,Term.Check,Body.Check,Tail.Part.check_iff]
    rfl
  | value x =>
    rw [eq,Body.Rule] at rule
    have req : x.Rule (p.lower c) h := by rw [Heads.Raw.Rule,p.result_eq]; exact rule
    change (x.lower (p.lower c) h).Check (p.lower c).catalog u s _ ↔ _
    rw [Heads.Raw.check_iff req,p.result_eq]
    rfl

theorem group_iff (c) {h} (ok : p.Rules h) (i prev s) :
    GroupTyped p.catalog ((p.lower c).lower h).defs (p.deps.members i) prev s ↔
      p.Group c h (p.deps.members i) prev s := by
  have mem {j} (m : j ∈ p.deps.members i) : j ∈ p.names :=
    ((p.deps.members_exact i j).mp m).1
  have same : localUse p.catalog ((p.lower c).lower h).defs (p.deps.members i) prev s =
      fun j => if j ∈ p.deps.members i then p.InstanceAt h s j else prev j := by
    funext j k a b
    by_cases m : j ∈ p.deps.members i
    · simp only [localUse,m,↓reduceIte,p.matches_iff c ok (mem m)]
    simp only [localUse,m,↓reduceIte]
  rw [GroupTyped,same]
  apply and_congr_left'
  exact forall_congr' fun j => forall_congr' fun m => p.body_iff c ok (mem m) _ _

theorem solution_iff (c) {h} (ok : p.Rules h) (r) :
    ((p.lower c).lower h).Solution r ↔ p.Solution c h r := by
  refine forall_congr' fun i => forall_congr' fun m => ?_
  rw [Module.Law,p.deps_eq,show ((p.lower c).lower h).catalog = p.catalog from rfl]
  simp only [p.group_iff c ok,p.matches_iff c ok m]

theorem offered_iff (c) {h} (ok : p.Rules h) (i k a r) :
    ((p.lower c).lower h).Supports i k a r ↔ p.Offered c h i k a r := by
  simp only [Module.Supports,Offered,p.closed_iff,p.solution_iff c ok]
  rfl

theorem valid_iff : p.Valid ↔ ∃ c, p.Selected c ∧ (p.lower c).Valid := by
  simp only [Valid,Heads.Source.Valid,Module.Valid,p.rules_eq,p.closed_iff]
  exact exists_congr fun c => and_congr_right' (exists_congr fun _ => and_congr_right fun h =>
    and_congr_right' (exists_congr fun _ => (p.solution_iff c h.1 _).symm))

theorem supports_iff (i k a r) :
    p.Supports i k a r ↔ ∃ c, p.Selected c ∧ (p.lower c).Supports i k a r := by
  simp only [Supports,Heads.Source.Supports,p.rules_eq]
  exact exists_congr fun c => and_congr_right' (exists_congr fun _ => and_congr_right fun h =>
    (p.offered_iff c h.1 ..).symm)

end Program

end Fresh.Interval.UnionFlow.Returns
