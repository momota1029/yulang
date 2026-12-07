import Yulang.I143UpperBridge679
import Yulang.I143CapturedBounds679
import Yulang.I143DeadChoices679
import Yulang.I143ComputationUpper679
import Yulang.CommonEffectPolarityElimination

/-! Move an *exact* structured-upper comparison out of inner existential
binders, so a literal annotated type can constrain a universal arm
without enumerating its local types. The rest stays in its original
scope; a live disjunction is a barrier. -/
namespace Yulang.I143.C680.CapturedUpper

open Yulang.I143.C679
open StructuredUpper (Capture)
open CommonEffectFormula (Formula)
open Core.PresenceGeneration (TyTerm extend)
open CommonEffectRequestGeneration (Computation localEnv)
open Yulang.I143.C678.ScopedLower (conj conj_exact)
open CommonEffectPolarityElimination (eraseForall eraseForall_exact)

variable {scopes : Nat} {α β : Type}

abbrev View (β α : Type) := CapturedBounds.View β (α ⊕ Fin 1)

def Test (c : Capture α) (e : α → Computation) (ls : Fin 1 → Common.Ty) : Prop :=
  Common.Subtype (c.sides.1.eval Common.model (localEnv e ls))
    (c.sides.2.eval Common.model (localEnv e ls))

theorem lower_exact (c : Capture α) (e : α → Computation) :
    (c.lower (scopes := scopes)).Holds e ↔ ∀ ls, Test c e ls :=
  c.lower_exact e

def extract [DecidableEq α] (v : View β α) : Formula scopes β → Option (Capture α)
  | .core (.tyLe l r) =>
    (CapturedBounds.lower v l).bind fun l' =>
      (CapturedBounds.lower v r).bind fun r' => UpperBridge.extract l' r'
  | _ => none

theorem extract_exact [DecidableEq α] (v : View β α) (f : Formula scopes β) (c : Capture α)
    (checked : extract v f = some c) (e : α → Computation) (ls : Fin 1 → Common.Ty)
    (actual : β → Computation) (agrees : CapturedBounds.Agrees v actual (localEnv e ls)) :
    f.Holds actual ↔ Test c e ls := by
  unfold extract at checked
  split at checked
  next l r =>
    simp only [Option.bind_eq_some_iff] at checked
    obtain ⟨l',hl,r',hr,done⟩ := checked
    have rebuilt := UpperBridge.extract_exact _ _ _ done
    have el := congrArg Prod.fst rebuilt
    have er := congrArg Prod.snd rebuilt
    change l' = c.sides.1 at el
    change r' = c.sides.2 at er
    subst l'
    subst r'
    change Common.Subtype (l.eval Common.model actual) (r.eval Common.model actual) ↔ _
    rw [← CapturedBounds.lower_exact _ _ _ agrees _ _ hl,
      ← CapturedBounds.lower_exact _ _ _ agrees _ _ hr]
    rfl
  next => contradiction

structure Parts (scopes : Nat) (β α : Type) where
  tests : List (Capture α)
  residual : Formula scopes β

def leaf [DecidableEq α] (v : View β α) (f : Formula scopes β) : Parts scopes β α :=
  match extract v f with
  | some test => ⟨[test],.core .top⟩
  | none => ⟨[],f⟩

def factor [DecidableEq α] : {β : Type} → View β α → Formula scopes β → Parts scopes β α
  | _, v, .and a b =>
    let p := factor v a
    let q := factor v b
    ⟨p.tests ++ q.tests,.and p.residual q.residual⟩
  | _, v, .existsSlot a =>
    let p := factor (CapturedBounds.slot v) a
    ⟨p.tests,.existsSlot p.residual⟩
  | _, v, .existsTypes n a =>
    let p := factor (CapturedBounds.tel v) a
    ⟨p.tests,.existsTypes n p.residual⟩
  | _, v, f => leaf v f

def All (tests : List (Capture α)) (e : α → Computation) (ls : Fin 1 → Common.Ty) : Prop :=
  ∀ t ∈ tests, Test t e ls

theorem leaf_exact [DecidableEq α] (v : View β α) (f : Formula scopes β)
    (e : α → Computation) (ls : Fin 1 → Common.Ty) (actual : β → Computation)
    (agrees : CapturedBounds.Agrees v actual (localEnv e ls)) :
    f.Holds actual ↔ All (leaf v f).tests e ls ∧ (leaf v f).residual.Holds actual := by
  unfold leaf
  split
  next c h =>
    simpa [All,Formula.Holds,Core.PresenceGeneration.Formula.Holds] using
      extract_exact _ _ _ h _ _ _ agrees
  next => simp [All]

theorem factor_exact [DecidableEq α] (f : Formula scopes β) (v : View β α)
    (e : α → Computation) (ls : Fin 1 → Common.Ty) (actual : β → Computation)
    (agrees : CapturedBounds.Agrees v actual (localEnv e ls)) :
    f.Holds actual ↔ All (factor v f).tests e ls ∧ (factor v f).residual.Holds actual := by
  induction f with
  | and a b ha hb =>
    simp only [factor,Formula.Holds,All,List.mem_append,or_imp,forall_and]
    exact (and_congr (ha v actual agrees) (hb v actual agrees)).trans and_and_and_comm
  | existsSlot a ha =>
    simp only [factor,Formula.Holds]
    exact (exists_congr (fun w => ha _ _ (CapturedBounds.slot_agrees _ _ _ agrees w))).trans
      ⟨fun ⟨w,v,r⟩ => ⟨v,w,r⟩,fun ⟨v,w,r⟩ => ⟨w,v,r⟩⟩
  | existsTypes n a ha =>
    simp only [factor,Formula.Holds]
    exact (exists_congr (fun w => ha _ _ (CapturedBounds.tel_agrees _ _ _ agrees w))).trans
      ⟨fun ⟨w,v,r⟩ => ⟨v,w,r⟩,fun ⟨v,w,r⟩ => ⟨w,v,r⟩⟩
  | core | rowLe | or | forallTypes => exact leaf_exact _ _ _ _ _ agrees

def compact [DecidableEq α] (f : Formula scopes (α ⊕ Fin 1)) : Formula scopes α :=
  let p := factor some f
  .and (conj (p.tests.map Capture.lower)) (eraseForall p.residual)

theorem compact_exact [DecidableEq α] (f : Formula scopes (α ⊕ Fin 1)) (e : α → Computation) :
    (compact f).Holds e ↔ (Formula.forallTypes 1 f).Holds e := by
  let p := factor some f
  change (conj (p.tests.map Capture.lower)).Holds e ∧
    (eraseForall p.residual).Holds e ↔ ∀ ls : Fin 1 → Common.Ty, f.Holds (localEnv e ls)
  rw [conj_exact,eraseForall_exact]
  have hf (ls : Fin 1 → Common.Ty) :
      f.Holds (localEnv e ls) ↔ All p.tests e ls ∧ p.residual.Holds (localEnv e ls) := by
    exact factor_exact _ _ _ _ _ (fun x y eq => congrArg (localEnv e ls) (Option.some.inj eq))
  constructor
  · rintro ⟨tests,rem⟩ ls
    refine (hf ls).mpr ⟨?_,rem ls⟩
    intro t h
    exact (lower_exact t e).mp
      (tests t.lower (List.mem_map.mpr ⟨t,h,rfl⟩)) ls
  · intro all
    refine ⟨?_,fun ls => ((hf ls).mp (all ls)).2⟩
    intro g found
    obtain ⟨t,h,rfl⟩ := List.mem_map.mp found
    exact (lower_exact t e).mpr (fun ls => ((hf ls).mp (all ls)).1 t h)

def rebuild [DecidableEq α] : (n : Nat) → Formula scopes (α ⊕ Fin n) → Formula scopes α
  | 1, a => compact a
  | n, a => .forallTypes n a

theorem rebuild_exact [DecidableEq α] (n : Nat) (a : Formula scopes (α ⊕ Fin n))
    (e : α → Computation) : (rebuild n a).Holds e ↔ (Formula.forallTypes n a).Holds e := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => exact compact_exact a e
    | succ n => rfl

def pass : {β : Type} → [DecidableEq β] → Formula scopes β → Formula scopes β
  | _, _, .core a => .core a
  | _, _, .rowLe a b => .rowLe a b
  | _, _, .and a b => .and (pass a) (pass b)
  | _, _, .or a b => .or (pass a) (pass b)
  | _, _, .existsSlot a => .existsSlot (pass a)
  | _, _, .existsTypes n a => .existsTypes n (pass a)
  | _, _, .forallTypes n a => rebuild n (pass a)

theorem pass_exact : {β : Type} → (d : DecidableEq β) → (f : Formula scopes β) →
    (e : β → Computation) → (@pass scopes β d f).Holds e ↔ f.Holds e
  | _, _, .core _, _ | _, _, .rowLe .., _ => Iff.rfl
  | _, d, .and a b, e => and_congr (pass_exact d a e) (pass_exact d b e)
  | _, d, .or a b, e => or_congr (pass_exact d a e) (pass_exact d b e)
  | _, d, .existsSlot a, e => by
    letI := d
    exact exists_congr (fun _ => pass_exact inferInstance a _)
  | _, d, .existsTypes _ a, e => by
    letI := d
    exact exists_congr (fun _ => pass_exact inferInstance a _)
  | _, d, .forallTypes n a, e => by
    letI := d
    exact (rebuild_exact n (pass a) e).trans (forall_congr' fun _ => pass_exact inferInstance a _)

def linked [DecidableEq α] (r : Formula scopes α) : Formula scopes α :=
  pass (ComputationUpper.pass (CapturedBounds.pass (DeadChoices.pass r)))

theorem linked_exact [DecidableEq α] (r : Formula scopes α) (e : α → Computation) :
    (linked r).Holds e ↔ r.Holds e :=
  (pass_exact inferInstance _ e).trans ((ComputationUpper.pass_exact _ e).trans
    ((CapturedBounds.pass_exact _ e).trans (DeadChoices.pass_exact _ e)))

end Yulang.I143.C680.CapturedUpper
