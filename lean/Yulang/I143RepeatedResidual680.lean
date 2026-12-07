import Yulang.I143RepeatedPartial680
import Yulang.I143CheckedContradiction680
import Yulang.I143LatticeExpose680

/-! Preserve exact model sets while reducing an actual repeated-axis
residual's telescope. Only captured atom endpoints move through a
conjunction or a witness. A live disjunction stays within its binder. -/
namespace Yulang.I143.C680.RepeatedResidual

open Yulang.I143.C679
open Yulang.I143.C680.RepeatedPartial (Atom recognise recognise_exact)
open Yulang.I143.C678.ScopedLower (conj conj_exact)
open AxesUpper (View erasePreferred erasePreferred_exact)
open Common (Ty Subtype)
open CommonEffectFormula (Formula)
open CommonEffectRequestGeneration (Computation localEnv)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I141.C675 (Outcome Alternative)
open Core.PresenceGeneration (TyTerm extend)

variable {scopes n : Nat} {α β : Type}

def holds (c : Atom n α) (e : α → Computation) (ls : Fin n → Common.Ty) : Prop :=
  Common.Subtype (c.sides.1.eval Common.model (localEnv e ls))
    (c.sides.2.eval Common.model (localEnv e ls))

theorem atom_bridge (c : Atom n α) (e : α → Computation) :
    (c.compact (s := scopes)).Holds e ↔ ∀ ls, holds c e ls :=
  c.exact e

def extract [DecidableEq α] (v : View n β α) : Formula scopes β → Option (Atom n α)
  | .core (.tyLe l r) =>
    (CapturedBounds.lower v l).bind fun l' =>
      (CapturedBounds.lower v r).bind fun r' => recognise l' r'
  | _ => none

theorem extract_exact [DecidableEq α] (v : View n β α) (f : Formula scopes β) (c : Atom n α)
    (checked : extract v f = some c) (e : α → Computation) (ls : Fin n → Ty)
    (actual : β → Computation) (agrees : CapturedBounds.Agrees v actual (localEnv e ls)) :
    f.Holds actual ↔ holds c e ls := by
  unfold extract at checked
  split at checked
  next l r =>
    simp only [Option.bind_eq_some_iff] at checked
    obtain ⟨l',hl,r',hr,done⟩ := checked
    have rebuilt := recognise_exact _ _ _ done
    have el := congrArg Prod.fst rebuilt
    have er := congrArg Prod.snd rebuilt
    change l' = c.sides.1 at el
    change r' = c.sides.2 at er
    subst l'
    subst r'
    change Subtype (l.eval Common.model actual) (r.eval Common.model actual) ↔ _
    rw [← CapturedBounds.lower_exact _ _ _ agrees _ _ hl,
      ← CapturedBounds.lower_exact _ _ _ agrees _ _ hr]
    rfl
  next => contradiction

structure Parts (scopes n : Nat) (β α : Type) where
  tests : List (Atom n α)
  residual : Formula scopes β

def leaf [DecidableEq α] (v : View n β α) (f : Formula scopes β) : Parts scopes n β α :=
  match extract v f with
  | some test => ⟨[test],.core .top⟩
  | none => ⟨[],f⟩

def factor [DecidableEq α] : {β : Type} → View n β α → Formula scopes β → Parts scopes n β α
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

def All (tests : List (Atom n α)) (e : α → Computation) (ls : Fin n → Common.Ty) : Prop :=
  ∀ t ∈ tests, holds t e ls

theorem leaf_exact [DecidableEq α] (v : View n β α) (f : Formula scopes β)
    (e : α → Computation) (ls : Fin n → Common.Ty) (actual : β → Computation)
    (agrees : CapturedBounds.Agrees v actual (localEnv e ls)) :
    f.Holds actual ↔ All (leaf v f).tests e ls ∧ (leaf v f).residual.Holds actual := by
  unfold leaf
  split
  next c h =>
    simpa [All,Formula.Holds,Core.PresenceGeneration.Formula.Holds] using
      extract_exact _ _ _ h _ _ _ agrees
  next => simp [All]

theorem factor_exact [DecidableEq α] (f : Formula scopes β) (v : View n β α)
    (e : α → Computation) (ls : Fin n → Common.Ty) (actual : β → Computation)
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

def compact [DecidableEq α] (f : Formula scopes (α ⊕ Fin n)) : Formula scopes α :=
  let p := factor some f
  .and (conj (p.tests.map Atom.compact)) (erasePreferred p.residual)

theorem compact_exact [DecidableEq α] (f : Formula scopes (α ⊕ Fin n)) (e : α → Computation) :
    (compact f).Holds e ↔ (Formula.forallTypes n f).Holds e := by
  let p := factor some f
  change (conj (p.tests.map Atom.compact)).Holds e ∧
    (erasePreferred p.residual).Holds e ↔ ∀ ls : Fin n → Common.Ty, f.Holds (localEnv e ls)
  rw [conj_exact,erasePreferred_exact]
  have hf (ls : Fin n → Common.Ty) :
      f.Holds (localEnv e ls) ↔ All p.tests e ls ∧ p.residual.Holds (localEnv e ls) := by
    exact factor_exact _ _ _ _ _ (fun x y eq => congrArg (localEnv e ls) (Option.some.inj eq))
  constructor
  · rintro ⟨tests,rem⟩ ls
    refine (hf ls).mpr ⟨?_,rem ls⟩
    intro t h
    exact (atom_bridge t e).mp (tests t.compact (List.mem_map.mpr ⟨t,h,rfl⟩)) ls
  · intro all
    refine ⟨?_,fun ls => ((hf ls).mp (all ls)).2⟩
    intro g found
    obtain ⟨t,h,rfl⟩ := List.mem_map.mp found
    exact (atom_bridge t e).mpr (fun ls => ((hf ls).mp (all ls)).1 t h)

def pass : {β : Type} → [DecidableEq β] → Formula scopes β → Formula scopes β
  | _, _, .core a => .core a
  | _, _, .rowLe a b => .rowLe a b
  | _, _, .and a b => .and (pass a) (pass b)
  | _, _, .or a b => .or (pass a) (pass b)
  | _, _, .existsSlot a => .existsSlot (pass a)
  | _, _, .existsTypes n a => .existsTypes n (pass a)
  | _, _, .forallTypes _ a => compact (pass a)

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
    exact (compact_exact (pass a) e).trans (forall_congr' fun _ => pass_exact inferInstance a _)


def pending (f : Formula scopes (Option Empty)) : Formula scopes (Option Empty) :=
  pass (LatticeExpose.pass f)

theorem pending_models (f : Formula scopes (Option Empty)) (e : Option Empty → Computation) :
    (pending f).Holds e ↔ f.Holds e :=
  (pass_exact inferInstance _ e).trans (LatticeExpose.pass_exact _ e)

def finish (o : Outcome scopes) : Outcome scopes :=
  match o with
  | .deferred f => .deferred (pending f)
  | actual => actual

theorem finish_alternatives (o : Outcome scopes) : (finish o).alternatives = o.alternatives := by
  cases o <;> rfl

def resume (i : Input scopes) : Outcome scopes := finish (CheckedContradiction.resume i)

theorem resume_sound (i : Input scopes) (ok : i.Admissible) (a : Alternative scopes)
    (member : a ∈ (resume i).alternatives) (rows : a.RParameters) (values : a.VParameters) :
    Declarative i (a.instantiate rows values) := by
  unfold resume at member
  rw [finish_alternatives] at member
  exact CheckedContradiction.resume_sound i ok a member rows values

theorem resume_pending (i : Input scopes) (f : Formula scopes (Option Empty))
    (h : resume i = .deferred f) (out : Computation) :
    f.Holds (extend Empty.elim out) ↔ Declarative i out := by
  unfold resume at h
  cases eq : CheckedContradiction.resume i with
  | malformedDeclarations | inferred _ | rejected => simp [eq,finish] at h
  | deferred g =>
    simp only [eq,finish,Outcome.deferred.injEq] at h
    rw [← h]
    exact (pending_models g _).trans (CheckedContradiction.pending_exact i g eq out)

theorem rejected_sound (i : Input scopes) (h : resume i = .rejected) :
    ¬ ∃ out, Declarative i out := by
  unfold resume at h
  cases eq : CheckedContradiction.resume i with
  | malformedDeclarations | inferred _ | deferred _ => simp [eq,finish] at h
  | rejected => exact CheckedContradiction.rejected_sound i eq

end Yulang.I143.C680.RepeatedResidual
