import Yulang.I143MultiRigidTree679

/-! Exact factor pass preserving live disjunctions and checking the
origin of every capture. This pass supports any finite rigid telescope. -/
namespace Yulang.I143.C679.MultiRigidFactor

open Yulang.I143.C679.MultiRigidTree (View Agrees captured captured_agrees)

variable {n scopes : Nat} {α β : Type}

open CommonEffectFormula (Formula)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (TyTerm)

structure Test (n : Nat) (α : Type) where
  fromTree : MultiRigidTree.Tree n α
  upper : TyTerm α

def Test.Holds (t : Test n α) (env : α → Computation) (locals : Fin n → Common.Ty) : Prop :=
  Common.Subtype ((t.fromTree.interpret env).eval locals) (t.upper.eval Common.model env)

def Test.emit (t : Test n α) : Formula scopes α :=
  .core (.tyLe t.fromTree.maxSyntax t.upper)

theorem Test.emit_exact (t : Test n α) (env : α → Computation) :
    (t.emit (scopes := scopes)).Holds env ↔ ∀ a, t.Holds env a := by
  change Common.Subtype (t.fromTree.maxSyntax.eval Common.model env) (t.upper.eval Common.model env) ↔
    ∀ a, Common.Subtype ((t.fromTree.interpret env).eval a) (t.upper.eval Common.model env)
  rw [MultiRigidTree.Tree.max_exact]
  exact ((t.fromTree.interpret env).universal _).symm

def extract (v : View n β α) : Formula scopes β → Option (Test n α)
  | .core (.tyLe left upper) =>
    (MultiRigidTree.check v left).bind fun a =>
      (Yulang.I143.C678.MixedFactor.lowerTy (captured v) upper).map (fun b => ⟨a,b⟩)
  | _ => none

theorem extract_exact (v : View n β α) (actual : β → Computation)
    (e : α → Computation) (a : Fin n → Common.Ty) (agree : Agrees v actual e a)
    (f : Formula scopes β) (t : Test n α) (checked : extract v f = some t) :
    f.Holds actual ↔ t.Holds e a := by
  unfold extract at checked
  split at checked
  next first upper =>
    simp only [Option.bind_eq_some_iff,Option.map_eq_some_iff] at checked
    obtain ⟨shape,hs,bound,hb,rfl⟩ := checked
    change Common.Subtype (first.eval Common.model actual) (upper.eval Common.model actual) ↔
      Common.Subtype ((shape.interpret e).eval a) (bound.eval Common.model e)
    rw [MultiRigidTree.check_exact _ _ _ _ agree _ _ hs,
      Yulang.I143.C678.MixedFactor.lowerTy_exact _ _ _ _ (captured_agrees _ _ _ _ agree) _ _ hb]
  next => contradiction

open Yulang.I143.C678.MixedFactor (isBot isBot_false)
open Core.PresenceGeneration (extend)
open CommonEffectRequestGeneration (localEnv)
open CommonEffectPolarityElimination (eraseForall)

def slotView (v : View n β α) : View n (Option β) α
  | some x => v x
  | none => none

def localView (v : View n β α) : View n (β ⊕ Fin m) α
  | .inl x => v x
  | .inr _ => none

structure Parts (scopes n : Nat) (β α : Type) where
  tests : List (Test n α)
  rest : Formula scopes β

def factorLeaf (view : View n β α) (f : Formula scopes β) : Parts scopes n β α :=
  match extract view f with
  | some t => ⟨[t], .core .top⟩
  | none => ⟨[],f⟩

def factor : {β : Type} → View n β α → Formula scopes β → Parts scopes n β α
  | _, view, .and a b =>
    let l := factor view a
    let r := factor view b
    ⟨l.tests ++ r.tests,.and l.rest r.rest⟩
  | _, view, .or a b =>
    if isBot a then factor view b
    else if isBot b then factor view a
    else factorLeaf view (.or a b)
  | _, view, .existsSlot a =>
    let p := factor (slotView view) a
    ⟨p.tests, .existsSlot p.rest⟩
  | _, view, .existsTypes n a =>
    let p := factor (localView view) a
    ⟨p.tests, .existsTypes n p.rest⟩
  | _, view, f => factorLeaf view f

def All (ts : List (Test n α)) (e : α → Computation) (a : Fin n → Common.Ty) : Prop :=
  ∀ t ∈ ts, t.Holds e a

theorem factorLeaf_exact (view : View n β α) (actual : β → Computation) (e : α → Computation)
    (a : Fin n → Common.Ty) (h : Agrees view actual e a) (f : Formula scopes β) :
    f.Holds actual ↔ All (factorLeaf view f).tests e a ∧ (factorLeaf view f).rest.Holds actual := by
  unfold factorLeaf
  split
  next t found =>
    simpa [All,Formula.Holds,Core.PresenceGeneration.Formula.Holds] using
      extract_exact view actual e a h f t found
  next => simp [All]

theorem slot_agrees (view : View n β α) (actual : β → Computation) (e : α → Computation)
    (a : Fin n → Common.Ty) (h : Agrees view actual e a) (w : Computation) :
    Agrees (slotView view) (extend actual w) e a := by
  intro n mapped hv
  cases n with
  | none => cases hv
  | some x => exact h x mapped hv

theorem local_agrees (view : View n β α) (actual : β → Computation) (e : α → Computation)
    (a : Fin n → Common.Ty) (h : Agrees view actual e a) (locals : Fin m → Common.Ty) :
    Agrees (localView view) (localEnv actual locals) e a := by
  intro n mapped hv
  cases n with
  | inr _ => cases hv
  | inl x => exact h x mapped hv

theorem factor_exact (view : View n β α) (actual : β → Computation) (e : α → Computation)
    (a : Fin n → Common.Ty) (h : Agrees view actual e a) (f : Formula scopes β) :
    f.Holds actual ↔ All (factor view f).tests e a ∧ (factor view f).rest.Holds actual := by
  induction f with
  | and f g hf hg =>
    simp only [factor,Formula.Holds,All,List.mem_append,or_imp,forall_and]
    exact (and_congr (hf view actual h) (hg view actual h)).trans and_and_and_comm
  | or f g hf hg =>
    simp only [factor]
    split
    next guard =>
      exact ((or_iff_right (isBot_false f guard actual))).trans (hg view actual h)
    next _ =>
      split
      next guard =>
        exact ((or_iff_left (isBot_false g guard actual))).trans (hf view actual h)
      next _ => exact factorLeaf_exact view actual e a h _
  | existsSlot f hf =>
    simp only [factor,Formula.Holds]
    exact (exists_congr (fun w => hf (slotView view) (extend actual w) (slot_agrees _ _ _ _ h w))).trans
      ⟨fun ⟨w, t, rest⟩ => ⟨t,w,rest⟩,fun ⟨t,w,rest⟩ => ⟨w,t,rest⟩⟩
  | existsTypes n f hf =>
    simp only [factor,Formula.Holds]
    exact (exists_congr (fun w => hf (localView view) (localEnv actual w) (local_agrees _ _ _ _ h w))).trans
      ⟨fun ⟨w,t,rest⟩ => ⟨t,w,rest⟩,fun ⟨t,w,rest⟩ => ⟨w,t,rest⟩⟩
  | rowLe | core | forallTypes => exact factorLeaf_exact view actual e a h _

def compact (f : Formula scopes (α ⊕ Fin n)) : Formula scopes α :=
  let p := factor some f
  .and (Yulang.I143.C678.ScopedLower.conj (p.tests.map Test.emit)) (eraseForall p.rest)

theorem compact_exact (f : Formula scopes (α ⊕ Fin n)) (e : α → Computation) :
    (compact f).Holds e ↔ (Formula.forallTypes n f).Holds e := by
  let p := factor some f
  change (Yulang.I143.C678.ScopedLower.conj (p.tests.map Test.emit)).Holds e ∧
    (eraseForall p.rest).Holds e ↔ ∀ locals : Fin n → Common.Ty, f.Holds (localEnv e locals)
  rw [Yulang.I143.C678.ScopedLower.conj_exact,CommonEffectPolarityElimination.eraseForall_exact]
  have hf (locals : Fin n → Common.Ty) :
      f.Holds (localEnv e locals) ↔ All p.tests e locals ∧ p.rest.Holds (localEnv e locals) := by
    have h : Agrees some (localEnv e locals) e locals := by
      intro a b ab
      cases Option.some.inj ab
      rfl
    exact factor_exact _ _ _ _ h _
  constructor
  · rintro ⟨tests,rest⟩ locals
    refine (hf locals).mpr ⟨?_,rest locals⟩
    intro t member
    exact (Test.emit_exact t e).mp (tests t.emit (List.mem_map.mpr ⟨t,member,rfl⟩)) locals
  · intro full
    refine ⟨?_,fun locals => ((hf locals).mp (full locals)).2⟩
    intro formula member
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp member
    exact (Test.emit_exact t e).mpr (fun ls => ((hf ls).mp (full ls)).1 t ht)

def pass : {β : Type} → Formula scopes β → Formula scopes β
  | _, .core atom => .core atom
  | _, .rowLe a b => .rowLe a b
  | _, .and a b => .and (pass a) (pass b)
  | _, .or a b => .or (pass a) (pass b)
  | _, .existsSlot a => .existsSlot (pass a)
  | _, .existsTypes n a => .existsTypes n (pass a)
  | _, .forallTypes _ a => compact (pass a)

theorem pass_exact (f : Formula scopes β) (e : β → Computation) :
    (pass f).Holds e ↔ f.Holds e := by
  induction f with
  | core | rowLe => rfl
  | and a b ha hb => exact and_congr (ha e) (hb e)
  | or a b ha hb => exact or_congr (ha e) (hb e)
  | existsSlot a ha => exact exists_congr fun _ => ha _
  | existsTypes n a ha => exact exists_congr fun _ => ha _
  | forallTypes n a ha =>
    exact (compact_exact (pass a) e).trans (forall_congr' fun _ => ha _)

end Yulang.I143.C679.MultiRigidFactor
