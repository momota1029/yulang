import Yulang.I143PairVariance678
import Yulang.I143ScopedLower678
import Yulang.CommonEffectPolarityElimination

/-! Factoring a captured mixed-pair bound out of inner witnesses before
eliminating a one-local universal. No factoring through live disjunction
or nested universal. No inner witness is substituted into a captured test. -/
namespace Yulang.I143.C678.MixedFactor

open Core.PresenceGeneration (TyTerm RowTerm Comp extend)
open CommonEffectRequestGeneration (Computation localEnv)
open CommonEffectFormula (Formula)
open CommonEffectPolarityElimination (eraseForall)

variable {scopes : Nat} {α β : Type}

abbrev View (β α : Type) := β → Option (α ⊕ Fin 1)

def EnvAgrees (view : View β α) (actual : β → Computation)
    (captured : α → Computation) (rigid : Common.Ty) : Prop :=
  ∀ name scope, view name = some scope → actual name = localEnv captured (fun _ => rigid) scope

def capture (view : View β α) (n : β) : Option α :=
  match view n with
  | some (.inl a) => some a
  | _ => none

def isRigid (view : View β α) (n : β) : Bool :=
  match view n with
  | some (.inr _) => true
  | _ => false

theorem capture_exact (view : View β α) (actual : β → Computation)
    (captured : α → Computation) (rigid : Common.Ty)
    (agree : EnvAgrees view actual captured rigid) (n : β) (a : α)
    (h : capture view n = some a) : actual n = captured a := by
  unfold capture at h
  split at h
  next b found =>
    obtain rfl := Option.some.inj h
    exact agree _ _ found
  next => contradiction

theorem rigid_exact (view : View β α) (actual : β → Computation)
    (captured : α → Computation) (rigid : Common.Ty)
    (agree : EnvAgrees view actual captured rigid) (n : β)
    (h : isRigid view n = true) : (actual n).1 = rigid := by
  unfold isRigid at h
  split at h
  next j found => exact congrArg Prod.fst (agree _ _ found)
  next => contradiction

def lowerRow (view : View β α) : RowTerm β → Option (RowTerm α)
  | .var n => (capture view n).map RowTerm.var
  | .empty => some .empty
  | .join a b => (lowerRow view a).bind fun pa => (lowerRow view b).map (RowTerm.join pa)

theorem lowerRow_exact (view : View β α) (actual : β → Computation)
    (captured : α → Computation) (rigid : Common.Ty)
    (agree : EnvAgrees view actual captured rigid) (term : RowTerm β) (lowered : RowTerm α)
    (h : lowerRow view term = some lowered) :
    lowered.eval Common.model captured = term.eval Common.model actual := by
  induction term generalizing lowered with
  | var n =>
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
    exact (congrArg Prod.snd (capture_exact _ _ _ _ agree _ _ ha)).symm
  | empty =>
    obtain rfl := Option.some.inj h
    rfl
  | join a b ha hb =>
    simp only [lowerRow, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pa, hpa, pb,hpb,rfl⟩ := h
    simp only [RowTerm.eval,ha _ hpa,hb _ hpb]

/-- Deliberately modest endpoints: a literal or a name captured before the
rigid universal. Richer captured constructor expressions fail closed. -/
def lowerTy (view : View β α) : TyTerm β → Option (TyTerm α)
  | .var n => (capture view n).map TyTerm.var
  | .base b => some (.base b)
  | .bottom => some .bottom
  | .top => some .top
  | _ => none

theorem lowerTy_exact (view : View β α) (actual : β → Computation)
    (captured : α → Computation) (rigid : Common.Ty)
    (agree : EnvAgrees view actual captured rigid) (term : TyTerm β) (lowered : TyTerm α)
    (h : lowerTy view term = some lowered) :
    lowered.eval Common.model captured = term.eval Common.model actual := by
  cases term <;> simp only [lowerTy] at h
  case var n =>
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
    exact (congrArg Prod.fst (capture_exact _ _ _ _ agree _ _ ha)).symm
  all_goals cases h <;> rfl

structure Test (α : Type) where
  incoming : RowTerm α
  result : TyTerm α
  outgoing : RowTerm α
  bound : TyTerm α

def Test.Holds (t : Test α) (e : α → Computation) (a : Common.Ty) : Prop :=
  Common.Subtype (Common.pair a
    (Common.arrow a (t.incoming.eval Common.model e) (t.result.eval Common.model e)
      (t.outgoing.eval Common.model e))) (t.bound.eval Common.model e)

def Test.emit (t : Test α) : Formula scopes α :=
  .core (.tyLe (.pair .top (.arrow .bottom t.incoming t.result t.outgoing)) t.bound)

theorem Test.emit_exact (t : Test α) (e : α → Computation) :
    (t.emit (scopes := scopes)).Holds e ↔ ∀ a, t.Holds e a :=
  (PairVariance.payload_continuation_upper_iff _ _ _ _).symm

def extract (view : View β α) : Formula scopes β → Option (Test α)
  | .core (.tyLe (.pair (.var n) (.arrow (.var m) incoming result outgoing)) bound) =>
    if isRigid view n && isRigid view m then
      (lowerRow view incoming).bind fun ri =>
      (lowerTy view result).bind fun ty =>
      (lowerRow view outgoing).bind fun ro =>
      (lowerTy view bound).map fun bo => ⟨ri,ty,ro,bo⟩
    else none
  | _ => none

theorem extract_exact (view : View β α) (actual : β → Computation)
    (captured : α → Computation) (rigid : Common.Ty)
    (agree : EnvAgrees view actual captured rigid) (f : Formula scopes β) (t : Test α)
    (checked : extract view f = some t) : f.Holds actual ↔ t.Holds captured rigid := by
  unfold extract at checked
  split at checked
  next n m incoming result outgoing bound =>
    split at checked
    next guard =>
      obtain ⟨hn,hm⟩ := Bool.and_eq_true_iff.mp guard
      simp only [Option.bind_eq_some_iff,Option.map_eq_some_iff] at checked
      obtain ⟨ri,hri,ty,hty,ro,hro,bo,hbo,rfl⟩ := checked
      simp only [Formula.Holds,Core.PresenceGeneration.Formula.Holds,TyTerm.eval,Test.Holds,
        rigid_exact _ _ _ _ agree _ hn,rigid_exact _ _ _ _ agree _ hm,
        lowerRow_exact _ _ _ _ agree _ _ hri, lowerTy_exact _ _ _ _ agree _ _ hty,
        lowerRow_exact _ _ _ _ agree _ _ hro, lowerTy_exact _ _ _ _ agree _ _ hbo]
      rfl
    next => contradiction
  next => contradiction

def localView (view : View β α) : View (β ⊕ Fin n) α
  | .inl b => view b
  | .inr _ => none

def slotView (view : View β α) : View (Option β) α
  | some b => view b
  | none => none

structure Parts (scopes : Nat) (β α : Type) where
  tests : List (Test α)
  rest : Formula scopes β

def factorLeaf (view : View β α) (f : Formula scopes β) : Parts scopes β α :=
  match extract view f with
  | some t => ⟨[t], .core .top⟩
  | none => ⟨[],f⟩

def isBot : Formula scopes β → Bool
  | .core .bot => true
  | _ => false

theorem isBot_false (f : Formula scopes β) (h : isBot f = true) (env : β → Computation) :
    ¬ f.Holds env := by
  unfold isBot at h
  split at h
  next => exact id
  next => contradiction

def factor : {β : Type} → View β α → Formula scopes β → Parts scopes β α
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

def All (ts : List (Test α)) (e : α → Computation) (a : Common.Ty) : Prop :=
  ∀ t ∈ ts, t.Holds e a

theorem factorLeaf_exact (view : View β α) (actual : β → Computation) (e : α → Computation)
    (a : Common.Ty) (h : EnvAgrees view actual e a) (f : Formula scopes β) :
    f.Holds actual ↔ All (factorLeaf view f).tests e a ∧ (factorLeaf view f).rest.Holds actual := by
  unfold factorLeaf
  split
  next t found =>
    simpa [All,Formula.Holds,Core.PresenceGeneration.Formula.Holds] using
      extract_exact view actual e a h f t found
  next => simp [All]

theorem slot_agrees (view : View β α) (actual : β → Computation) (e : α → Computation)
    (a : Common.Ty) (h : EnvAgrees view actual e a) (w : Computation) :
    EnvAgrees (slotView view) (extend actual w) e a := by
  intro n mapped hv
  cases n with
  | none => cases hv
  | some x => exact h x mapped hv

theorem local_agrees (view : View β α) (actual : β → Computation) (e : α → Computation)
    (a : Common.Ty) (h : EnvAgrees view actual e a) (locals : Fin n → Common.Ty) :
    EnvAgrees (localView view) (localEnv actual locals) e a := by
  intro n mapped hv
  cases n with
  | inr _ => cases hv
  | inl x => exact h x mapped hv

theorem factor_exact (view : View β α) (actual : β → Computation) (e : α → Computation)
    (a : Common.Ty) (h : EnvAgrees view actual e a) (f : Formula scopes β) :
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

def compactOne (f : Formula scopes (α ⊕ Fin 1)) : Formula scopes α :=
  let p := factor some f
  .and (ScopedLower.conj (p.tests.map Test.emit)) (eraseForall p.rest)

theorem compactOne_exact (f : Formula scopes (α ⊕ Fin 1)) (e : α → Computation) :
    (compactOne f).Holds e ↔ (Formula.forallTypes 1 f).Holds e := by
  let p := factor some f
  change (ScopedLower.conj (p.tests.map Test.emit)).Holds e ∧ (eraseForall p.rest).Holds e ↔
    ∀ locals : Fin 1 → Common.Ty, f.Holds (localEnv e locals)
  rw [ScopedLower.conj_exact,CommonEffectPolarityElimination.eraseForall_exact]
  have hf (locals : Fin 1 → Common.Ty) :
      f.Holds (localEnv e locals) ↔ All p.tests e (locals 0) ∧ p.rest.Holds (localEnv e locals) := by
    have same : locals = fun _ => locals 0 := funext (fun i => congrArg locals (Subsingleton.elim i 0))
    have h : EnvAgrees some (localEnv e locals) e (locals 0) := by
      intro n m hm
      have q := Option.some.inj hm
      subst m
      exact congrArg (fun ls => localEnv e ls n) same
    exact factor_exact _ _ _ _ h _
  constructor
  · rintro ⟨tests,rest⟩ locals
    refine (hf locals).mpr ⟨?_,rest locals⟩
    intro t member
    exact (Test.emit_exact t e).mp (tests t.emit (List.mem_map.mpr ⟨t,member,rfl⟩)) (locals 0)
  · intro full
    refine ⟨?_,fun locals => ((hf locals).mp (full locals)).2⟩
    intro formula member
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp member
    apply (Test.emit_exact t e).mpr
    intro a
    exact ((hf (fun _ => a)).mp (full (fun _ => a))).1 t ht

def pass : {β : Type} → Formula scopes β → Formula scopes β
  | _, .core atom => .core atom
  | _, .rowLe a b => .rowLe a b
  | _, .and a b => .and (pass a) (pass b)
  | _, .or a b => .or (pass a) (pass b)
  | _, .existsSlot a => .existsSlot (pass a)
  | _, .existsTypes n a => .existsTypes n (pass a)
  | _, .forallTypes 1 a => compactOne (pass a)
  | _, .forallTypes n a => .forallTypes n (pass a)

theorem pass_exact (f : Formula scopes β) (e : β → Computation) :
    (pass f).Holds e ↔ f.Holds e := by
  induction f with
  | core | rowLe => rfl
  | and a b ha hb => exact and_congr (ha e) (hb e)
  | or a b ha hb => exact or_congr (ha e) (hb e)
  | existsSlot a ha => exact exists_congr fun _ => ha _
  | existsTypes n a ha => exact exists_congr fun _ => ha _
  | forallTypes n a ha =>
    cases n with
    | zero => exact forall_congr' fun _ => ha _
    | succ n =>
      cases n with
      | zero => exact (compactOne_exact (pass a) e).trans (forall_congr' fun _ => ha _)
      | succ n => exact forall_congr' fun _ => ha _

end Yulang.I143.C678.MixedFactor
