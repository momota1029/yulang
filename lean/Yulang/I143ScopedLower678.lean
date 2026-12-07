import Yulang.CommonEffectBoundExtraction
import Yulang.CommonEffectPolarity

/-! One exact, individually checked least-value substitution under an
arbitrary pure type telescope. This proof does not move an existential
outside a universal and does not replace any computation row. -/
namespace Yulang.I143.C678.ScopedLower

open CommonEffectFormula (Formula)
open CommonEffectRequestGeneration (Computation localEnv)
open Core.PresenceGeneration (TyTerm CompTerm)
open CommonEffectPolarity (goodFormula formula_ordered Ordered Directed)

variable {scopes count : Nat} {α : Type}

/-- Rows have no dependency on the value of a slot. A row use of the
selected slot is allowed and must be retained separately. -/
def valueFree (i : Fin count) : TyTerm (α ⊕ Fin count) → Bool
  | .var (.inr j) => j != i
  | .var (.inl _) | .base _ | .bottom | .top | .emptyRecord | .exactEmpty => true
  | .union a b | .inter a b | .pair a b | .record _ a b | .recordDefault _ a b
  | .arrow a _ b _ => valueFree i a && valueFree i b
  | .variant _ a | .required _ a => valueFree i a

def replace (i : Fin count) (b : Common.Ty) (ts : Fin count → Common.Ty) :
    Fin count → Common.Ty :=
  fun j => if j = i then b else ts j

@[simp] theorem replace_same (i : Fin count) (b : Common.Ty) (ts : Fin count → Common.Ty) :
    replace i b ts i = b := by simp [replace]

theorem valueFree_replace (i : Fin count) (term : TyTerm (α ⊕ Fin count))
    (free : valueFree i term = true) (env : α → Computation) (ts : Fin count → Common.Ty)
    (b : Common.Ty) :
    term.eval Common.model (localEnv env (replace i b ts)) =
      term.eval Common.model (localEnv env ts) := by
  induction term with
  | var name =>
    cases name with
    | inl a => rfl
    | inr j =>
      have ne : j ≠ i := by simpa [valueFree] using free
      change replace i b ts j = ts j
      simp [replace,ne]
  | arrow a ea c ec iha ihc =>
    have both := Bool.and_eq_true_iff.mp free
    have row (e : Core.PresenceGeneration.RowTerm (α ⊕ Fin count)) :
        e.eval Common.model (localEnv env (replace i b ts)) =
          e.eval Common.model (localEnv env ts) :=
      CommonEffectRowQuantifiers.rowTerm_congr _ _ _ (fun n => by cases n <;> rfl)
    simp only [TyTerm.eval,iha both.1,ihc both.2,row]
  | _ => simp_all only [valueFree, TyTerm.eval, Bool.and_eq_true]

/-- The substituted computation retains the literal row component of the
original name. No other parts of the assignment are changed. -/
def plug (i : Fin count) (lower : TyTerm (α ⊕ Fin count)) :
    α ⊕ Fin count → CompTerm (α ⊕ Fin count)
  | .inl a => .var (.inl a)
  | .inr j => if j = i then ⟨lower,.var (.inr j)⟩ else .var (.inr j)

theorem plug_eval (i : Fin count) (lower : TyTerm (α ⊕ Fin count))
    (env : α → Computation) (ts : Fin count → Common.Ty) :
    (fun n => (plug i lower n).eval Common.model (localEnv env ts)) =
      localEnv env (replace i (lower.eval Common.model (localEnv env ts)) ts) := by
  funext n
  cases n with
  | inl a => rfl
  | inr j =>
    by_cases h : j = i <;> simp [plug,replace,h,CompTerm.eval,CompTerm.var,TyTerm.eval,
      Core.PresenceGeneration.RowTerm.eval,localEnv,Core.PresenceGeneration.Comp.pure]

def direction (i : Fin count) : CommonEffectPolarity.Orientation (α ⊕ Fin count)
  | .inl _ => none
  | .inr j => if j = i then some false else none

theorem ordered_replace (i : Fin count) (env : α → Computation) (ts : Fin count → Common.Ty)
    (b : Common.Ty) (below : Common.Subtype b (ts i)) :
    Ordered (direction i) (localEnv env ts) (localEnv env (replace i b ts)) := by
  refine ⟨fun n => by cases n <;> rfl,?_⟩
  intro n
  cases n with
  | inl a => exact Common.equivalent_refl _
  | inr j =>
    by_cases h : j=i
    · subst j
      simpa [direction,Directed,localEnv,Core.PresenceGeneration.Comp.pure] using below
    · simpa [direction,replace,h,localEnv,Core.PresenceGeneration.Comp.pure] using
        Common.equivalent_refl (ts j)

def head (i : Fin count) (lower : TyTerm (α ⊕ Fin count)) : Formula scopes (α ⊕ Fin count) :=
  .core (.tyLe lower (.var (.inr i)))

/-- The head bound can mention every other pure slot and all captured
computations; the guard checks only its *own* value dependency. In the
tail constructor occurrences are allowed when polarity verifies downward
closure. All original existential binders remain scoped. -/
theorem splice_exact (i : Fin count) (lower : TyTerm (α ⊕ Fin count))
    (tail : Formula scopes (α ⊕ Fin count))
    (free : valueFree i lower = true) (good : goodFormula (direction i) tail = true)
    (env : α → Computation) :
    (Formula.existsTypes count (tail.subst (plug i lower))).Holds env ↔
      (Formula.existsTypes count (.and (head i lower) tail)).Holds env := by
  change (∃ ts, (tail.subst (plug i lower)).Holds (localEnv env ts)) ↔
    ∃ ts : Fin count → Common.Ty,
      Common.Subtype (lower.eval Common.model (localEnv env ts)) (ts i) ∧
      tail.Holds (localEnv env ts)
  constructor
  · rintro ⟨ts,held⟩
    let b : Common.Ty := lower.eval Common.model (localEnv env ts)
    rw [Formula.holds_subst,plug_eval] at held
    refine ⟨replace i b ts, ?_,held⟩
    have h' : Common.Subtype b (replace i b ts i) := by simpa only [replace_same] using Common.subtype_refl b
    exact (valueFree_replace i lower free env ts b).symm ▸ h'
  · rintro ⟨ts,below,held⟩
    refine ⟨ts, ?_⟩
    rw [Formula.holds_subst,plug_eval]
    exact formula_ordered tail _ _ _ (ordered_replace i env ts _ below) good held

/-- Leading-atom case only. It does not assume the external input normalized
to this shape; suitable checked traversal must be layered on separately. -/
def trySplice : Formula scopes (α ⊕ Fin count) → Option (Formula scopes (α ⊕ Fin count))
  | .and (.core (.tyLe lower (.var (.inr i)))) tail =>
    if valueFree i lower && goodFormula (direction i) tail
    then some (tail.subst (plug i lower))
    else none
  | _ => none

theorem trySplice_exact (body result : Formula scopes (α ⊕ Fin count))
    (checked : trySplice body = some result) (env : α → Computation) :
    (Formula.existsTypes count result).Holds env ↔ (Formula.existsTypes count body).Holds env := by
  unfold trySplice at checked
  split at checked
  next lower i tail =>
    split at checked
    next h =>
      obtain rfl := Option.some.inj checked
      obtain ⟨free,good⟩ := Bool.and_eq_true_iff.mp h
      exact splice_exact i lower tail free good env
    next => contradiction
  next => contradiction

local notation "Fml" => Formula scopes (α ⊕ Fin count)

def conj : List (Formula scopes β) → Formula scopes β
  | [] => .core .top
  | head :: tail => .and head (conj tail)

theorem conj_exact (xs : List (Formula scopes β)) (e : β → Computation) :
    (conj xs).Holds e ↔ ∀ f ∈ xs, f.Holds e := by
  induction xs with
  | nil => simp [conj,Formula.Holds,Core.PresenceGeneration.Formula.Holds]
  | cons a l ih => simp only [conj,Formula.Holds,ih,List.mem_cons,or_imp,forall_and,forall_eq]

/-- Checked selection of a least witness inside a conjunction. Every skipped
conjunct is passed intact into the polarity check and eventual substitution. -/
def pick (seen : List Fml) : List Fml → Option Fml
  | [] => none
  | a :: more =>
    match trySplice (.and a (conj (seen ++ more))) with
    | some out => some out
    | none => pick (a :: seen) more

theorem pick_exact (seen todo : List Fml) (out : Fml)
    (h : pick seen todo = some out) (e : α → Computation) :
    (Formula.existsTypes count out).Holds e ↔
      (Formula.existsTypes count (conj (seen ++ todo))).Holds e := by
  induction todo generalizing seen with
  | nil => cases h
  | cons a rest ih =>
    unfold pick at h
    split at h
    next v proof =>
      obtain rfl := Option.some.inj h
      apply (trySplice_exact _ _ proof e).trans
      change (∃ ts, _) ↔ ∃ ts, _
      apply exists_congr
      intro ts
      simp only [Formula.Holds,conj_exact,List.mem_append,List.mem_cons,or_imp,forall_and,forall_eq]
      exact and_left_comm
    next _ =>
      apply (ih (a :: seen) h).trans
      change (∃ ts, _) ↔ ∃ ts, _
      apply exists_congr
      intro ts
      simp only [conj_exact,List.mem_append,List.mem_cons,or_imp,forall_and,forall_eq]
      exact and_assoc.trans and_left_comm

/-- Factor only conjunction at this stage. Existing disjunctions stay
intact, and even a hidden lower bound is never used across a disjunction. -/
def flattenCore : Core.PresenceGeneration.Formula β → List (Formula scopes β)
  | .and a b => flattenCore a ++ flattenCore b
  | t => [.core t]

theorem flattenCore_exact (t : Core.PresenceGeneration.Formula β) (e : β → Computation) :
    (conj (flattenCore (scopes := scopes) t)).Holds e ↔ t.Holds Common.model e := by
  induction t <;> simp [flattenCore,conj_exact,Formula.Holds,Core.PresenceGeneration.Formula.Holds,List.mem_append,or_imp,forall_and] at *
  case and _ _ ha hb => exact and_congr (ha e) (hb e)

def flatten : Formula scopes β → List (Formula scopes β)
  | .and a b => flatten a ++ flatten b
  | .core t => flattenCore t
  | other => [other]

theorem flatten_exact (f : Formula scopes β) (e : β → Computation) :
    (conj (flatten f)).Holds e ↔ f.Holds e := by
  induction f with
  | core t => exact flattenCore_exact t e
  | and a b ha hb =>
    simp only [conj_exact] at ha hb
    simp [flatten,conj_exact,Formula.Holds,List.mem_append,or_imp,forall_and,← ha,← hb]
  | rowLe | or | existsSlot | existsTypes | forallTypes =>
    simp [flatten,conj_exact]

def spliceFuel : Nat → Fml → Fml
  | 0, body => body
  | fuel + 1, body =>
    match pick [] (flatten body) with
    | none => body
    | some next => spliceFuel fuel next

theorem spliceFuel_exact (fuel : Nat) (body : Fml) (e : α → Computation) :
    (Formula.existsTypes count (spliceFuel fuel body)).Holds e ↔
      (Formula.existsTypes count body).Holds e := by
  induction fuel generalizing body with
  | zero => rfl
  | succ fuel ih =>
    unfold spliceFuel
    split
    next => rfl
    next next h =>
      refine (ih next).trans ((pick_exact [] (flatten body) next h e).trans ?_)
      exact exists_congr (fun locals => flatten_exact _ (localEnv e locals))

/-- Traverse the original scope tree. Existential alternatives and scope
boundaries are never fused across separate arms. -/
def pass : Formula scopes β → Formula scopes β
  | .core body => .core body
  | .rowLe a b => .rowLe a b
  | .and a b => .and (pass a) (pass b)
  | .or a b => .or (pass a) (pass b)
  | .existsSlot a => .existsSlot (pass a)
  | .forallTypes n a => .forallTypes n (pass a)
  | .existsTypes n a => .existsTypes n (spliceFuel n (pass a))

theorem pass_exact (f : Formula scopes β) (e : β → Computation) :
    (pass f).Holds e ↔ f.Holds e := by
  induction f with
  | core | rowLe => rfl
  | and a b ha hb => exact and_congr (ha e) (hb e)
  | or a b ha hb => exact or_congr (ha e) (hb e)
  | existsSlot a ha => exact exists_congr fun _ => ha _
  | forallTypes _ a ha => exact forall_congr' fun _ => ha _
  | existsTypes n a ha =>
    exact (spliceFuel_exact n (pass a) e).trans (exists_congr fun _ => ha _)

end Yulang.I143.C678.ScopedLower
