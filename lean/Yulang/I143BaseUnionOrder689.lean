import Yulang.I143SymbolicSignatureTree689

/-! Finite unions of primitive heads have exact structural order in
the actual common model: membership is observable through a role
containing every primitive head except the queried one. In particular a
bool/int join is not replaced by top or by an arbitrary basic value. -/
namespace Yulang.I143.C689.BaseUnionOrder
open Yulang.I143.C687
open Yulang.I143.C688
open Yulang.Inference (Base)
open Common (Ty Subtype Equivalent rowLe)
open CommonFinite (ProbeAt producerLeAt_iff_probe)
open C685.ArrowShape (E)
open ProducerContextual (Head)
open Core.PresenceGeneration (TyTerm)

def ty : List Base → Ty
  | [] => .bottom
  | a::rest => .union (.base a) (ty rest)

def term : List Base → TyTerm Empty
  | [] => .bottom
  | a::rest => .union (.base a) (term rest)

theorem eval_term (xs : List Base) : (term xs).eval Common.model Empty.elim = ty xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    change CommonSyntax.Layer.union (.base a) ((term rest).eval Common.model Empty.elim) = _
    rw [ih]
    rfl

def notHead (b : Base) : E :=
  ⟨fun _ => .top,fun _ => (GroundProfile.bases.filter (· != b)).map Head.base⟩

theorem base_probe (a b : Base) :
    ProbeAt rowLe 0 (notHead b) (Common.observeTy 0 (.base a)) (.role 0) ↔ a ≠ b := by
  rw [C685.HeadDecision.role]
  cases a <;> cases b <;> decide

theorem excludes_probe (xs : List Base) (b : Base) :
    ProbeAt rowLe 0 (notHead b) (Common.observeTy 0 (ty xs)) (.role 0) ↔ b ∉ xs := by
  induction xs with
  | nil =>
    exact ⟨fun _ h => List.not_mem_nil h,fun _ => CommonFinite.probeAt_bottom _ _⟩
  | cons a rest ih =>
    change ProbeAt rowLe 0 (notHead b)
      (.union (Common.observeTy 0 (.base a)) (Common.observeTy 0 (ty rest))) (.role 0) ↔ _
    rw [CommonFinite.probeAt_union,base_probe,ih,List.mem_cons]
    exact ⟨fun ⟨one,more⟩ h => h.elim (fun e => one e.symm) more,
      fun no => ⟨fun h => no (Or.inl h.symm),fun h => no (Or.inr h)⟩⟩

theorem source_union (xs : List Base) (T : Ty) :
    Subtype (ty xs) T ↔ ∀ a ∈ xs, Subtype (.base a) T := by
  induction xs with
  | nil =>
    exact ⟨fun _ _ h => False.elim (List.not_mem_nil h),fun _ => CommonEffectTypeNormalisation.bottom_subtype _⟩
  | cons a rest ih =>
    change Subtype (.union (.base a) (ty rest)) T ↔ _
    rw [Common.common_union_is_join,ih]
    exact ⟨fun ⟨one,more⟩ b h => (List.mem_cons.mp h).elim (fun h => h ▸ one) (more b),
      fun all => ⟨all a List.mem_cons_self,fun b h => all b (List.mem_cons_of_mem _ h)⟩⟩

theorem contains_base (a : Base) (xs : List Base) :
    Subtype (.base a) (ty xs) ↔ a ∈ xs := by
  constructor
  · intro sub
    by_cases mem : a ∈ xs
    · exact mem
    · have obs := (excludes_probe xs a).mpr mem
      have contradiction := (producerLeAt_iff_probe _ _ _).mp (sub 0 0) _ _ obs
      exact False.elim ((base_probe a a).mp contradiction rfl)
  · induction xs with
    | nil => intro h; cases h
    | cons h t ih =>
      intro mem
      have join := (Common.common_union_is_join (.base h) (ty t) _).mp
        (Common.subtype_refl (ty (h::t)))
      rcases List.mem_cons.mp mem with eq | hit
      · subst h
        exact join.1
      · exact Common.subtype_trans (ih hit) join.2

theorem subset_iff (xs ys : List Base) :
    Subtype (ty xs) (ty ys) ↔ ∀ a ∈ xs, a ∈ ys := by
  rw [source_union]
  exact ⟨fun all a m => (contains_base a ys).mp (all a m),
    fun all a m => (contains_base a ys).mpr (all a m)⟩

theorem same_members_iff (xs ys : List Base) :
    Equivalent (ty xs) (ty ys) ↔ ∀ a, a ∈ xs ↔ a ∈ ys :=
  ⟨fun ⟨f,r⟩ a => ⟨(subset_iff xs ys).mp f a,(subset_iff ys xs).mp r a⟩,
    fun all => ⟨(subset_iff xs ys).mpr (fun a => (all a).mp),(subset_iff ys xs).mpr (fun a => (all a).mpr)⟩⟩

theorem not_top (xs : List Base) (a : Base) (miss : a ∉ xs) : ¬ Subtype .top (ty xs) := by
  intro h
  have legal := (excludes_probe xs a).mpr miss
  have wrong := (producerLeAt_iff_probe _ _ _).mp (h 0 0) _ _ legal
  rw [C685.HeadDecision.role] at wrong
  contradiction

end Yulang.I143.C689.BaseUnionOrder
