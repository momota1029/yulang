import Yulang.I143PureArmEntry689

/-! Merge only lower-bound obligations on the same resolved center.
This normalizes the residual model set, not the operation identity
or a public solver choice. A merged lower may have a structural
union witness although all four basic ground values fail. -/
namespace Yulang.I143.C689.IntervalPacket
open Yulang.I143.C687
open Yulang.I143.C688
open PendingInterval (Interval)
open Common (Ty Subtype)
open SymbolicEntry (Input)
open CommonEffectRecursiveSource (Typing)
open CommonEffectRequestGeneration (Computation)

def bound (rs : List (Interval n)) (k : Fin n) : Ty :=
  rs.foldr (fun r soFar => if r.active.center = k then .union (.base r.code.argument) soFar else soFar) .bottom

theorem one_center (rs : List (Interval n)) (k : Fin n) (T : Ty) :
    Subtype (bound rs k) T ↔
      ∀ r ∈ rs, r.active.center = k → Subtype (.base r.code.argument) T := by
  induction rs with
  | nil =>
    exact ⟨fun _ _ h => False.elim (List.not_mem_nil h),fun _ => CommonEffectTypeNormalisation.bottom_subtype _⟩
  | cons r tail ih =>
    change Subtype (if r.active.center = k then .union (.base r.code.argument) (bound tail k) else bound tail k) T ↔ _
    by_cases same : r.active.center = k
    · rw [ite_eq_left same,Common.common_union_is_join,ih]
      constructor
      · rintro ⟨head,rest⟩ w h eq
        rcases List.mem_cons.mp h with h | h
        · subst w
          exact head
        · exact rest _ h eq
      · intro all
        exact ⟨all _ List.mem_cons_self same,fun w h eq => all _ (List.mem_cons_of_mem _ h) eq⟩
    · rw [ite_eq_right same,ih]
      constructor
      · intro all w h eq
        rcases List.mem_cons.mp h with h | h
        · subst w
          exact False.elim (same eq)
        · exact all _ h eq
      · exact fun all w h eq => all _ (List.mem_cons_of_mem _ h) eq

def Holds (rs : List (Interval n)) (v : Fin n → Ty) : Prop := ∀ r ∈ rs, r.Holds v

theorem normal_models (rs : List (Interval n)) (v : Fin n → Ty) :
    Holds rs v ↔ ∀ k, Subtype (bound rs k) (v k) := by
  constructor
  · intro all k
    apply (one_center rs k _).mpr
    intro r mem eq
    rw [← eq]
    exact all r mem
  · intro each r mem
    exact (one_center rs r.active.center _).mp (each r.active.center) r mem rfl

theorem least_valuation (rs : List (Interval n)) : Holds rs (bound rs) :=
  (normal_models rs _).mpr fun _ => Common.subtype_refl _

def read (xs : List (Input n)) : Option (List (Interval n)) :=
  match xs with
  | [] => some []
  | i :: more =>
    match PendingInterval.inspect i,read more with
    | some r,some rest => some (r :: rest)
    | _,_ => none

inductive Authenticated : List (Input n) → List (Interval n) → Prop
  | nil : Authenticated [] []
  | cons : PendingInterval.inspect i = some r → Authenticated xs rest → Authenticated (i::xs) (r::rest)

theorem read_exact (xs : List (Input n)) (rs : List (Interval n)) :
    read xs = some rs ↔ Authenticated xs rs := by
  constructor
  · induction xs generalizing rs with
    | nil =>
      intro h
      have eq : [] = rs := Option.some.inj h
      subst rs
      exact .nil
    | cons i xs ih =>
      intro h
      cases found : PendingInterval.inspect i with
      | none => simp [read,found] at h
      | some r =>
        cases tail : read xs with
        | none => simp [read,found,tail] at h
        | some rest =>
          simp [read,found,tail] at h
          subst rs
          exact .cons found (ih rest tail)
  · intro h
    induction h with
    | nil => rfl
    | cons a _ ih => simp only [read,a,ih]

def TypableAt (v : Fin n → Ty) : List (Input n) → Prop
  | [] => True
  | i::xs =>
    (∃ c : Computation, Typing (SymbolicTyping.semantics i.table v) [] i.ast.embed c) ∧ TypableAt v xs

theorem read_models (xs : List (Input n)) (rs : List (Interval n))
    (found : read xs = some rs) (v : Fin n → Ty) : Holds rs v ↔ TypableAt v xs := by
  induction (read_exact xs rs).mp found with
  | nil =>
    exact ⟨fun _ => trivial,fun _ _ h => False.elim (List.not_mem_nil h)⟩
  | @cons i r xs rest hit auth ih =>
    have split : Holds (r::rest) v ↔ r.Holds v ∧ Holds rest v :=
      ⟨fun all => ⟨all r List.mem_cons_self,fun x p => all x (List.mem_cons_of_mem _ p)⟩,
        fun ⟨head,more⟩ x p => (List.mem_cons.mp p).elim (fun yes => yes ▸ head) (more x)⟩
    exact split.trans (and_congr (PendingInterval.model_exact i r hit v) (ih ((read_exact xs rest).mpr auth)))

def respecting (p : List (Interval n)) (captured : FamilyFrame.Frame n) (ambient : Fin n → Ty)
    (k : Fin n) : Ty := if k ∈ captured then ambient k else bound p k

theorem capture_feasibility (rs : List (Interval n)) (captured : FamilyFrame.Frame n) (ambient : Fin n → Ty) :
    (∃ v, FamilyFrame.Extends captured ambient v ∧ Holds rs v) ↔
      ∀ k ∈ captured, Subtype (bound rs k) (ambient k) := by
  constructor
  · rintro ⟨v,he,holds⟩ k mem
    rw [← he k mem]
    exact (normal_models rs v).mp holds k
  · intro good
    refine ⟨respecting rs captured ambient,fun k mem => ite_eq_left mem,?_⟩
    apply (normal_models rs _).mpr
    intro k
    by_cases mem : k ∈ captured
    · simpa only [respecting,ite_eq_left mem] using good k mem
    · simp only [respecting,ite_eq_right mem]
      exact Common.subtype_refl _

end Yulang.I143.C689.IntervalPacket
