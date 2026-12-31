import Yulang.RecursiveEffects
import Yulang.SignedStructural
import Yulang.StructuralDecisions

/-!
# No finite basis of ground instances even for the identity

Each use can ask for a new variant label. A single typing of the identity
can witness at most one of these demands, even if the typing itself uses
intersections, unions or nonempty rows. This separates finite lists of
ground offers from parametric schemes, and from the finite demands of
an individual client. The label space here is the Nat of the reference
model, with no bound from a particular source file.
-/
namespace Yulang.DemandSeparation

open RecursiveEffects SignedStructural
open Inference (Comp)
open StructuralDecisions (Comparison checkSigned checkSigned_exact)

variable {d : Nat} {K Op : Type}
local notation "M" => model d K
local notation "C" => Comp M

def tag (d : Nat) (K : Type) (i : Nat) : Ty d K := .variant i (.base .int)

def demand (d : Nat) (K : Type) (i : Nat) : Ty d K :=
  .arrow (tag d K i) [] (tag d K i) []

private theorem rowTrans {x y z : Directed.Row d K} (xy : RowLe x y) (yz : RowLe y z) :
    RowLe x z := fun k h => yz k (xy k h)

private theorem tag_eq {i j : Nat} (h : Subtype (tag d K i) (tag d K j)) : i = j := by
  unfold tag at h
  cases Comparison.complete (leRow := @RowLe d K) rowTrans h with
  | refl | variant => rfl
  | record shape => cases shape

private theorem bounds (a : C) (i : Nat)
    (h : Subtype (Comp.arrow M a a) (demand d K i)) :
    Subtype (tag d K i) a.1 ∧ Subtype a.1 (tag d K i) := by
  obtain ⟨t,r⟩ := a
  change Subtype (.arrow t r t r : Ty d K) (.arrow (tag d K i) [] (tag d K i) []) at h
  cases Comparison.complete (leRow := @RowLe d K) rowTrans h with
  | refl => exact ⟨.refl _, .refl _⟩
  | arrow lhs _ rhs _ => exact ⟨lhs.sound, rhs.sound⟩
  | record shape => cases shape

theorem incomparable (d : Nat) (K : Type) (i j : Nat) :
    Subtype (demand d K i) (demand d K j) ↔ i = j := by
  constructor
  · intro h
    exact tag_eq (bounds (d := d) (K := K) (tag d K i, []) j h).2
  · rintro rfl
    exact .refl _

variable [DecidableEq K] (sigs : Op → Signature (model d K) K)
  (Γ : List (Binding (model d K) Op K (Fin d)))

def Offers (c : C) : Prop :=
  Typing M (rowView d K) sigs Γ (.lam (.var 0)) c

/-- One symbolic parameter suffices, including its latent row. -/
theorem offers_iff (c : C) :
    Offers sigs Γ c ↔ ∃ a : C, Subtype (Comp.arrow M a a) c.1 := by
  constructor
  · intro ok
    obtain ⟨a, b, body, last⟩ := (Typing.lam_iff ..).mp ok
    obtain ⟨binding, get, typed⟩ := (Typing.var_iff ..).mp body
    change some (.mono a) = some binding at get
    cases get
    obtain ⟨ty, row⟩ := (BindingTyping.mono_iff ..).mp typed
    exact ⟨a, .trans (.arrow (.refl _) (row_refl _) ty row) last.1⟩
  · rintro ⟨a, sub⟩
    exact .lam (a := a) (b := a)
      (.var (b := .mono a) rfl (.mono ⟨.refl _, row_refl _⟩)) ⟨sub, row_bottom _⟩

theorem accepts (i : Nat) : Offers sigs Γ (demand d K i, []) :=
  (offers_iff sigs Γ _).mpr ⟨(tag d K i, []), .refl _⟩

/-- The same two requests occur in a single continuation, and succeed
at separate occurrences of the generalized binding. -/
theorem paired_uses (i j : Nat) :
    Typing M (rowView d K) sigs Γ
      (.letE (.lam (.var 0)) (.pair (.var 0) (.var 0)))
      (.pair (demand d K i) (demand d K j), []) := by
  have use (n : Nat) :
      Typing M (rowView d K) sigs (.poly (.lam (.var 0)) Γ :: Γ)
        (.var 0) (demand d K n, []) :=
    .var (b := .poly (.lam (.var 0)) Γ) rfl (.poly (accepts sigs Γ n) (row_refl _))
  rw [Typing.letValue_iff _ _ _ _ _ _ _ rfl]
  exact .inl ⟨⟨demand d K i, accepts sigs Γ i⟩,
    .pair (use i) (use j) ⟨.refl _, row_refl _⟩⟩

/-- No successful offer is below two different requests. -/
theorem one_label {c : C} {i j : Nat} (ok : Offers sigs Γ c)
    (left : Subtype c.1 (demand d K i)) (right : Subtype c.1 (demand d K j)) :
    i = j := by
  obtain ⟨a, sub⟩ := (offers_iff sigs Γ c).mp ok
  exact tag_eq (.trans (bounds a i (.trans sub left)).1 (bounds a j (.trans sub right)).2)

theorem meet_rejected {i j : Nat} (different : i ≠ j) (r : Directed.Row d K) :
    ¬ Offers sigs Γ (.inter (demand d K i) (demand d K j), r) := by
  intro ok
  exact different (one_label sigs Γ ok (.interLeft _ _) (.interRight _ _))

/-- Starting at any specified label, find a request missed by a finite
list of sound offers. If the first candidate is taken, the same generator
cannot take the next one. Only comparison of ground types is required. -/
theorem missed (offers : List C) (sound : ∀ c ∈ offers, Offers sigs Γ c) (start : Nat) :
    ∃ i, start ≤ i ∧ ∀ c ∈ offers, ¬ Subtype c.1 (demand d K i) := by
  induction offers generalizing start with
  | nil => exact ⟨start, Nat.le_refl _, by simp⟩
  | cons x xs ih =>
    have tail : ∀ c ∈ xs, Offers sigs Γ c := fun c h => sound c (List.mem_cons_of_mem _ h)
    obtain ⟨i, hi, first⟩ := ih tail start
    by_cases hit : checkSigned x.1 (demand d K i) = true
    · obtain ⟨j, hj, later⟩ := ih tail (i + 1)
      refine ⟨j, Nat.le_trans hi (Nat.le_of_lt hj), ?_⟩
      intro c member
      rcases List.mem_cons.mp member with rfl | mem
      · exact fun h => Nat.ne_of_lt hj
          (one_label sigs Γ (sound _ (List.mem_cons_self ..)) ((checkSigned_exact ..).mp hit) h)
      · exact later c mem
    · refine ⟨i, hi, ?_⟩
      intro c member
      rcases List.mem_cons.mp member with rfl | mem
      · exact fun h => hit ((checkSigned_exact ..).mpr h)
      · exact first c mem

theorem no_finite_basis :
    ¬ ∃ offers : List C, ∀ c : C, Offers sigs Γ c ↔ ∃ x ∈ offers, Comp.le M x c := by
  rintro ⟨offers, eq⟩
  have sound : ∀ c ∈ offers, Offers sigs Γ c :=
    fun c mem => (eq c).mpr ⟨c, mem, .refl _, row_refl _⟩
  obtain ⟨i, _, absent⟩ := missed sigs Γ offers sound 0
  obtain ⟨x, mem, le⟩ := (eq _).mp (accepts sigs Γ i)
  exact absent x mem le.1

/-- Restricting clients to pure results still does not give a finite
basis of ground value types. -/
theorem no_finite_pure_basis :
    ¬ ∃ ts : List (Ty d K), ∀ t : Ty d K,
        Offers sigs Γ (t, []) ↔ ∃ x ∈ ts, Subtype x t := by
  rintro ⟨ts, eq⟩
  let pure : Ty d K → C := fun t => (t, [])
  have sound : ∀ c ∈ ts.map pure, Offers sigs Γ c := by
    intro c mem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
    exact (eq x).mpr ⟨x, hx, .refl _⟩
  obtain ⟨i, _, absent⟩ := missed sigs Γ _ sound 0
  obtain ⟨x, mem, le⟩ := (eq _).mp (accepts sigs Γ i)
  exact absent (pure x) (List.mem_map_of_mem mem) le

end Yulang.DemandSeparation
