import Yulang.GeneralDeclarativeI65I74SurfaceA2S5Goal602

/-! Evidence-bearing diagnostics for the genuine known-list seat list.
This is not a where verifier or a way to choose the first rival. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5

inductive RootDiagnostic where
  | missing
  | unique (s : Seat)
  | overlappingImpls (first next : Seat)
  | competingRoles (first rival : Seat)
  deriving DecidableEq, Repr

def diagnose : List Seat → RootDiagnostic
  | [] => .missing
  | [s] => .unique s
  | a::b::bs =>
    match (b::bs).find? (fun t => t.roleOwner != a.roleOwner) with
    | none => .overlappingImpls a b
    | some t => .competingRoles a t

/-- Retained witnesses are in increasing written order. Two same-role
witnesses here are truly different impl seats, not two copies of one. -/
def ExactDiagnostic (ss : List Seat) : RootDiagnostic → Prop
  | .missing => ss = []
  | .unique s => ss = [s]
  | .overlappingImpls a b =>
    ∃ rest, ss = a::b::rest ∧ a.ordinal < b.ordinal ∧
      ∀ t ∈ b::rest, t.roleOwner = a.roleOwner
  | .competingRoles a t =>
    ∃ rest, ss = a::rest ∧ t ∈ rest ∧ a.ordinal < t.ordinal ∧ t.roleOwner ≠ a.roleOwner

theorem root_diagnostic_keeps_real_overlap_or_distinct_role
    {ss : List Seat} (ordered : ss.Pairwise (fun a b => a.ordinal < b.ordinal)) :
    ExactDiagnostic ss (diagnose ss) := by
  cases ss with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons b bs =>
      have earliest := (List.pairwise_cons.mp ordered).1
      change ExactDiagnostic (a::b::bs)
        (match (b::bs).find? (fun t => t.roleOwner != a.roleOwner) with
         | none => .overlappingImpls a b | some t => .competingRoles a t)
      cases eq : (b::bs).find? (fun t => t.roleOwner != a.roleOwner) with
      | none =>
        refine ⟨bs,rfl,earliest b (by simp),?_⟩
        intro t mem
        have no := (List.find?_eq_none.mp eq) t mem
        simpa using no
      | some t =>
        have mem := List.mem_of_find?_eq_some eq
        exact ⟨b::bs,rfl,mem,earliest t mem,by simpa using List.find?_some eq⟩

theorem overlapping_witnesses_cannot_be_the_same_physical_seat
    {ss : List Seat} {a b : Seat}
    (valid : ExactDiagnostic ss (.overlappingImpls a b)) : a ≠ b := by
  intro same
  obtain ⟨_,_,order,_⟩ := valid
  exact Nat.lt_irrefl _ (same ▸ order)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
