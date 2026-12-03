import Yulang.GeneralDeclarativeI65I74SurfaceA2S5AuthoredRoleSites612

/-! Exact ordered role IDs from a finite actual implementation roster.
Deduplication is for the role view only; no implementation seats are
added, discarded, or merged by the real root classification. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.RoleScan613
open SurfaceA2Goal594 S1 S1.File596 S4 S5 OnePrep612

private theorem role_row_reads_its_own_index
    {f : File} {j : Nat} {seat : Nat × Role}
    (read : I116.authoredRoleAt f j = some seat) :
    seat.1 = j := by
  cases row : f.rows[j]? with
  | none => simp [I116.authoredRoleAt,row] at read
  | some loc =>
    cases tag : loc.value <;> simp [I116.authoredRoleAt,row,tag] at read
    subst seat
    rfl

set_option maxHeartbeats 70000 in
theorem original_role_indices_are_strictly_increasing (f : File) (c : Call) :
    (I116.eligibleRoles f c).Pairwise (fun (a b : Nat × Role) => a.1 < b.1) := by
  have ordered : List.Pairwise (fun a b : Nat => a < b) (I116.positions f) := List.pairwise_lt_range
  have afterFilter : List.Pairwise (fun a b : Nat × Role => a.1 < b.1)
      ((I116.positions f).filterMap (I116.authoredRoleAt f)) := by
    apply List.Pairwise.filterMap (S := fun a b : Nat × Role => a.1 < b.1)
      (I116.authoredRoleAt f) _ ordered
    intro i j before a readA b readB
    rw [role_row_reads_its_own_index readA,role_row_reads_its_own_index readB]
    exact before
  unfold I116.eligibleRoles
  exact afterFilter.filter _

/-- Insert just a role index, not an implementation seat. -/
def insertRoleOwner (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: js => if i < j then i :: j :: js else
      if i = j then j :: js else j :: insertRoleOwner i js

theorem mem_insert_role_owner {i k : Nat} {xs : List Nat} :
    k ∈ insertRoleOwner i xs ↔ k = i ∨ k ∈ xs := by
  induction xs with
  | nil => simp [insertRoleOwner]
  | cons j js ih =>
    by_cases lt : i < j
    · simp [insertRoleOwner,lt]
    · by_cases eq : i = j
      · subst j
        simp [insertRoleOwner]
      · simp only [insertRoleOwner,lt,eq,ite_false,List.mem_cons,ih]
        exact or_left_comm

theorem insert_role_owner_preserves_strict_order {i : Nat} {xs : List Nat}
    (sorted : xs.Pairwise (· < ·)) : (insertRoleOwner i xs).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [insertRoleOwner]
  | cons j js ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp sorted
    by_cases lt : i < j
    · simp only [insertRoleOwner,lt,ite_true]
      apply List.pairwise_cons.mpr
      refine ⟨?_,sorted⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact lt
      · exact Nat.lt_trans lt (first k hk)
    · by_cases eq : i = j
      · subst i
        simpa [insertRoleOwner] using sorted
      · simp only [insertRoleOwner,lt,eq,ite_false]
        apply List.pairwise_cons.mpr
        refine ⟨?_,ih tail⟩
        intro k hk
        rcases mem_insert_role_owner.mp hk with rfl | hk
        · exact Nat.lt_of_le_of_ne (Nat.le_of_not_gt lt) (Ne.symm eq)
        · exact first k hk

def orderedRoleOwners (ss : List Seat) : List Nat :=
  ss.foldr (fun s xs => insertRoleOwner s.roleOwner xs) []

theorem ordered_role_owner_occurs_iff_an_implementation_uses_it (ss : List Seat) (i : Nat) :
    i ∈ orderedRoleOwners ss ↔ i ∈ ss.map Seat.roleOwner := by
  induction ss with
  | nil => simp [orderedRoleOwners]
  | cons s rest ih =>
    change i ∈ insertRoleOwner s.roleOwner (orderedRoleOwners rest) ↔ i ∈ s.roleOwner :: rest.map Seat.roleOwner
    rw [mem_insert_role_owner,List.mem_cons,ih]

theorem ordered_role_owners_are_strictly_increasing (ss : List Seat) :
    (orderedRoleOwners ss).Pairwise (· < ·) := by
  induction ss with
  | nil => simp [orderedRoleOwners]
  | cons s rest ih =>
    exact insert_role_owner_preserves_strict_order (i := s.roleOwner) ih

theorem exact_roster_reconstructs_the_full_ordered_role_id_list
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {p : Prepared} {ss : List Seat}
    (exactRoster : ExactOriginalRoster b f q c p ss) :
    orderedRoleOwners ss = (I116.eligibleRoles f c).map Prod.fst := by
  have left := ordered_role_owners_are_strictly_increasing ss
  have right : ((I116.eligibleRoles f c).map Prod.fst).Pairwise (· < ·) :=
    List.pairwise_map.mpr (original_role_indices_are_strictly_increasing f c)
  have hperm : (orderedRoleOwners ss).Perm ((I116.eligibleRoles f c).map Prod.fst) :=
    (List.perm_ext_iff_of_nodup (left.imp Nat.ne_of_lt) (right.imp Nat.ne_of_lt)).mpr (fun i =>
      (ordered_role_owner_occurs_iff_an_implementation_uses_it ss i).trans
        ((actual_typed_roster_and_independently_enumerated_roles_have_the_same_sites exactRoster i).symm))
  exact List.Perm.eq_of_pairwise (le := (· ≤ ·))
    (fun a b _ _ ab ba => Nat.le_antisymm ab ba) (left.imp Nat.le_of_lt) (right.imp Nat.le_of_lt) hperm

def rolesFromRoster (f : File) (ss : List Seat) : List (Nat × Role) :=
  (orderedRoleOwners ss).filterMap (I116.authoredRoleAt f)

theorem authored_role_row_read_matches_its_exact_statement {f : File} {i : Nat} {r : Role}
    (h : atStmt f i = some (.role r)) :
    I116.authoredRoleAt f i = some (i,r) := by
  obtain ⟨a,eq,tag⟩ := Option.map_eq_some_iff.mp h
  simp [I116.authoredRoleAt,eq,tag]

private theorem read_sorted_eligible_rows_back {f : File} (rs : List (Nat × Role))
    (h : ∀ a ∈ rs, atStmt f a.1 = some (.role a.2)) :
    (rs.map Prod.fst).filterMap (I116.authoredRoleAt f) = rs := by
  induction rs with
  | nil => rfl
  | cons a rest ih =>
    have ha := authored_role_row_read_matches_its_exact_statement (h a List.mem_cons_self)
    have hr := ih (fun v mem => h v (List.mem_cons_of_mem _ mem))
    simp only [List.map_cons,List.filterMap_cons,ha,hr]

theorem exact_roster_reconstructs_the_full_ordered_authored_role_list
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {p : Prepared} {ss : List Seat}
    (exactRoster : ExactOriginalRoster b f q c p ss) :
    rolesFromRoster f ss = I116.eligibleRoles f c := by
  rw [rolesFromRoster,exact_roster_reconstructs_the_full_ordered_role_id_list exactRoster]
  apply read_sorted_eligible_rows_back
  intro a member
  exact (i116_eligible_role_is_exactly_a_direct_authored_role_site.mp member).1

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.RoleScan613
