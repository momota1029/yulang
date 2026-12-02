import Yulang.GeneralDeclarativeI65I74SurfaceLexicalFibers592

/-! Scoped source verification. These packets preserve replay partitions
and link order, but are not general CST proofs and do not alter S1–S3. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
namespace Composed593

open Lexical592

abbrev Address := Nat × LinkSite
abbrev FiberRow := Address × List Nat

structure FileCallKey where
  actualText : String
  statements : List (Located Statement)
  callIndex : Nat
  deriving DecidableEq

def originalKey (f : File) (q : Nat) : FileCallKey :=
  ⟨f.text,f.statements,q⟩

theorem original_key_remembers_both_the_file_and_call {f g : File} {q r : Nat} :
    originalKey f q = originalKey g r ↔ f = g ∧ q = r := by
  cases f
  cases g
  simp [originalKey,and_assoc]

def fiberView (t : Tape) (ds : List Address) : List FiberRow :=
  ds.map fun a => (a,linksTo t a.1 a.2)

structure Pieces where
  key : FileCallKey
  groups : List (List FiberRow)
  deriving DecidableEq

def record (f : File) (q : Nat) (t : Tape) (chunks : List (List Address)) : Pieces :=
  ⟨originalKey f q,chunks.map (fiberView t)⟩

def check (f : File) (q : Nat) (t : Tape) (chunks : List (List Address)) (a : Pieces) : Bool :=
  decide (a.key = originalKey f q ∧ a.groups = chunks.map (fiberView t))

def join (a b : Pieces) : Option Pieces :=
  if a.key = b.key then some ⟨a.key,a.groups ++ b.groups⟩ else none

theorem record_passes (f : File) (q : Nat) (t : Tape) (cs : List (List Address)) :
    check f q t cs (record f q t cs) = true := by
  simp [check,record]

theorem check_is_exact {f : File} {q : Nat} {t : Tape} {cs : List (List Address)} {a : Pieces} :
    check f q t cs a = true ↔ a = record f q t cs := by
  cases a
  simp [check,record]

theorem join_rejects_wrong_key {a b : Pieces} (h : a.key ≠ b.key) :
    join a b = none := by
  simp [join,h]

theorem join_records (f : File) (q : Nat) (t : Tape) (cs ds : List (List Address)) :
    join (record f q t cs) (record f q t ds) = some (record f q t (cs ++ ds)) := by
  simp [join,record,List.map_append]

/-- Both association orders return the same ordered group packet, or
both fail. Neither order can erase a mismatch of the original key. -/
theorem join_is_associative (a b c : Pieces) :
    (join a b).bind (fun ab => join ab c) =
      (join b c).bind (fun bc => join a bc) := by
  by_cases ab : a.key = b.key
  · by_cases bc : b.key = c.key
    · simp [join,ab,bc,List.append_assoc]
    · simp [join,ab,bc]
  · by_cases bc : b.key = c.key
    · have ac : a.key ≠ c.key := fun e => ab (e.trans bc.symm)
      simp [join,bc,ac]
    · simp [join,ab,bc]

/-- The boundary between the two archived producers is trusted only
after matching the number of groups to the expected left partition. -/
theorem joined_groups_iff_both_read_back_at_declared_split
    {f : File} {q : Nat} {t : Tape} {cs ds : List (List Address)}
    {a b j : Pieces} (joinOut : join a b = some j)
    (size : a.groups.length = cs.length) :
    check f q t (cs ++ ds) j = true ↔
      check f q t cs a = true ∧ check f q t ds b = true := by
  unfold join at joinOut
  split at joinOut
  next same =>
    have e := Option.some.inj joinOut
    subst j
    simp only [check,decide_eq_true_eq,List.map_append]
    constructor
    · intro joined
      obtain ⟨left,right⟩ := List.append_inj joined.2
        (size.trans (List.length_map (f := fiberView t)).symm)
      exact ⟨⟨joined.1,left⟩,⟨same.symm.trans joined.1,right⟩⟩
    · rintro ⟨⟨key,left⟩,_,right⟩
      exact ⟨key,by rw [left,right]⟩
  next => contradiction

theorem joined_single_chunks_iff_both_read_back {f : File} {q : Nat} {t : Tape}
    {ss ds : List Address} {a b j : Pieces} (joinOut : join a b = some j)
    (oneA : a.groups.length = 1) :
    check f q t [ss,ds] j = true ↔
      check f q t [ss] a = true ∧ check f q t [ds] b = true :=
  joined_groups_iff_both_read_back_at_declared_split
    (cs := [ss]) (ds := [ds]) joinOut oneA

/-- The combined ordered data alone do not recover the split between
inputs: an empty first packet can be paired with a two-group packet. -/
theorem accepted_join_does_not_recover_an_undeclared_split (f : File) (q : Nat) (t : Tape)
    (xs ys : List Address) :
    let empty := record f q t []
    let two := record f q t [xs,ys]
    join empty two = some two ∧ check f q t [xs,ys] two = true ∧
      check f q t [xs] empty = false := by
  refine ⟨join_records f q t [] [xs,ys],record_passes ..,?_⟩
  simp [check,record]

theorem saved_row_matches_verified_fiber {f : File} {q : Nat} {t : Tape}
    {chunks : List (List Address)} {a : Pieces} {rs : List FiberRow}
    {addr : Address} {targets : List Nat} (ok : check f q t chunks a = true)
    (group : rs ∈ a.groups) (row : (addr,targets) ∈ rs) :
    targets = linksTo t addr.1 addr.2 := by
  rw [check_is_exact.mp ok] at group
  change rs ∈ chunks.map (fiberView t) at group
  obtain ⟨ds,_,rfl⟩ := List.mem_map.mp group
  obtain ⟨p,_,hp⟩ := List.mem_map.mp row
  obtain ⟨rfl,val⟩ := Prod.mk.inj hp
  exact val.symm

theorem checked_overlapping_groups_cannot_disagree {f : File} {q : Nat} {t : Tape}
    {chunks : List (List Address)} {a : Pieces} {rs ss : List FiberRow}
    {addr : Address} {v w : List Nat}
    (ok : check f q t chunks a = true) (gr : rs ∈ a.groups) (gs : ss ∈ a.groups)
    (row : (addr,v) ∈ rs) (other : (addr,w) ∈ ss) : v = w :=
  (saved_row_matches_verified_fiber ok gr row).trans
    (saved_row_matches_verified_fiber ok gs other).symm

theorem two_groups_are_not_accepted_as_one_flat_group (f : File) (q : Nat) (t : Tape)
    (xs ys : List Address) :
    check f q t [xs ++ ys] (record f q t [xs,ys]) = false := by
  simp [check,record]

/-- A packet can be transported only on the explicitly supplied addresses,
including negative evidence of an empty fiber. -/
theorem common_verified_piece_preserves_fiber {f : File} {q : Nat} {t u : Tape}
    {cs : List (List Address)} {a : Pieces} (ht : check f q t cs a = true)
    (hu : check f q u cs a = true) {ds : List Address} (group : ds ∈ cs)
    {p : Address} (covered : p ∈ ds) :
    linksTo t p.1 p.2 = linksTo u p.1 p.2 := by
  have a₁ := (decide_eq_true_eq.mp ht).2
  have a₂ := (decide_eq_true_eq.mp hu).2
  have groups : cs.map (fiberView t) = cs.map (fiberView u) := a₁.symm.trans a₂
  have d := List.map_eq_map_iff.mp groups ds group
  have e := List.map_eq_map_iff.mp d p covered
  exact (Prod.mk.inj e).2

theorem a_verified_original_piece_refers_to_written_links {f : File} {q : Nat} {c : Call}
    {t u : Tape} {cs : List (List Address)} {a : Pieces} (exactT : ExactTape f q c t)
    (ht : check f q t cs a = true) (hu : check f q u cs a = true)
    {ds : List Address} (group : ds ∈ cs) {p : Address} (covered : p ∈ ds) (x : Nat) :
    x ∈ linksTo u p.1 p.2 ↔ OriginalLink f ⟨p.1,p.2,x⟩ := by
  rw [←common_verified_piece_preserves_fiber ht hu group covered]
  exact every_fiber_has_exact_written_targets exactT _ _ _

end Composed593
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
