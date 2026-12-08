import Yulang.I145OperationIdentityControlC697

/-! The lexical cut invariant for public type/row constructors. Renamings
and substitutions are audited on both projections of a computation. -/
namespace Yulang.I145.C698.Alloc

open Core.PresenceGeneration
open Yulang.I145.C697.Emitter
open Yulang.I145.C696.Readback (rowSlots typeSlots codeSlots)

def Below (cut : Nat) : Name n → Prop
  | .parameter (.localSlot i) => i < cut
  | _ => True

def Within (cut : Nat) (ls : List (Name n)) : Prop := ∀ k ∈ ls, Below cut k
abbrev WT (c : Nat) (t : Ty n) := Within c (typeSlots t)
abbrev WR (c : Nat) (r : Row n) := Within c (rowSlots r)
abbrev WC (c : Nat) (d : Code n) := WT c d.ty ∧ WR c d.row

theorem each_name {a b : Nat} (le : a ≤ b) {k : Name n} (ok : Below a k) : Below b k := by
  cases k with
  | operation _ => trivial
  | parameter c =>
    cases c with
    | center _ => trivial
    | localSlot i => exact Nat.lt_of_lt_of_le ok le

theorem each_rel {a b : Nat} (le : a ≤ b) {xs : List (Name n)} (ok : Within a xs) : Within b xs :=
  fun x h => each_name le (ok x h)

@[simp] theorem names_nil (cut : Nat) : Within (n := n) cut [] := by
  intro _ impossible
  cases impossible

@[simp] theorem names_single (cut : Nat) (k : Name n) : Within cut [k] ↔ Below cut k := by
  simp [Within]

@[simp] theorem names_append (cut : Nat) (a b : List (Name n)) :
    Within cut (a++b) ↔ Within cut a ∧ Within cut b := by
  simp only [Within,List.forall_mem_append]

theorem within_subset {cut : Nat} {a b : List (Name n)}
    (included : ∀ k ∈ a, k ∈ b) (known : Within cut b) : Within cut a :=
  fun k mem => known k (included k mem)

theorem row_rename_names (d : RowTerm α) (f : α → β) :
    rowSlots (d.rename f) = (rowSlots d).map f := by
  induction d <;> simp_all [RowTerm.rename,rowSlots,List.map_append]

theorem ty_rename_names (d : TyTerm α) (f : α → β) :
    typeSlots (d.rename f) = (typeSlots d).map f := by
  induction d <;> simp_all [TyTerm.rename,typeSlots,row_rename_names,List.map_append]

theorem row_subst_names (d : RowTerm α) (f : α → CompTerm β) (x : β)
    (held : x ∈ rowSlots (d.subst f)) :
    ∃ k ∈ rowSlots d, x ∈ rowSlots (f k).row := by
  induction d with
  | empty => cases held
  | var a => exact ⟨a,List.mem_cons_self,held⟩
  | join a b ha hb =>
    simp only [RowTerm.subst,rowSlots,List.mem_append] at held ⊢
    rcases held with left | right
    · obtain ⟨k,m,h⟩ := ha left
      exact ⟨k,.inl m,h⟩
    · obtain ⟨k,m,h⟩ := hb right
      exact ⟨k,.inr m,h⟩

theorem ty_subst_names (d : TyTerm α) (f : α → CompTerm β) (x : β)
    (held : x ∈ typeSlots (d.subst f)) :
    ∃ k ∈ typeSlots d, x ∈ codeSlots (f k) := by
  induction d <;> simp only [TyTerm.subst,typeSlots,List.mem_append] at held ⊢
  case var a => exact ⟨a,List.mem_cons_self,List.mem_append_left _ held⟩
  case arrow a ar b br ha hb =>
    rcases held with ((m | m) | m) | m
    · obtain ⟨k,h1,h2⟩ := ha m
      exact ⟨k,.inl (.inl (.inl h1)),h2⟩
    · obtain ⟨k,h1,h2⟩ := row_subst_names ar f x m
      exact ⟨k,.inl (.inl (.inr h1)),List.mem_append_right _ h2⟩
    · obtain ⟨k,h1,h2⟩ := hb m
      exact ⟨k,.inl (.inr h1),h2⟩
    · obtain ⟨k,h1,h2⟩ := row_subst_names br f x m
      exact ⟨k,.inr h1,List.mem_append_right _ h2⟩
  all_goals first
    | solve | cases held
    | solve_by_elim
    | rename_i a b ha hb
      rcases held with m | m
      · obtain ⟨k,mem,d⟩ := ha m
        exact ⟨k,.inl mem,d⟩
      · obtain ⟨k,mem,d⟩ := hb m
        exact ⟨k,.inr mem,d⟩

theorem code_bound_subst {cut : Nat} (d : Code n) (f : Name n → Code n)
    (base : WC cut d) (each : ∀ k, Below cut k → WC cut (f k)) :
    WC cut (d.subst f) := by
  constructor
  · intro x h
    obtain ⟨k,mem,all⟩ := ty_subst_names d.ty f x h
    rcases List.mem_append.mp all with l | r
    · exact (each k (base.1 k mem)).1 x l
    · exact (each k (base.1 k mem)).2 x r
  · intro x h
    obtain ⟨k,mem,all⟩ := row_subst_names d.row f x h
    exact (each k (base.2 k mem)).2 x all

theorem code_mono {a b : Nat} (le : a ≤ b) {d : Code n} (keep : WC a d) : WC b d :=
  ⟨each_rel le keep.1,each_rel le keep.2⟩

theorem arrow_bounds {k : Nat} {a b : Code n} (ha : WC k a) (hb : WC k b) :
    WT k (CompTerm.arrow a b) := by
  unfold CompTerm.arrow WT
  simp only [typeSlots,names_append]
  exact ⟨⟨⟨ha.1,ha.2⟩,hb.1⟩,hb.2⟩

theorem varBounds {k : Nat} {j : Name n} (hx : Below k j) : WC k (CompTerm.var j) :=
  ⟨(names_single k _).mpr hx,(names_single k _).mpr hx⟩

theorem pureBounds {k : Nat} {d : Ty n} (h : WT k d) : WC k (CompTerm.pure d) :=
  ⟨h,names_nil k⟩

theorem selectBounds {k : Nat} (stop : Name n) (s : Code n)
    (bounds : WC k s) (j : Name n) (h : Below k j) : WC k (select stop s j) := by
  unfold select
  split
  · exact bounds
  · exact varBounds h

theorem joinBounds {cut : Nat} {a b : Row n} (va : WR cut a) (vb : WR cut b) :
    WR cut (join a b) := by
  cases a <;> cases b <;> first
    | exact va
    | exact vb
    | simp only [join]; split <;> first | exact va | exact (names_append _ _ _).mpr ⟨va,vb⟩

theorem mergeBounds {cut : Nat} {a b : Ty n} (va : WT cut a) (vb : WT cut b) :
    WT cut (merge a b) := by
  unfold merge
  split
  · exact va
  · exact (names_append _ _ _).mpr ⟨va,vb⟩

theorem meetBounds {cut : Nat} {a b : Ty n} (va : WT cut a) (vb : WT cut b) :
    WT cut (meet a b) := by
  cases a <;> cases b <;> first
    | exact va
    | exact vb
    | simp only [meet]; split <;> first | exact va | exact (names_append _ _ _).mpr ⟨va,vb⟩

end Yulang.I145.C698.Alloc
