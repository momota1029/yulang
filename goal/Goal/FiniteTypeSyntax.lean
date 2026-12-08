import Goal.FiniteNames

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.FiniteTypeSyntax

open TypeRelabel GroundCheck

def cross {α β γ : Type} (f : α → β → γ) (l : List α) (r : List β) : List γ :=
  l.flatMap fun x => r.map (f x)

theorem cross_mem {α β γ : Type} (f : α → β → γ)
    {xs : List α} {ys : List β} {x : α} {y : β} (sx : x ∈ xs) (sy : y ∈ ys) :
    f x y ∈ cross f xs ys :=
  List.mem_flatMap.mpr ⟨x,sx,List.mem_map.mpr ⟨y,sy,rfl⟩⟩

def atoms (K : Nat) (p : Polarity) : List (Ty Empty p) :=
  [.any,.never,.int,.bool,.unit] ++ (List.range K).map Ty.nominal

mutual
  /-- Enumerate finite pure syntax by exact node count. All recursive
  branches split the remaining node budget, including record spines. -/
  def types (K : Nat) : (size : Nat) → (p : Polarity) → List (Ty Empty p)
    | 0,_ => []
    | n+1,p =>
      (if n=0 then atoms K p else []) ++
      (rows K n p).map Ty.record ++
      (List.finRange (n+1)).flatMap (fun i =>
        cross Ty.arrow (types K i.val p.flip) (types K (n-i.val) p)) ++
      match p with
      | .producer => (List.finRange (n+1)).flatMap fun i =>
          cross Ty.union (types K i.val .producer) (types K (n-i.val) .producer)
      | .demand => (List.finRange (n+1)).flatMap fun i =>
          cross Ty.inter (types K i.val .demand) (types K (n-i.val) .demand)
  termination_by size _ => size
  decreasing_by all_goals first | omega | (have h := i.isLt; omega)

  def rows (K : Nat) : (size : Nat) → (p : Polarity) → List (RecordTy Empty p)
    | 0,_ => []
    | n+1,p =>
      (if n=0 then [.nil] else []) ++
      (List.range K).flatMap fun label =>
        (List.finRange (n+1)).flatMap fun i =>
          cross (RecordTy.cons label) (types K i.val p) (rows K (n-i.val) p)
  termination_by size _ => size
  decreasing_by all_goals first | omega | (have h := i.isLt; omega)
end

private theorem member_atom (K : Nat) {p : Polarity} {t : Ty Empty p}
    (h : t ∈ atoms K p) : t ∈ types K 1 p := by
  rw [types.eq_def]
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  simpa using h

private theorem member_pair {α β γ : Type} {l : Nat → List α} {r : Nat → List β}
    (f : α → β → γ) (i j : Nat) {x : α} {y : β} (sx : x ∈ l i) (sy : y ∈ r j) :
    f x y ∈ (List.finRange (i+j+1)).flatMap (fun k => cross f (l k.val) (r (i+j-k.val))) := by
  refine List.mem_flatMap.mpr ⟨⟨i,by omega⟩,by simp,?_⟩
  have same : i+j-i=j := by omega
  change f x y ∈ cross f (l i) (r (i+j-i))
  rw [same]
  exact cross_mem f sx sy

private def Fits (K : Nat) (used : List Nat) : Prop := ∀ k ∈ used, k<K

private theorem Fits.left {K : Nat} {xs ys : List Nat} (h : Fits K (xs++ys)) : Fits K xs :=
  fun k used => h k (List.mem_append_left _ used)

private theorem Fits.right {K : Nat} {xs ys : List Nat} (h : Fits K (xs++ys)) : Fits K ys :=
  fun k used => h k (List.mem_append_right _ used)

/-- Every ground type over the fixed finite alphabet is generated at its
exact node count, in either polarity. No assignment shape is assumed. -/
theorem syntax_complete (K : Nat) {p : Polarity} (t : Ty Empty p) :
    Fits K (names t) → t ∈ types K (nodeCount t) p := by
  apply Ty.rec
    (motive_1 := fun p t => Fits K (names t) → t ∈ types K (nodeCount t) p)
    (motive_2 := fun p fs => Fits K (rowNames fs) → fs ∈ rows K (fieldCount fs) p) (t := t)
  case param => intro _ x; exact nomatch x
  case int | bool | unit | never | any =>
    intro p _
    apply member_atom
    simp [atoms]
  case nominal =>
    intro q f bound
    have inside := bound f List.mem_cons_self
    apply member_atom
    exact List.mem_append_right _ (List.mem_map.mpr ⟨f,List.mem_range.mpr inside,rfl⟩)
  case arrow =>
    intro q a b left right fits
    have lh := left fits.left
    have rh := right fits.right
    change Ty.arrow a b ∈ types K (1+nodeCount a+nodeCount b) q
    rw [show 1+nodeCount a+nodeCount b = (nodeCount a+nodeCount b)+1 by omega,types.eq_def]
    apply List.mem_append_left
    exact List.mem_append_right _ (member_pair (l := fun i => types K i q.flip) (r := fun i => types K i q)
      Ty.arrow (nodeCount a) (nodeCount b) lh rh)
  case union =>
    intro a b left right fits
    have lh := left fits.left
    have rh := right fits.right
    change Ty.union a b ∈ types K (1+nodeCount a+nodeCount b) .producer
    rw [show 1+nodeCount a+nodeCount b = (nodeCount a+nodeCount b)+1 by omega,types.eq_def]
    exact List.mem_append_right _ (member_pair (l := fun i => types K i .producer) (r := fun i => types K i .producer)
      Ty.union (nodeCount a) (nodeCount b) lh rh)
  case inter =>
    intro a b left right fits
    have lh := left fits.left
    have rh := right fits.right
    change Ty.inter a b ∈ types K (1+nodeCount a+nodeCount b) .demand
    rw [show 1+nodeCount a+nodeCount b = (nodeCount a+nodeCount b)+1 by omega,types.eq_def]
    exact List.mem_append_right _ (member_pair (l := fun i => types K i .demand) (r := fun i => types K i .demand)
      Ty.inter (nodeCount a) (nodeCount b) lh rh)
  case record =>
    intro q fs ih fits
    have picked := ih fits
    change Ty.record fs ∈ types K (1+fieldCount fs) q
    rw [Nat.add_comm 1,types.eq_def]
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_append_right _ (List.mem_map.mpr ⟨fs,picked,rfl⟩)
  case nil =>
    intro q _
    change RecordTy.nil ∈ rows K 1 q
    rw [rows]
    exact List.mem_append_left _ (by simp)
  case cons =>
    intro q label t rest val tail fits
    have labelFit := fits label List.mem_cons_self
    have pairs : Fits K (names t++rowNames rest) :=
      fun k h => fits k (List.mem_cons_of_mem _ h)
    have lh := val pairs.left
    have rh := tail pairs.right
    change RecordTy.cons label t rest ∈ rows K (1+nodeCount t+fieldCount rest) q
    rw [show 1+nodeCount t+fieldCount rest = (nodeCount t+fieldCount rest)+1 by omega,rows]
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨label,List.mem_range.mpr labelFit,member_pair (l := fun i => types K i q) (r := fun i => rows K i q)
        (RecordTy.cons label) (nodeCount t) (fieldCount rest) lh rh⟩)

def boundedTypes (K cap : Nat) (p : Polarity) : List (Ty Empty p) :=
  ((List.range (cap+1)).flatMap (fun size => types K size p)).filter
    fun t => decide (nodeCount t ≤ cap) && (names t).all (fun k => decide (k<K))

theorem bounded_types_exact (K cap : Nat) {p : Polarity} (t : Ty Empty p) :
    t ∈ boundedTypes K cap p ↔ nodeCount t ≤ cap ∧ ∀ k ∈ names t, k<K := by
  unfold boundedTypes
  rw [List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · intro h
    exact ⟨h.2.1,fun k hk => of_decide_eq_true (h.2.2 k hk)⟩
  · rintro ⟨small,valid⟩
    exact ⟨List.mem_flatMap.mpr ⟨nodeCount t,List.mem_range.mpr (by omega),syntax_complete K t valid⟩,
      small,fun k hk => decide_eq_true (valid k hk)⟩

#print axioms syntax_complete
#print axioms bounded_types_exact
end Yulang.Goal.FiniteTypeSyntax
