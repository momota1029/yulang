import RootOrdinal666

namespace Dots.I137.C666.RootOrdinal

inductive RootChild where
 | token | node (marked : Bool)
 deriving DecidableEq, Repr

def isNode : RootChild → Bool
  | .token => false
  | .node _ => true

abbrev Hit := Nat × Nat

/-- The marker flag is an observation about an already parsed direct node.
This model intentionally does not infer it from source text or claim parser
conformance. Enumerate raw child and node-only rank before filtering. -/
def hitsFrom (raw rank : Nat) : List RootChild → List Hit
  | [] => []
  | .token :: tail => hitsFrom (raw+1) rank tail
  | .node false :: tail => hitsFrom (raw+1) (rank+1) tail
  | .node true :: tail => (raw,rank) :: hitsFrom (raw+1) (rank+1) tail

def hits (xs : List RootChild) : List Hit := hitsFrom 0 0 xs

def select (xs : List RootChild) : Option Hit :=
  match hits xs with
  | [hit] => some hit
  | _ => none

def Marked (xs : List RootChild) (raw : Nat) : Prop :=
  xs[raw]? = some (.node true)

theorem raw_rank_suffix (b : Bool) (tail : List Bool) (r k : Nat) :
    rawToNode (b::tail) (r+1) = some (k + if b then 1 else 0) ↔
    rawToNode tail r = some k := by
  cases b <;> cases h : rawToNode tail r <;> simp [rawToNode,h]

theorem hit_lower_bounds (xs : List RootChild) (a b i j : Nat)
    (h : (i,j) ∈ hitsFrom a b xs) : a ≤ i ∧ b ≤ j := by
  induction xs generalizing a b with
  | nil => simp [hitsFrom] at h
  | cons z zs ih =>
    cases z with
    | token =>
      have f := ih (a+1) b h
      exact ⟨Nat.le_trans (Nat.le_succ _) f.1,f.2⟩
    | node f =>
      cases f with
      | false =>
        have f := ih (a+1) (b+1) h
        exact ⟨Nat.le_trans (Nat.le_succ _) f.1,Nat.le_trans (Nat.le_succ _) f.2⟩
      | true =>
        simp only [hitsFrom,List.mem_cons,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩|tail
        · exact ⟨Nat.le_refl _,Nat.le_refl _⟩
        · have f := ih (a+1) (b+1) tail
          exact ⟨Nat.le_trans (Nat.le_succ _) f.1,Nat.le_trans (Nat.le_succ _) f.2⟩

theorem hits_from_exact (xs : List RootChild) (rawBase rankBase r k : Nat) :
    (rawBase+r,rankBase+k) ∈ hitsFrom rawBase rankBase xs ↔
      Marked xs r ∧ rawToNode (xs.map isNode) r = some k := by
  induction xs generalizing rawBase rankBase r k with
  | nil => simp [hitsFrom,Marked]
  | cons x xs ih =>
    cases x with
    | token =>
      cases r with
      | zero =>
        apply iff_of_false
        · intro h
          have lower := (hit_lower_bounds xs (rawBase+1) rankBase rawBase (rankBase+k) h).1
          omega
        · simp [Marked]
      | succ r =>
        have e : rawBase+(r+1) = rawBase+1+r := by omega
        rw [e,hitsFrom,ih]
        simp [Marked,isNode,rawToNode]
    | node f =>
      have shifted (r k : Nat) :
          (rawBase+(r+1),rankBase+(k+1)) ∈ hitsFrom (rawBase+1) (rankBase+1) xs ↔
            Marked xs r ∧ rawToNode (xs.map isNode) r = some k := by
        have e : rawBase+(r+1) = rawBase+1+r := by omega
        have d : rankBase+(k+1) = rankBase+1+k := by omega
        rw [e,d,ih]
      have noLeft (k : Nat) : (rawBase,rankBase+k) ∉ hitsFrom (rawBase+1) (rankBase+1) xs := by
        intro h
        have lower := (hit_lower_bounds xs (rawBase+1) (rankBase+1) rawBase (rankBase+k) h).1
        omega
      have noRight (r : Nat) : (rawBase+r,rankBase) ∉ hitsFrom (rawBase+1) (rankBase+1) xs := by
        intro h
        have lower := (hit_lower_bounds xs (rawBase+1) (rankBase+1) (rawBase+r) rankBase h).2
        omega
      have both : (rawBase,rankBase) ∉ hitsFrom (rawBase+1) (rankBase+1) xs := by
        simpa using noLeft 0
      cases f <;> cases r <;> cases k <;>
        simp_all [hitsFrom,Marked,isNode,rawToNode]

theorem hits_are_exact (xs : List RootChild) (r k : Nat) :
    (r,k) ∈ hits xs ↔ Marked xs r ∧ rawToNode (xs.map isNode) r = some k := by
  simpa [hits] using hits_from_exact xs 0 0 r k

theorem hits_nodup (xs : List RootChild) (a b : Nat) : (hitsFrom a b xs).Nodup := by
  induction xs generalizing a b with
  | nil => simp [hitsFrom]
  | cons z zs ih =>
    cases z with
    | token => exact ih (a+1) b
    | node f =>
      cases f with
      | false => exact ih (a+1) (b+1)
      | true =>
        apply List.nodup_cons.mpr
        refine ⟨?_,ih (a+1) (b+1)⟩
        intro h
        have imp := (hit_lower_bounds zs (a+1) (b+1) a b h).1
        omega

theorem unique_selection (xs : List RootChild) (r k : Nat) :
    select xs = some (r,k) ↔
      (Marked xs r ∧ rawToNode (xs.map isNode) r = some k) ∧
      ∀ x y, Marked xs x → rawToNode (xs.map isNode) x = some y → (x,y) = (r,k) := by
  let one : Hit := (r,k)
  have exactSet :
      ((Marked xs r ∧ rawToNode (xs.map isNode) r = some k) ∧
        ∀ x y, Marked xs x → rawToNode (xs.map isNode) x = some y → (x,y) = (r,k)) ↔
      one ∈ hits xs ∧ ∀ x ∈ hits xs, x = one := by
    constructor
    · rintro ⟨h,uniq⟩
      refine ⟨(hits_are_exact _ _ _).mpr h,?_⟩
      rintro ⟨x,y⟩ got
      obtain ⟨hx,hy⟩ := (hits_are_exact _ _ _).mp got
      exact uniq x y hx hy
    · rintro ⟨h,uniq⟩
      exact ⟨(hits_are_exact _ _ _).mp h,
        fun x y hx hy => uniq (x,y) ((hits_are_exact _ _ _).mpr ⟨hx,hy⟩)⟩
  rw [exactSet]
  have nd : (hits xs).Nodup := hits_nodup xs 0 0
  cases h : hits xs with
  | nil => simp [select,h]
  | cons a as =>
    cases as with
    | nil => simp [select,h,one,eq_comm]
    | cons b bs =>
      constructor
      · simp [select,h]
      · rintro ⟨_,u⟩
        have ea := u a (by simp)
        have eb := u b (by simp)
        have ab : a = b := ea.trans eb.symm
        rw [h,List.nodup_cons] at nd
        exfalso
        apply nd.1
        simp [ab]

theorem marked_has_rank (xs : List RootChild) (r : Nat) (h : Marked xs r) :
    rawToNode (xs.map isNode) r = some (nodeCount ((xs.map isNode).take r)) := by
  apply (raw_tag_and_prefix_count _ _ _).mpr
  constructor
  · rw [List.getElem?_map]
    simp [Marked] at h
    simp [h,isNode]
  · rfl

theorem selection_exact_unique_mark (xs : List RootChild) (r k : Nat) :
    select xs = some (r,k) ↔ Marked xs r ∧ (∀ other, Marked xs other → other = r) ∧
      k = nodeCount ((xs.map isNode).take r) := by
  rw [unique_selection]
  constructor
  · rintro ⟨⟨hr,hk⟩,uniq⟩
    refine ⟨hr,?_,((raw_tag_and_prefix_count _ _ _).mp hk).2⟩
    intro other ht
    exact congrArg Prod.fst (uniq other _ ht (marked_has_rank xs other ht))
  · rintro ⟨hr,uniq,rfl⟩
    refine ⟨⟨hr,marked_has_rank xs r hr⟩,?_⟩
    intro x y hx hy
    have eq := uniq x hx
    subst x
    have rank := ((raw_tag_and_prefix_count _ _ _).mp hy).2
    rw [rank]

#print axioms raw_rank_suffix
#print axioms hit_lower_bounds
#print axioms hits_from_exact
#print axioms hits_are_exact
#print axioms hits_nodup
#print axioms unique_selection
#print axioms marked_has_rank
#print axioms selection_exact_unique_mark

end Dots.I137.C666.RootOrdinal
