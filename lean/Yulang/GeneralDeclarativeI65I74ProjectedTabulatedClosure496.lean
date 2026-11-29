import Yulang.GeneralDeclarativeI65I74ProjectedFiniteClosure496

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
namespace FiniteClosure496

def product (names : List Nat) : List (Nat × Nat) :=
  names.flatMap fun a => names.map fun b => (a,b)

def tabulate (names : List Nat) (g : Graph) : List (Nat × Nat) :=
  (product names).filter fun e => g e.1 e.2

def lookup (pairs : List (Nat × Nat)) : Graph :=
  fun a b => pairs.contains (a,b)

theorem mem_product (names : List Nat) (a b : Nat) :
    (a,b) ∈ product names ↔ a ∈ names ∧ b ∈ names := by
  simp only [product,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  exact ⟨by rintro ⟨_,x,_,y,rfl,rfl⟩; exact ⟨x,y⟩,
    fun ⟨x,y⟩ => ⟨a,x,b,y,rfl,rfl⟩⟩

theorem lookup_tabulate (names : List Nat) (g : Graph) (a b : Nat) :
    lookup (tabulate names g) a b = true ↔ a ∈ names ∧ b ∈ names ∧ g a b = true := by
  rw [lookup,List.contains_iff_mem,tabulate,List.mem_filter,mem_product]
  exact and_assoc

theorem lookup_tabulate_eq (names : List Nat) (g : Graph) (support : Contained g names) :
    lookup (tabulate names g) = g := by
  funext a b
  apply Bool.eq_iff_iff.mpr
  rw [lookup_tabulate]
  exact ⟨fun h => h.2.2,fun h => ⟨(support a b h).1,(support a b h).2,h⟩⟩

def closeTable (names : List Nat) : List Nat → List (Nat × Nat) → List (Nat × Nat)
  | [],seed => seed
  | k::ks,seed => tabulate names (via (lookup (closeTable names ks seed)) k)

theorem lookup_closeTable_eq (names pivots : List Nat) (seed : List (Nat × Nat))
    (within : Contained (lookup seed) names) :
    lookup (closeTable names pivots seed) = close pivots (lookup seed) := by
  induction pivots with
  | nil => rfl
  | cons k ks ih =>
    simp only [closeTable,close,ih]
    exact lookup_tabulate_eq _ _ (close_contained within (k::ks))

def run (names : List Nat) (g : Graph) : Graph :=
  let unique := names.eraseDups
  lookup (closeTable unique unique (tabulate unique g))

theorem run_eq {names : List Nat} {g : Graph} (support : Contained g names) :
    run names g = close names g := by
  have unique : Contained g names.eraseDups :=
    fun a b e => ⟨List.mem_eraseDups.mpr (support a b e).1,List.mem_eraseDups.mpr (support a b e).2⟩
  have seed := lookup_tabulate_eq names.eraseDups g unique
  have contained : Contained (lookup (tabulate names.eraseDups g)) names.eraseDups := by
    rw [seed]
    exact unique
  unfold run
  rw [lookup_closeTable_eq _ _ _ contained,seed]
  funext a b
  exact Bool.eq_iff_iff.mpr ((close_exact unique a b).trans (close_exact support a b).symm)

theorem run_exact {names : List Nat} {g : Graph} (support : Contained g names) (a b : Nat) :
    run names g a b = true ↔ Walk g a b := by
  rw [run_eq support]
  exact close_exact support a b

end FiniteClosure496
end Yulang.GeneralDeclarativeI65.I72.OpenTail414
