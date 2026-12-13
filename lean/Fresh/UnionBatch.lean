import Fresh.UnionInterval

/-! Compute the lower and upper rows once per atom for the whole group.
    One extra search per generalized parameter suffices for the relation
    between the two ports of the exported function. -/
namespace Fresh.Interval.UnionFlow
variable {α : Type} [DecidableEq α]

structure Rows (α : Type) where
  sets : List (α × Scan)

def Rows.read (t : Rows α) (a : α) (i : Nat) : Bool :=
  t.sets.any fun (b,r) => decide (a = b) && decide (i ∈ r.seen)

def gather (as : List α) (g : Components.Graph) (xs : List (Nat × α)) : Rows α :=
  ⟨as.map fun a => (a,walk g [] (sources xs a))⟩

theorem read_gather {as : List α} {a} (h : a ∈ as) (g xs i) :
    (gather as g xs).read a i = decide (i ∈ reach g (sources xs a)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Rows.read,gather,List.any_map,Function.comp_apply,List.any_eq_true,Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨fun ⟨_,_,rfl,x⟩ => x,fun x => ⟨_,h,rfl,x⟩⟩

structure Batch (α : Type) where
  positive : Rows α
  negative : Rows α
  links : List (Nat × Scan)

def batch (as : List α) (p : System α) (inputs : List Nat) : Batch α :=
  ⟨gather as p.edges p.seeds,gather as (reverse p.edges) p.bans,
    inputs.map fun i => (i,walk p.edges [] [i])⟩

def Batch.check (b : Batch α) (p : System α) :=
  p.bans.all fun (i,a) => !b.positive.read a i

def Batch.scheme (b : Batch α) (i j : Nat) : Scheme α :=
  ⟨fun a => b.positive.read a j,fun a => !b.negative.read a i,
    b.links.any fun (k,r) => decide (k = i) && decide (j ∈ r.seen)⟩

variable {as : List α}

theorem check_exact (all : ∀ a, a ∈ as) (p inputs) :
    (batch as p inputs).check p = valid p := by
  simp only [Batch.check,batch,valid,low,read_gather (all _)]

theorem scheme_exact (all : ∀ a, a ∈ as) (p inputs i j) (m : i ∈ inputs) :
    (batch as p inputs).scheme i j = project p i j := by
  simp only [Batch.scheme,batch,project,read_gather (all _)]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_map,Function.comp_apply,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨_,_,rfl,h⟩ => h,fun h => ⟨_,m,rfl,h⟩⟩

def pops {β} (xs : List (β × Scan)) := (xs.map fun p => p.2.pops).sum

def Batch.pops (b : Batch α) :=
  UnionFlow.pops b.positive.sets + UnionFlow.pops b.negative.sets + UnionFlow.pops b.links

theorem rows_bound (as : List α) (g xs) :
    pops (gather as g xs).sets ≤ as.length * (xs.length + g.length) := by
  induction as with
  | nil => simp [pops,gather]
  | cons a as ih =>
    have seed : (sources xs a).length ≤ xs.length := by
      rw [sources,List.length_map]; exact List.length_filter_le ..
    have h := linear g (sources xs a)
    simp only [gather,pops,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at ih ⊢
    omega

theorem cost (as : List α) (p : System α) (inputs) :
    (batch as p inputs).pops ≤
      as.length * (p.seeds.length + p.bans.length + 2 * p.edges.length) +
      inputs.length * (1 + p.edges.length) := by
  have links : pops (batch as p inputs).links ≤ inputs.length * (1 + p.edges.length) := by
    induction inputs with
    | nil => simp [pops,batch]
    | cons i is ih =>
      have h := linear p.edges [i]
      simp only [pops,batch,List.map_cons,List.sum_cons,List.length_cons,List.length_nil,
        Nat.succ_mul] at h ih ⊢
      omega
  apply Nat.add_le_add _ links
  have hi := rows_bound as (reverse p.edges) p.bans
  rw [show (reverse p.edges).length = p.edges.length by simp [reverse]] at hi
  rw [show p.seeds.length + p.bans.length + 2 * p.edges.length =
    (p.seeds.length + p.edges.length) + (p.bans.length + p.edges.length) by omega,Nat.mul_add]
  exact Nat.add_le_add (rows_bound ..) hi

end Fresh.Interval.UnionFlow
