import Fresh.EffectOpenVariant

/-! Open effect rows retain parameter terms, including the arguments
    of late occurrences. Dispatch and subtraction see only the marked
    operation. The erased row belongs to the Branch interpreter. -/
namespace Fresh.Effect.Branch.Open
variable {n : Nat}

structure Entry (n : Nat) where
  mark : Mark n
  args : List Interval.Named.Term := []

abbrev Requests (n : Nat) := Nat → List (Entry n)

structure Assignment (n : Nat) where
  vals : Values
  rows : Requests n

inductive Eff (n : Nat) where
  | fixed (xs : List (Entry n))
  | var (i : Nat)
  | plus (l r : Eff n)
  | without (marks : Events n) (r : Eff n)

namespace Eff

def read (ε : Requests n) : Eff n → List (Entry n)
  | .fixed xs => xs
  | .var i => ε i
  | .plus l r => l.read ε ++ r.read ε
  | .without ms r => (r.read ε).filter fun e => decide (e.mark ∉ ms)

def erase (ε : Requests n) (r : Eff n) : Events n := (r.read ε).map Entry.mark

def removed (z : Zone n) (ops : Ops n) : Events n :=
  (ops.filter Operation.total).map fun a => origin z a.key

theorem removed_exact (z : Zone n) (ops o) :
    o ∈ removed z ops ↔ Ops.removes ops z o = true := by
  simp only [removed,List.mem_map,List.mem_filter,Ops.removes,List.any_eq_true,
    Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨a,⟨m,h⟩,e⟩ => ⟨a,m,e.symm,h⟩,fun ⟨a,m,e,h⟩ => ⟨a,⟨m,h⟩,e.symm⟩⟩

def rest (z : Zone n) (ops : Ops n) (r : Eff n) :=
  Eff.without (removed z ops) r

theorem rest_exact (ε : Requests n) (z ops r e) :
    e ∈ (rest z ops r).read ε ↔ e ∈ r.read ε ∧ Ops.removes ops z e.mark = false := by
  simp [rest,read,removed_exact]

theorem erase_plus (ε : Requests n) (l r) :
    erase ε (.plus l r) = erase ε l ++ erase ε r := by
  simp [erase,read]

theorem erase_rest (ε : Requests n) (z ops r) :
    erase ε (rest z ops r) = Ops.residual ops z (erase ε r) := by
  simp only [erase,rest,read,Ops.residual,List.filter_map]
  apply congrArg (List.map Entry.mark)
  apply congrArg (fun p => List.filter p (r.read ε))
  funext e
  simp [removed_exact]

end Eff

structure Result (n : Nat) where
  vals : Ty
  row : Eff n

namespace Result
def read (a : Assignment n) (s : Result n) : Summary n := ⟨s.vals.read a.vals,s.row.erase a.rows⟩
def empty : Result n := ⟨.fixed [],.fixed []⟩
def merge (s t : Result n) : Result n := ⟨.plus s.vals t.vals,.plus s.row t.row⟩
def keep (s t : Result n) : Result n := ⟨t.vals,.plus s.row t.row⟩

theorem read_merge (a : Assignment n) (s t) :
    read a (merge s t) = (read a s).merge (read a t) := by
  simp [read,merge,Summary.merge,Ty.read,Eff.erase_plus]

theorem read_keep (a : Assignment n) (s t) :
    read a (keep s t) = (read a s).keep (read a t) := by
  simp [read,keep,Summary.keep,Eff.erase_plus]

end Result
end Fresh.Effect.Branch.Open
