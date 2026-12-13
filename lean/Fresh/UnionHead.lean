import Fresh.UnionReturnProgram

/-! Propagate the outer result constructor before numbering its
    parameter columns. No evidence is the least head (bottom). Crossing
    a recursive cycle does not introduce evidence. -/
namespace Fresh.Interval.UnionFlow.Returns.Heads
open Fresh.Mono (Index)

abbrev Job := Nat × Kind
abbrev Env := Nat → Option Kind
abbrev Marks := Index Kind
abbrev Links := Index (List Nat)

structure Problem where
  seeds : List Job := []
  edges : Components.Graph := []

def Below (x y : Env) := ∀ i k, x i = some k → y i = some k

def Contains (s : Env) (todo : List Job) :=
  ∀ p ∈ todo, s p.1 = some p.2

def Closed (g : Components.Graph) (s : Env) :=
  ∀ i j, (i,j) ∈ g → ∀ k, s i = some k → s j = some k

def Problem.Model (p : Problem) (s : Env) := Contains s p.seeds ∧ Closed p.edges s

def Least (P : Env → Prop) (s : Env) := P s ∧ ∀ t, P t → Below s t

theorem unique {P : Env → Prop} {s t} (a : Least P s) (b : Least P t) : s = t := by
  have ab := a.2 _ b.1
  have ba := b.2 _ a.1
  funext i
  cases h : s i with
  | some k => exact (ab i k h).symm
  | none =>
    cases e : t i with
    | none => rfl
    | some k => exact h.symm.trans (ba i k e)

def row (t : Links) (i : Nat) := (t.read i).getD []

def build : Components.Graph → Links
  | [] => .empty
  | (i,j)::xs =>
    let rest := build xs
    rest.write i (j :: row rest i)

theorem row_eq (g i) : row (build g) i = UnionFlow.next g i := by
  induction g with
  | nil => rfl
  | cons e g ih =>
    obtain ⟨a,b⟩ := e
    by_cases h : a = i
    · subst a
      rw [build,row,Index.read_write,ite_eq_left rfl]
      simpa only [Option.getD_some,ih] using
        (show b :: UnionFlow.next g i = UnionFlow.next ((i,b)::g) i by simp [UnionFlow.next])
    · simp only [build,row,Index.read_write,ite_eq_right (Ne.symm h)]
      simpa [UnionFlow.next,h,row] using ih

/-- Residual edges are used by the termination and cost proofs only. -/
def unspent (g : Components.Graph) (t : Marks) := g.filter fun e => (t.read e.1).isNone

def push (xs : List Nat) (k : Kind) := xs.map fun x => (x,k)

theorem spend {t : Marks} {i : Nat} (h : t.read i = none)
    (g : Components.Graph) (k) (w : Nat → Nat) :
    ((unspent g (t.write i k)).map fun e => w e.2).sum +
      ((UnionFlow.next g i).map w).sum = ((unspent g t).map fun e => w e.2).sum := by
  induction g with
  | nil => rfl
  | cons e g ih =>
    obtain ⟨a,b⟩ := e
    by_cases eq : a = i
    · subst a
      simp [unspent,UnionFlow.next,h] at ih ⊢
      omega
    · cases val : t.read a <;>
        simp [unspent,UnionFlow.next,eq,val] at ih ⊢ <;> omega

theorem spend_count {t : Marks} {i : Nat} (h : t.read i = none)
    (g : Components.Graph) (k) :
    (unspent g (t.write i k)).length + (UnionFlow.next g i).length =
      (unspent g t).length := by
  have count {α : Type} (xs : List α) : (xs.map fun _ => 1).sum = xs.length := by
    induction xs <;> simp [*,Nat.add_comm]
  simpa only [count] using spend h g k (fun _ => 1)

structure Report where
  marks : Option Marks
  pops : Nat
  probes : Nat

def Report.charge (r : Report) (n : Nat) : Report := ⟨r.marks,r.pops+1,r.probes+n⟩

/-- Every pop reads the mark. Only the first visit reads the outgoing
    list and writes a mark. A disagreement stops the whole scan. -/
def scan (g : Components.Graph) (links : Links) (indexed : ∀ i, row links i = UnionFlow.next g i)
    (t : Marks) : List Job → Report
  | [] => ⟨some t,0,0⟩
  | (i,k) :: more =>
    let seen := t.readMetered i
    match _h : seen.1 with
    | some l =>
      if k = l then (scan g links indexed t more).charge seen.2
      else ⟨none,1,seen.2⟩
    | none =>
      let r := links.readMetered i
      let rest := push (r.1.getD []) k ++ more
      let w := t.writeMetered i k
      (scan g links indexed w.1 rest).charge (seen.2 + r.2 + w.2)
termination_by todo => todo.length + (unspent g t).length
decreasing_by
  · simp
  · have spend' := spend_count (t := t) (i := i)
      (by simpa only [seen,Index.readMetered_fst] using _h) g k
    unfold row at indexed
    simp only [List.length_append,push,List.length_map,List.length_cons,
      Index.readMetered_fst,Index.writeMetered_fst,indexed]
    omega

def Problem.solve (p : Problem) : Report :=
  scan p.edges (build p.edges) (row_eq p.edges) .empty p.seeds

end Fresh.Interval.UnionFlow.Returns.Heads
