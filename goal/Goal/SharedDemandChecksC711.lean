import Goal.SharedDemandCertificate
import Goal.SharedRecordCertificate

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.SharedDemandChecksC711

open SharedGroundModel SharedDemandCertificate

def path {α : Type} (label : Nat) : Nat → Ty α .demand → Ty α .demand
  | 0,want => want
  | k+1,want => .record (.cons label (path label k want) .nil)

def towerProbe (depth label : Nat) (leaf : Ty (Fin (depth+1)) .demand) : Bool :=
  accepts (towerTable depth) (.param (Fin.last depth)) (path label depth leaf)

#guard towerProbe 72 0 .unit
#guard towerProbe 72 1 .unit
#guard !towerProbe 72 0 .bool
#guard !towerProbe 72 3 .unit

theorem tower_budget (n : Nat) :
    budget (towerTable n) (.param (Fin.last n)) (path 0 n .unit) = 17*n+7 := by
  have pathNodes (k : Nat) (leaf : Ty (Fin (n+1)) .demand) :
      GroundCheck.nodeCount (path 0 k leaf) = 3*k + GroundCheck.nodeCount leaf := by
    induction k with
    | zero => simp [path]
    | succ k ih => simp [path,GroundCheck.nodeCount,GroundCheck.fieldCount,ih]; omega
  unfold budget
  rw [tower_table_size,pathNodes]
  simp only [GroundCheck.nodeCount]
  omega

def aliases : Nat → (Σ n, Table (n+1))
  | 0 => ⟨0,towerTable 0⟩
  | k+1 =>
    match aliases k with
    | ⟨n,t⟩ => ⟨n+1,.extend t (fun _ => .param (Fin.last n))⟩

def aliasProbe (count : Nat) (wrong : Bool) : Bool :=
  match aliases count with
  | ⟨k,t⟩ => accepts t (.param (Fin.last k)) (if wrong then .bool else .unit)

#guard aliasProbe 64 false
#guard !aliasProbe 64 true

abbrev witness : Ty (Fin 0) .producer :=
  .record (.cons 7 .int (.cons 7 .bool .nil))
#guard accepts .empty witness (.record (.cons 7 .int (.cons 7 .bool .nil)))
#guard !accepts .empty witness (.record (.cons 7 .bool .nil))

#guard accepts .empty (.arrow .any .bool) (.arrow .int .bool)
#guard !accepts .empty (.arrow .int .bool) (.arrow .any .bool)
#guard accepts .empty (.union .never .int) (.inter .int .any)
#guard !accepts .empty (.union .bool .int) (.inter .int .any)

theorem path_subst {α : Type} (assignment : (q : Polarity) → α → Ty Empty q)
    (label depth : Nat) (leaf : Ty α .demand) :
    (path label depth leaf).subst assignment = path label depth (leaf.subst assignment) := by
  induction depth with
  | zero => rfl
  | succ k ih => simp [path,Ty.subst,RecordTy.subst,ih]

theorem tree_supplies_left_path (n : Nat) :
    Accepts CastTable.empty (DuplicationBudget.tree n) (path 0 n (.unit : Demand)) := by
  induction n with
  | zero => exact (GroundCheck.accepts_iff _ _).mp rfl
  | succ n ih =>
    let σ := DuplicationBudget.tree n
    change Accepts CastTable.empty (.record (.cons 0 σ (.cons 1 σ .nil)))
      (.record (.cons 0 (path 0 n (.unit : Demand)) .nil))
    apply (GroundDepth.record_iff _ _).mpr
    intro label requested h
    by_cases this : 0 = label
    · subst label
      simp [CastExtension.fieldAt] at h
      subst requested
      exact ⟨σ,rfl,ih⟩
    · simp [CastExtension.fieldAt,this] at h

theorem tower_positive_probe_semantic :
    Accepts CastTable.empty (expand (towerTable 72) .producer (Fin.last 72))
      ((path (α := Fin 73) 0 72 .unit).subst (expand (towerTable 72))) := by
  rw [tower_table_producer,path_subst]
  exact tree_supplies_left_path 72

#print axioms tower_budget
#print axioms tower_positive_probe_semantic

end Yulang.Goal.SharedDemandChecksC711
