import Fresh.ScriptListFlow

/-! Check an exported unary constraint graph, including its back edges.
    Ports and operation keys come from a single invocation of the source
    compiler. Their allocation and the order of the edges are immaterial.
    There is one computation argument and no independent effect source. -/
namespace Fresh.Effect.ScriptRows.CollectorCheck
variable {n : Nat} {α : Type}

abbrev Pair := Nat × Nat
def key (k : Pair) : Key := ⟨k.1,k.2⟩

structure Report where
  action : Nat
  result : Nat
  rows : List (Nat × Nat × List Pair)
  input : Nat
  item : Nat
  values : Components.Graph
  allowed : List Nat
  excluded : List Pair

namespace Report
variable (r : Report)

def graph : Filtered :=
  ⟨[(r.action,.formal 0)],r.rows.map fun (i,j,ks) => ⟨i,j,ks.map key⟩⟩

def mask := Permission.only r.allowed

def removed := r.excluded.map key

def agrees (a b : List Key) :=
  (a.all fun k => decide (k ∈ b)) && (b.all fun k => decide (k ∈ a))

theorem agrees_iff (a b : List Key) : agrees a b = true ↔ ∀ k, k ∈ a ↔ k ∈ b := by
  simp only [agrees,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun h k => ⟨h.1 k,h.2 k⟩,fun h => ⟨fun k => (h k).mp,fun k => (h k).mpr⟩⟩

def check :=
  decide (r.item ∈ Components.reachable r.values r.input) &&
  decide (r.result ∈ r.graph.routes (.formal 0) r.action) &&
  agrees r.removed (r.graph.removed r.mask r.action r.result)

/-- Check the projected row against all solutions of the actual
    inclusion graph. Only unprotected occurrences can be excluded. -/
def printed (input : Row n) : Row n :=
  fun x => input x ∧ ∀ k ∈ r.removed, x ≠ raw k

def forced (input : Row n) : Row n := fun x =>
  ∀ m, r.graph.Admissible (fun _ => r.mask) (fun _ => input) m →
    ∃ y, m r.result y ∧ release y = x

theorem rows_exact (ok : r.check = true) (input : Row n) :
    r.forced input = r.printed input := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,agrees_iff] at ok
  funext x
  apply propext
  unfold forced
  rw [← Filtered.summary_exact]
  have seed : r.graph.seeds = [(r.action,.formal 0)] := rfl
  simp only [Filtered.summary,seed,List.filter_cons,ok.1.2,decide_true,ite_true,
    List.filter_nil,List.map_cons,List.map_nil,List.mem_singleton,exists_eq_left,
    printed,ok.2]

def elements (P Q : α → Prop) :=
  ∃ v : Nat → α → Prop, (∀ x, P x → v r.input x) ∧
    (∀ i j, (i,j) ∈ r.values → ∀ x, v i x → v j x) ∧ (∀ x, v r.item x → Q x)

theorem elements_exact (ok : r.check = true) (P Q : α → Prop) :
    r.elements P Q ↔ ∀ x, P x → Q x := by
  have path := (Components.reach_exact ..).mp
    (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1)
  constructor
  · rintro ⟨v,lo,flow,hi⟩ x hx
    have go {i} (p : Components.Path r.values r.input i) : v i x := by
      induction p with
      | refl => exact lo x hx
      | next _ e ih => exact flow _ _ e _ ih
    exact hi x (go path)
  · exact fun h => ⟨fun _ => P,fun _ => id,fun _ _ _ _ => id,h⟩

def checksCollector (s : Collect.Ops) :=
  r.check && decide (r.allowed = [s.pick.parent]) &&
  decide (s.reject.parent = s.pick.parent) && agrees r.removed [s.pick,s.reject]

theorem collector (s : Collect.Ops) (ok : r.checksCollector s = true) (input : Row n) :
    ListFlow.Splits s input (r.forced input) := by
  simp only [checksCollector,Bool.and_eq_true,decide_eq_true_eq,agrees_iff] at ok
  rw [r.rows_exact ok.1.1.1,ListFlow.unique_tail s ok.1.2]
  funext x
  apply propext
  simp [printed,ok.2,Collect.residual,Collect.passes,admit_raw,Permission.allows,ok.1.2]

/-- The exported graph need not be isomorphic to Collect.table. The
    checks guarantee precisely the bounds of the two-shot trace model. -/
theorem execution (s : Collect.Ops) (ok : r.checksCollector s = true)
    (input target : Row n) (P Q : α → Prop) (inhabited : ∃ x, P x) :
    ((∀ x, r.forced input x → target x) ∧ r.elements P Q) ↔
      ∀ t : Trace n α, t.Fits input P →
        (Collect.run s r.mask t).Fits target (Collect.items Q) := by
  have split := r.collector s ok input
  simp only [checksCollector,Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [(ListFlow.unique_tail _ ok.1.2 ..).mp split, r.elements_exact ok.1.1.1,
    Collect.exact s r.mask input P Q inhabited, mask,ok.1.1.2]

end Report

/-- A closed computation using literals, binary choice and failure.
    In the trace convention, reply zero takes the first branch. -/
inductive Tree where
  | value (v : Nat)
  | branch (left right : Tree)
  | reject

namespace Tree

def answers : Tree → List Nat
  | .value v => [v]
  | .branch a b => a.answers ++ b.answers
  | .reject => []

def action (s : Collect.Ops) : Tree → Trace n Nat
  | .value v => .ret v
  | .branch a b => .ask (raw s.pick) 0 (fun i => if i = 0 then a.action s else b.action s)
  | .reject => .ask (raw s.reject) 0 (fun _ => .ret 0)

theorem run (r : Report) (s : Collect.Ops) (ok : r.checksCollector s = true) (t : Tree) :
    Collect.run s r.mask (t.action (n := n) s) = .ret t.answers := by
  simp only [Report.checksCollector,Bool.and_eq_true,decide_eq_true_eq] at ok
  have p : admit r.mask (raw (n := n) s.pick) = raw s.pick :=
    (admit_raw ..).mpr ⟨rfl,by simp [Report.mask,ok.1.1.2,Permission.allows]⟩
  have q : admit r.mask (raw (n := n) s.reject) = raw s.reject :=
    (admit_raw ..).mpr ⟨rfl,by simp [Report.mask,ok.1.1.2,Permission.allows,ok.1.2]⟩
  have diff : raw (n := n+1) s.reject ≠ raw s.pick :=
    fun e => s.distinct (congrArg Mark.key e.symm)
  have result : Logic.collect (Collect.search s (n+1))
      (Collect.moveMarks (admit r.mask) (t.action s)) = .ret t.answers := by
    induction t with
    | value => rfl
    | reject =>
      rw [action,Collect.moveMarks,q,Logic.collect]
      simp [Collect.search,diff,answers]
    | branch a b ia ib =>
      rw [action,Collect.moveMarks,p,Logic.collect]
      split
      · simp [ia,ib,Logic.append,Trace.bind,answers]
      · next h => exact False.elim (h rfl)
  rw [Collect.run,ScriptList.all_paths,result]
  rfl

end Tree
end Fresh.Effect.ScriptRows.CollectorCheck
