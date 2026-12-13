import Fresh.UnionLaws
import Fresh.UnionCost

/-! End-to-end statement for resolved unary programs. The caller supplies
    declarations, an entry and an argument kind. There are no schedule,
    constraint graph, type assignment or cost hypotheses. -/
namespace Fresh.Interval.UnionFlow.Module
variable (m : Module)

structure Report where
  program : Option Program
  pops : Nat

def build (i : Nat) (a : Base) : Report :=
  if m.deps.closed && decide (i ∈ m.names) then
    let (bank,n) := measure m.defs empty m.groups
    let ty := bank.bind fun b => (b i).bind fun q => enter q a
    ⟨ty.map (Program.mk (lower m.defs)),n⟩
  else ⟨none,0⟩

/-- This statement relates the same emitted code to every result type
    and every depth, including nontermination approximated by timeouts. -/
structure Verified (i : Nat) (a : Base) (report : Report) : Prop where
  once : m.Closed → ∀ j ∈ m.names,
    (m.groups.filter fun xs => decide (j ∈ xs)).length = 1
  bounded : report.pops ≤ budget m.defs m.groups
  complete : (∃ p, report.program = some p) ↔ ∃ r, m.Supports i a r
  principal : ∀ p, report.program = some p → ∀ r,
    m.Supports i a r ↔ Sub (fun k => p.returns k = true) r
  execute : ∀ p, report.program = some p → ∀ n (v : Value), v.kind = a →
    drive p.code n i v = run m.defs n i v ∧
      (drive p.code n i v).Safe (fun k => p.returns k = true)

theorem projection {i} (ok : m.Closed) (mem : i ∈ m.names) (a) :
    (m.build i a).program = compile m.defs m.groups i a := by
  simp only [build,m.closed.mpr ok,mem,decide_true,Bool.and_self,↓reduceIte]
  rw [(measured ..).1]
  rfl

theorem bounded (i a) : (m.build i a).pops ≤ budget m.defs m.groups := by
  unfold build
  split
  · exact (measured ..).2
  · exact Nat.zero_le _

theorem exact_result (i a r) :
    m.Supports i a r ↔ ∃ p, (m.build i a).program = some p ∧
      Sub (fun k => p.returns k = true) r := by
  by_cases h : m.deps.closed = true ∧ i ∈ m.names
  · have ok := m.closed.mp h.1
    rw [m.supports_iff ok h.2,m.projection ok h.2,← result,compile]
    simp only [Option.map_eq_some_iff]
    constructor
    · rintro ⟨t,ok,sub⟩
      exact ⟨_,⟨t,ok,rfl⟩,sub⟩
    · rintro ⟨p,⟨t,ok,rfl⟩,sub⟩
      exact ⟨t,ok,sub⟩
  · have fail : (m.deps.closed && decide (i ∈ m.names)) = false := by
      apply Bool.eq_false_iff.mpr
      simpa only [Ne,Bool.and_eq_true,decide_eq_true_eq] using h
    rw [build,fail]
    exact ⟨fun ⟨ok,mem,_⟩ => False.elim (h ⟨m.closed.mpr ok,mem⟩),fun ⟨_,bad,_⟩ => by contradiction⟩

theorem verified (i a) : m.Verified i a (m.build i a) where
  once := fun h j e => m.once h e
  bounded := m.bounded i a
  complete := by
    constructor
    · rintro ⟨p,h⟩
      exact ⟨_,(m.exact_result i a _).mpr ⟨p,h,fun _ => id⟩⟩
    · rintro ⟨r,h⟩
      obtain ⟨p,e,_⟩ := (m.exact_result i a r).mp h
      exact ⟨p,e⟩
  principal := by
    intro p h r
    rw [m.exact_result,h]
    simp only [Option.some.injEq,exists_eq_left']
  execute := by
    intro p h n v arg
    have ok := (m.exact_result i a _).mpr ⟨p,h,fun _ => id⟩
    rw [m.projection ok.1 ok.2.1] at h
    exact correct h n v arg

end Fresh.Interval.UnionFlow.Module
