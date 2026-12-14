import Fresh.ScriptEach

/-! Check an iterator composed with a collector. There is one formal
    computation, plus concrete requests originating inside the iterator.
    Only the formal crosses a protection boundary. -/
namespace Fresh.Effect.ScriptRows.Each
open CollectorCheck
variable {n : Nat}

structure Iteration where
  graph : Report
  starts : List (Nat × Pair)

namespace Iteration
variable (r : Iteration) (s : Collect.Ops)

/-- No assumption about how the compiler numbers the intermediate rows,
    or where in the graph the two local operations originate. -/
def check :=
  r.graph.checksCollector s &&
  Report.agrees (r.starts.map fun p => key p.2) [s.pick,s.reject] &&
  r.starts.all fun p =>
    decide (r.graph.result ∉ r.graph.graph.routes (.operation (key p.2)) p.1)

def forced (input : Row n) : Row n := fun x =>
  ∀ m, r.graph.graph.Admissible (fun _ => r.graph.mask) (fun _ => input) m →
    (∀ p ∈ r.starts, m p.1 (raw (key p.2))) →
    ∃ y, m r.graph.result y ∧ release y = x

/-- Extend every model of the formal argument with precisely the
    reachable local occurrences. The check excludes them at the result. -/
theorem residual (ok : r.check s = true) (input : Row n) :
    r.forced input = r.graph.forced input := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  funext x
  apply propext
  constructor
  · intro h m model
    let extra : Nat → Row (n+1) := fun i y =>
      ∃ p ∈ r.starts, raw (key p.2) = y ∧
        i ∈ r.graph.graph.routes (.operation (key p.2)) p.1
    have extended : r.graph.graph.Admissible (fun _ => r.graph.mask) (fun _ => input)
        (fun i => join (m i) (extra i)) := by
      constructor
      · intro i a seed z mem
        exact .inl (model.1 i a seed z mem)
      · intro e edge y hy pass
        rcases hy with old | ⟨p,mem,rfl,path⟩
        · exact .inl (model.2 e edge _ old pass)
        · refine .inr ⟨p,mem,rfl,?_⟩
          have route : e.pass (.operation (key p.2)) = true := by
            simpa [Filtered.probe,raw,origin] using (Filtered.probe_pass ..).mpr pass
          exact Horn.closed _ _ ⟨e.dst,[e.src]⟩
            (List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨edge,route⟩,rfl⟩)
            (by simpa [Filtered.routes,Filtered.rules] using path)
    obtain ⟨y,member,eq⟩ := h _ extended fun p mem =>
      .inr ⟨p,mem,rfl,Horn.keep _ _ (.head _)⟩
    rcases member with old | ⟨p,mem,_,path⟩
    · exact ⟨y,old,eq⟩
    · exact False.elim (ok.2 p mem path)
  · exact fun h m valid _ => h m valid

theorem execution (ok : r.check s = true) (exit : Key)
    (pick : s.pick ≠ exit) (reject : s.reject ≠ exit) (input : Row n) (P Q : Nat → Prop) :
    ListFlow.Splits s input (r.forced input) ∧
    (r.graph.elements P Q ↔ ∀ xs, Collect.items P xs →
      (Collect.run s r.graph.mask (sub exit (loop (n := n) exit s xs))).Fits
        (r.forced input) (Collect.items Q)) := by
  have checked := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  rw [r.residual s ok]
  refine ⟨r.graph.collector s checked input,?_⟩
  rw [r.graph.elements_exact (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1).1]
  simp only [Each.run exit s r.graph checked pick reject,Trace.Fits]
  constructor
  · exact fun h xs valid v mem => h v (valid v mem)
  · intro all v hv
    exact all [v] (by simp [Collect.items,hv]) v (.head _)

/-- The input may itself branch, fail, or send requests that must be
    forwarded. Empty lists give a witness even for an empty item type. -/
theorem full (ok : r.check s = true) (exit : Key)
    (pick : s.pick ≠ exit) (reject : s.reject ≠ exit) (input target : Row n)
    (P Q : Nat → Prop) :
    ((∀ x, r.forced input x → target x) ∧ r.graph.elements P Q) ↔
    ∀ t : Trace n (List Nat), t.Fits input (Collect.items P) →
      (Collect.run s r.graph.mask (t.bind fun xs => sub exit (loop exit s xs))).Fits
        target (Collect.items Q) := by
  have checked := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  obtain ⟨split,element⟩ := r.execution s ok exit pick reject input P Q
  have facts := checked
  simp only [Report.checksCollector,Bool.and_eq_true,decide_eq_true_eq] at facts
  have eq : r.forced input = Collect.infer s r.graph.mask input := by
    rw [Report.mask,facts.1.1.2]
    exact (ListFlow.unique_tail s facts.1.2 ..).mp split
  rw [Collect.bind_exact s r.graph.mask input _ _ Q
       ⟨[],by simp [Collect.items]⟩ target,element,eq]
  simp only [Each.run exit s r.graph checked pick reject,Trace.Fits]

end Iteration
end Fresh.Effect.ScriptRows.Each
