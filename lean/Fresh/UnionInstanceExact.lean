import Fresh.UnionInstanceRun
import Fresh.UnionOrder

/-! Export all admissible calling conventions at once. Unlike the
    single-entry reference compiler, the artifact is independent of
    which client, if any, will call it. -/
namespace Fresh.Interval.UnionFlow.Specialize

def query (m : Module) (i : Nat) (a : Base) :=
  (compile m).bind fun file => (load file).read (key i a)

theorem projection (m : Module) (i a) :
    (query m i a).map Entry.returns =
    (m.build i a).program.map (fun p => atoms.filter p.returns) := by
  by_cases closed : m.deps.closed = true
  · by_cases mem : i ∈ m.names
    · rw [m.projection (m.closed.mp closed) mem]
      simp only [query,compile,analyze,closed,↓reduceIte,UnionFlow.compile,output]
      cases infer m.defs empty m.groups with
      | none => rfl
      | some b =>
        simp only [Option.map_some,Option.bind_some,lookup_entry,mem,↓reduceIte,
          instanceOf,Option.map_map,Function.comp_def]
    · simp only [query,compile,analyze,closed,Module.build,mem,decide_false,
        Bool.and_false,↓reduceIte]
      cases infer m.defs empty m.groups <;> simp [lookup_entry,mem]
  · simp [query,compile,analyze,Module.build,closed]

theorem exact_result (m : Module) (i a r) :
    m.Supports i a r ↔ ∃ e, query m i a = some e ∧ ∀ k ∈ e.returns, r k := by
  rw [m.exact_result]
  have same := projection m i a
  cases h : query m i a <;> cases j : (m.build i a).program <;>
    simp only [h,j,Option.map_none,Option.map_some] at same <;> try contradiction
  · simp
  · rw [Option.some.injEq] at same
    simp [same,Sub,all]

theorem complete (m i a) :
    (∃ file e, compile m = some file ∧ (load file).read (key i a) = some e) ↔
      ∃ r, m.Supports i a r := by
  constructor
  · rintro ⟨file,e,ok,hit⟩
    exact ⟨_,(exact_result m i a _).mpr ⟨e,Option.bind_eq_some_iff.mpr ⟨file,ok,hit⟩,
      fun _ => id⟩⟩
  · rintro ⟨r,ok⟩
    obtain ⟨e,h,_⟩ := (exact_result ..).mp ok
    obtain ⟨file,ok,hit⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨file,e,ok,hit⟩

theorem principal {m file i a e} (ok : compile m = some file)
    (hit : (load file).read (key i a) = some e) (r) :
    m.Supports i a r ↔ ∀ k ∈ e.returns, r k := by
  have h : query m i a = some e := Option.bind_eq_some_iff.mpr ⟨file,ok,hit⟩
  simp only [exact_result,h,Option.some.injEq,exists_eq_left']

theorem reorder {xs ys : List Nat} (same : ∀ k, k ∈ xs ↔ k ∈ ys) (d i a) :
    (query ⟨xs,d⟩ i a).map Entry.returns = (query ⟨ys,d⟩ i a).map Entry.returns := by
  rw [projection,projection,Module.reorder same]

end Fresh.Interval.UnionFlow.Specialize
