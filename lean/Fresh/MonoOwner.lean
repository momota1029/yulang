import Fresh.MonoSelect

namespace Fresh.Mono
open Fresh.Effect.Branch.Regular.Nested.Args.Source
open Link Link.Rec Interval

theorem Part.Owned.chosen {p : Part} {i} (h : p.Owned i) (s) : (p.choose s).Owned i := by
  cases p with
  | ready => trivial
  | pending => rw [choose]; split <;> first | trivial | exact h

theorem Draft.Owned.chosen {a : Draft} {i} (h : a.Owned i) (s) : (a.choose s).Owned i := by
  cases a with
  | one => exact Part.Owned.chosen h s
  | ifZero => exact ⟨h.1.chosen s,h.2.chosen s⟩

theorem Part.Owned.other {p : Part} {i} (h : p.Owned i) {s : Pick}
    (ne : i ≠ s.1.site.caller) : p.choose s = p := by
  cases p with
  | ready => rfl
  | pending d x =>
    rw [choose]
    split
    next eq => exact False.elim (ne (Eq.trans (Eq.symm h) (congrArg Method.Site.caller eq.1)))
    · rfl

theorem Draft.Owned.other {a : Draft} {i} (h : a.Owned i) {s : Pick}
    (ne : i ≠ s.1.site.caller) : a.choose s = a := by
  cases a with
  | one p => rw [choose,Part.Owned.other h ne]
  | ifZero => rw [choose,h.1.other ne,h.2.other ne]

/-- Every dot in a declared arm has a corresponding choice. -/
theorem picks {ds : Definitions} {plan}
    (res : Scc.Online.Resolves ds.group [] ds.group.dots plan)
    {i} (mem : i ∈ ds.names) {j k slot a}
    (arm : Action.dot j k slot a ∈ (ds.body i).arms) :
    ∃ m, lookup (dotAt i j k slot (a.term (ds.param i).ty)) plan = some m ∧
      (dotAt i j k slot (a.term (ds.param i).ty),m) ∈ plan := by
  apply lookup_hit
  apply res.sites.mem_iff.mpr
  exact List.mem_flatMap.mpr ⟨i,mem,List.mem_flatMap.mpr ⟨_,arm,.head _⟩⟩

theorem total {ds : Definitions} {plan}
    (res : Scc.Online.Resolves ds.group [] ds.group.dots plan) {i} (mem : i ∈ ds.names) :
    ∃ code, (sketch ds i).resolve plan = some code := by
  have ready (a : Action) (h : a ∈ (ds.body i).arms) :
      ∃ instr, (prepare i (ds.param i).ty a).resolve plan = some instr := by
    cases a with
    | ret | call => exact ⟨_,rfl⟩
    | dot =>
      obtain ⟨m,hit,_⟩ := picks res mem h
      rw [prepare,Part.resolve,hit]
      exact ⟨_,rfl⟩
  unfold sketch
  cases eq : ds.body i with
  | one a =>
    obtain ⟨u,hu⟩ := ready a (by rw [eq]; exact .head _)
    exact ⟨.one u,by simp [Draft.resolve,Draft.collect,hu]⟩
  | ifZero a b =>
    obtain ⟨u,hu⟩ := ready a (by rw [eq]; exact .head _)
    obtain ⟨v,hv⟩ := ready b (by rw [eq]; exact .tail _ (.head _))
    exact ⟨.ifZero u v,by simp [Draft.resolve,Draft.collect,hu,hv]⟩

end Fresh.Mono
