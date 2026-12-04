import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiGoal631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open SurfaceA1Goal570 (returned)
set_option linter.unusedSimpArgs false

theorem shadow_preserves_recursion_row (f : Source2) : f.shadow.recRow = f.recRow := by
  simp [Source2.shadow,Source2.recRow,Source.recRow]

theorem shadow_preserves_size (f : Source2) : f.shadow.size = f.size := by
  simp [Source.size,Source2.size,shadow_preserves_recursion_row]

theorem freshly_solved_actual_item (f : Source2) (a : I121.FreshRead) (g : I121.FreshGraph)
    (h : fresh f.shadow a = some g) : g.actualItem = returned f.recRow := by
  rw [fresh_graph_def] at h
  have same := Option.some.inj h
  subst g
  unfold exactGraph I121.expectedGraph recView
  simp [Source2.shadow,Source2.recRow,I121.Document.recRow]

theorem arg_lexical_shape_iff (f : Source2) (g : I121.FreshGraph) (i : Nat)
    (ge : g.actualItem = returned f.recRow) (v : Shape) :
    shapeOf f g i = some v ↔ WrittenShape f (f.consumer.argument i) v := by
  cases a : f.consumer.argument i with
  | atom n t =>
    constructor
    · intro h
      simp [shapeOf,a] at h
      obtain ⟨⟨row,tag⟩,he,hr⟩ := Option.bind_eq_some_iff.mp h
      by_cases same : tag = t
      · subst tag
        simp [bne_self_eq_false] at hr
        subst v
        exact .enum n t row ((enum_lookup_iff f.shadow n t row).mp he)
      · simp [same] at hr
    · intro h
      cases h with
      | enum n t i h =>
        have ev := (enum_lookup_iff f.shadow n t i).mpr h
        simp [shapeOf,a,ev]
  | direct c n =>
    constructor
    · intro h
      by_cases hc : c = f.recursion.name <;> by_cases hn : n = f.producer.binding
      · simp [shapeOf,a,writtenUse,hc,hn,ge] at h
        subst v
        exact .root c n ⟨hc,hn⟩
      · simp [shapeOf,a,writtenUse,hc,hn] at h
      · simp [shapeOf,a,writtenUse,hc,hn] at h
      · simp [shapeOf,a,writtenUse,hc,hn] at h
    · intro h
      cases h with
      | root _ _ hr =>
        obtain ⟨hc,hn⟩ := hr
        simp [shapeOf,a,writtenUse,ge,hc,hn]
  | listed c n =>
    constructor
    · intro h
      by_cases hc : c = f.recursion.name <;> by_cases hn : n = f.producer.binding
      · simp [shapeOf,a,writtenUse,hc,hn,ge] at h
        subst v
        exact .listItem c n ⟨hc,hn⟩
      · simp [shapeOf,a,writtenUse,hc,hn] at h
      · simp [shapeOf,a,writtenUse,hc,hn] at h
      · simp [shapeOf,a,writtenUse,hc,hn] at h
    · intro h
      cases h with
      | listItem _ _ hr =>
        obtain ⟨hc,hn⟩ := hr
        simp [shapeOf,a,writtenUse,ge,hc,hn]
  | record label c n =>
    constructor
    · intro h
      by_cases hc : c = f.recursion.name <;> by_cases hn : n = f.producer.binding
      · simp [shapeOf,a,writtenUse,hc,hn,ge] at h
        subst v
        exact .recordField label c n ⟨hc,hn⟩
      · simp [shapeOf,a,writtenUse,hc,hn] at h
      · simp [shapeOf,a,writtenUse,hc,hn] at h
      · simp [shapeOf,a,writtenUse,hc,hn] at h
    · intro h
      cases h with
      | recordField _ _ _ hr =>
        obtain ⟨hc,hn⟩ := hr
        simp [shapeOf,a,writtenUse,ge,hc,hn]

def port (f : Source2) (i : Nat) (v : Shape) : InputSite :=
  ⟨i,f.argSite i,match v with | .cycle n => n | _ => 32*f.size+i,v⟩

/-- The actual port computation corresponds to the two independently
written argument expressions at their original sites, in source order. -/
theorem input_ports_iff {f : Source2} {g : I121.FreshGraph} {xs : List InputSite}
    (ge : g.actualItem = returned f.recRow) :
    inputsOf f g = some xs ↔
      ∃ left right, WrittenShape f f.consumer.first left ∧
        WrittenShape f f.consumer.second right ∧ xs = [port f 0 left,port f 1 right] := by
  constructor
  · intro h
    cases hl : shapeOf f g 0 with
    | none => simp [inputsOf,List.mapM_cons,hl] at h
    | some left =>
      cases hr : shapeOf f g 1 with
      | none => simp [inputsOf,List.mapM_cons,hl,hr] at h
      | some right =>
        have fl := (arg_lexical_shape_iff f g 0 ge left).mp hl
        have fr := (arg_lexical_shape_iff f g 1 ge right).mp hr
        have hp : inputsOf f g = some [port f 0 left,port f 1 right] := by
          cases left <;> cases right <;> simp [inputsOf,List.mapM_cons,hl,hr,port]
        exact ⟨left,right,fl,fr,Option.some.inj (h.symm.trans hp)⟩
  · rintro ⟨left,right,hl,hr,rfl⟩
    have fl := (arg_lexical_shape_iff f g 0 ge left).mpr hl
    have fr := (arg_lexical_shape_iff f g 1 ge right).mpr hr
    cases left <;> cases right <;> simp [inputsOf,List.mapM_cons,fl,fr,port]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
