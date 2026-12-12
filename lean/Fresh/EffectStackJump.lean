import Fresh.EffectStackCost

/-! The Rust stack opens an array at each handler. On a request it
    processes the entire innermost window in one cut. The charged fuel
    still accounts for every frame, regardless of remaining budget. -/
namespace Fresh.Effect.Branch.Machine.Seg
variable {n : Nat}

def Plain : Frame n → Prop
  | .handler .. => False
  | _ => True

theorem bypass (o : Mark n) (x fuel) (r atTop rest : Stack n)
    (plain : ∀ f ∈ atTop, Plain f) :
    Machine.run fuel (.ask o x r,atTop ++ rest) =
      Machine.run (fuel - atTop.length) (.ask o x (atTop.reverse ++ r),rest) := by
  induction atTop generalizing r fuel with
  | nil => simp
  | cons f fs ih =>
    obtain ⟨this,tail⟩ := List.forall_mem_cons.mp plain
    have pass : raising o x r f = (.ask o x (f :: r),[]) := by
      cases f <;> first | rfl | contradiction
    cases fuel with
    | zero => simp [Machine.run]
    | succ m =>
      simpa only [List.cons_append,Machine.run,step,pass,more,List.nil_append,
        List.length_cons,Nat.succ_sub_succ_eq_sub,List.reverse_cons,List.append_assoc,
        List.singleton_append] using ih m (f :: r) tail

variable {d t : Active n} {w : Window (Layer n)} (o : Mark n) (x fuel) (r : Segment n)

theorem cut_plain (cut : d.view = w.view.reverse ++ t.view)
    (plain : ∀ f ∈ w.view, Plain (layer f)) :
    (run fuel (.ask o x r,d)).map control =
      (run (fuel-w.size) (.ask o x (w :: r),t)).map control := by
  have skip : ∀ f ∈ w.view.reverse.map layer, Plain f := by
    simpa only [List.forall_mem_map,List.mem_reverse] using plain
  rw [run_exact,run_exact]
  simp only [project,control,cut,List.map_append]
  rw [bypass _ _ _ _ _ _ skip]
  simp [segment_map,saved,Window.length]

private theorem delimiter (fuel) (ops vals : Table n) (s r tail) :
    Machine.run fuel (.ask o x r,Frame.handler ops vals s :: tail) =
      Machine.run (fuel-1) (.scan ops (.request o x (.handler ops vals s :: r)) (s.push r),tail) := by
  cases fuel <;> rfl

theorem cut_handler {ops vals : Table n} {s : Local n} {inside}
    (cut : d.view = w.view.reverse ++ t.view)
    (head : w.view = .handler ops vals s :: inside)
    (plain : ∀ f ∈ inside, Plain (layer f)) :
    (run fuel (.ask o x r,d)).map control =
      (run (fuel-w.size) (.scan ops (.request o x (w :: r))
        (s.push (w.upper 1 :: r)),t)).map control := by
  have skip : ∀ f ∈ inside.reverse.map layer, Plain f := by
    simpa only [List.forall_mem_map,List.mem_reverse] using plain
  have count : w.size = inside.length+1 := by rw [← w.length,head,List.length_cons]
  rw [run_exact,run_exact]
  simp only [project,control,cut,head,List.reverse_cons,List.append_assoc,
    List.singleton_append,List.map_append,List.map_cons,layer,event,push_eq]
  rw [bypass _ _ _ _ _ _ skip,delimiter]
  simp [count,segment_map,saved,Window.upper_view,head,layer,Nat.sub_sub]

end Fresh.Effect.Branch.Machine.Seg
