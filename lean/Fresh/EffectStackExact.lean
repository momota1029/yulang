import Fresh.EffectStackStep

/-! One segmented transition is exactly one list transition. The
    projection expands even saved guard and handler environments. -/
namespace Fresh.Effect.Branch.Machine.Seg
variable {n : Nat}

theorem resume_exact (d : Active n) (r i) :
    project (resume d r i) = more (reply (segment r) i) (d.view.map layer) := by
  simp [project,resume,Deck.restore_view,segment_map,control,more,reply]

theorem begin_exact (d : Active n) (s b) :
    project (beginCode d s b) = more (enterCode (env s) b) (d.view.map layer) := by
  cases b with
  | resume j i =>
    rw [beginCode,enterCode,env_map]
    simp only [List.getElem?_map]
    cases eq : s.slots[j]? with
    | none => rfl
    | some => exact resume_exact ..
  | resumeVar j i =>
    rw [beginCode,enterCode,env_map]
    simp only [List.getElem?_map]
    cases s.vars[i]? with
    | none => rfl
    | some v =>
      cases v with
      | int =>
        cases s.slots[j]? with
        | none => rfl
        | some => exact resume_exact ..
      | _ => rfl
  | _ => simp [project,beginCode,enterCode,control,more,Deck.push_view,layer,env_map,segment]

theorem put_eq (s : Local n) (v) : env (s.put v) = (env s).put v := by
  simp [env_map,Scope.put,Env.put]

theorem push_eq (s : Local n) (r) : env (s.push r) = (env s).push (segment r) := by
  simp [env_map,Scope.push,Env.push]

theorem returned_exact (f : Layer n) (v) :
    (control (returned v f),[]) = returning v (layer f) := by
  cases f with
  | handler ops vals s =>
    cases vals <;> cases v <;> simp [control,returned,layer,returning,event]
  | zero | check =>
    cases v with
    | none => simp [control,returned,layer,returning]
    | some v =>
      cases v with
      | bit b => cases b <;> simp [control,returned,layer,returning,put_eq]
      | _ => simp [control,returned,layer,returning]
  | _ => cases v <;> simp [control,returned,layer,returning,put_eq,event]

theorem raised_exact {f : Layer n} {w : Window (Layer n)}
    (one : w.view = [f]) (o x r) :
    (control (raised o x r w f),[]) = raising o x (segment r) (layer f) := by
  have eq : segment (w :: r) = layer f :: segment r := by
    simp [segment_map,saved,one]
  cases f <;> simp [control,raised,raising,layer,event,eq,push_eq]

theorem inspect_exact (d : Active n) (x s a) :
    project (inspect d x s a) = more (scan (event x) (env s) a) (d.view.map layer) := by
  cases a with
  | nil => cases x <;> rfl
  | cons key p b g tail =>
    have head : (event x).key = x.key := by cases x <;> rfl
    have data : (event x).data = x.data := by cases x <;> rfl
    rw [inspect,scan,head,data]
    by_cases yes : x.key = key
    · cases p.pick x.data <;> cases g <;>
        simp [yes,project,control,more,layer,Deck.push_view,put_eq]
    · simp [yes,project,control,more]

theorem tick_exact (q : Config n) :
    (tick q).map project = step (project q) := by
  obtain ⟨c,d⟩ := q
  cases c with
  | eval => exact congrArg some (begin_exact ..)
  | scan => exact congrArg some (inspect_exact ..)
  | ret v =>
    have cut := d.pop_view
    cases e : d.pop with
    | none =>
      simp only [e] at cut
      simp [project,control,cut,step,tick,e]
    | some p =>
      obtain ⟨f,t⟩ := p
      rw [e] at cut
      simp [project,control,show d.view = f :: t.view from cut,tick,step,e,← returned_exact,more]
  | ask o x r =>
    have cut := d.take_view
    cases e : d.take with
    | none =>
      simp only [e] at cut
      simp [project,control,cut,step,tick,e]
    | some p =>
      obtain ⟨f,w,t⟩ := p
      rw [e] at cut
      simp [project,control,cut.1,tick,step,e,← raised_exact cut.2,more]

end Fresh.Effect.Branch.Machine.Seg
