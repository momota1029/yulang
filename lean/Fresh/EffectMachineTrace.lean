import Fresh.EffectMachine

/-! A total trace refinement. In particular each exposed operation
    is reached in finite time and the relation holds for every reply,
    not only for the first answer chosen by a test driver. -/
namespace Fresh.Effect.Branch.Machine
variable {n : Nat}

inductive Executes : State n → Run n → Prop where
  | done {v} : Executes (.ret v,[]) (.ret v)
  | request {o x rev k} :
      (∀ i, Executes (reply rev i) (k i)) → Executes (.ask o x rev,[]) (.ask o x k)
  | next {q q' t} : step q = some q' → Executes q' t → Executes q t

variable {q q' : State n} {t : Run n}

@[simp] theorem more_nil (q : State n) : more q [] = q := by simp [more]

theorem more_step (ok : step q = some q') (fs) :
    step (more q fs) = some (more q' fs) := by
  obtain ⟨c,s⟩ := q
  cases c <;> cases s <;> simp only [step] at ok <;> cases ok <;>
    simp [more,step,List.append_assoc]

theorem Executes.eval {e : Instr n} {s t} (h : Executes (enterCode s e) t) :
    Executes (.eval e s,[]) t :=
  .next (by rw [step,more_nil]) h

theorem Executes.scan {a : Table n} {v s t} (h : Executes (Machine.scan v s a) t) :
    Executes (.scan a v s,[]) t :=
  .next (by rw [step,more_nil]) h

theorem Executes.wrap (h : Executes q t) (f : Frame n) (op : Run n → Run n)
    (ret : ∀ v, Executes (returning v f) (op (.ret v)))
    (ask : ∀ o x rev k, (∀ i, Executes (reply rev i) (k i)) →
      (∀ i, Executes (reply (f :: rev) i) (op (k i))) →
      Executes (raising o x rev f) (op (.ask o x k))) :
    Executes (more q [f]) (op t) := by
  induction h with
  | done => exact .next (by simp [more,step]) (ret _)
  | @request o x rev k tail ih =>
    refine .next (by simp [more,step]) (ask o x rev k tail ?_)
    intro i
    simpa only [more,reply,List.reverse_cons] using ih i
  | next ok _ ih => exact .next (more_step ok _) ih

theorem Executes.bind (h : Executes q t) (f : Frame n) (k : Option Value → Run n)
    (skip : ∀ o x rev, raising o x rev f = (.ask o x (f :: rev),[]))
    (ret : ∀ v, Executes (returning v f) (k v)) :
    Executes (more q [f]) (t.bind k) := by
  apply h.wrap f (fun u => u.bind k) ret
  intro o x rev y _ ih
  rw [skip,Trace.bind]
  exact .request ih

inductive Observes : Cmd n → Run n → Prop where
  | done {v} : Observes (.ret v) (.ret v)
  | request {o x rev k} : (∀ i, Executes (reply rev i) (k i)) →
      Observes (.ask o x rev) (.ask o x k)

theorem Executes.finite (h : Executes q t) :
    ∃ fuel c, run fuel q = some c ∧ Observes c t := by
  induction h with
  | done => exact ⟨1,_,rfl,.done⟩
  | request tail => exact ⟨1,_,rfl,.request tail⟩
  | next ok _ ih =>
    obtain ⟨fuel,c,r,obs⟩ := ih
    exact ⟨fuel+1,c,by rw [run,ok]; exact r,obs⟩

theorem Executes.observe (h : Executes q t) {fuel c} (out : run fuel q = some c) :
    Observes c t := by
  induction h generalizing fuel with
  | done =>
    cases fuel with
    | zero => contradiction
    | succ => cases out; exact .done
  | request k =>
    cases fuel with
    | zero => contradiction
    | succ => cases out; exact .request k
  | next ok _ ih =>
    cases fuel with
    | zero => contradiction
    | succ =>
      rw [run,ok] at out
      exact ih out

end Fresh.Effect.Branch.Machine
