import Fresh.ScriptIndexRole

/-! A shallow arm resumes a strict list read twice. The very same
    operation can escape immediately after the first resumption. -/
namespace Fresh.Effect.ScriptRows.Index
open ListFlow Fatal
variable {n : Nat} {α β : Type}

def twice (op : Mark n) (t : Fatal.Run n Nat) : Fatal.Run n Nat :=
  Fatal.handle op (fun _ => true) value (fun _ k =>
    bind (k 0) fun x => bind (k 1) fun y => value (x+y)) t

def Observes (op : Mark n) (left right target : Row n) (item out : Nat → Prop) :=
  ∀ (xs : Fatal.Run n (List Nat)) (key : Fatal.Run n Int),
    xs.Fits left (normal (fun vs : List Nat => ∀ x ∈ vs, item x)) →
    key.Fits right (normal (fun _ => True)) →
    (twice op (ListFlow.read xs key)).Fits target (normal out)

private theorem seq {r : Row n} {P : α → Prop} {Q : β → Prop}
    {t : Fatal.Run n α} {k : α → Fatal.Run n β} (h : t.Fits r (normal P))
    (step : ∀ x, P x → (k x).Fits r (normal Q)) :
    (bind t k).Fits r (normal Q) := by
  have ok : ∀ x, normal P x → (thenDo k x).Fits r (normal Q) := by
    intro x
    cases x with
    | error => exact fun _ => trivial
    | ok a => exact step a
  exact (h.bind ok).mono (fun _ h => h.elim id id) (fun _ => id)

private theorem twice_ok {op : Mark n} {source target : Row n} {item out : Nat → Prop}
    (keep : ∀ o, source o → target o) (sub : ∀ x, item x → out x)
    (sum : source op → ∀ x y, item x → item y → out (x+y))
    (t : Fatal.Run n Nat) (h : t.Fits source (normal item)) :
    (twice op t).Fits target (normal out) := by
  induction t with
  | ret v =>
    cases v with
    | error => trivial
    | ok a => exact sub a h
  | ask o p k ih =>
    by_cases hit : o = op
    · subst o
      simp only [twice,Fatal.handle,Trace.handle,ite_true,and_self]
      apply seq ((h.2 0).mono keep (fun _ => id))
      intro x hx
      apply seq ((h.2 1).mono keep (fun _ => id))
      exact fun y hy => sum h.1 x y hx hy
    · simp only [twice,Fatal.handle,Trace.handle,hit,false_and,ite_false]
      exact ⟨keep o h.1,fun i => ih i (h.2 i)⟩

/-- Any input mark can occur twice, including the matching mark.
    The second copy is unguarded in the shallow continuation. -/
private theorem again (op o : Mark n) (r : Row n) (Q : Nat → Prop)
    (k : Nat → Fatal.Run n Nat)
    (h : (twice op (.ask o 0 fun _ => .ask o 0 k)).Fits r (normal Q)) : r o := by
  by_cases hit : o = op
  · subst o
    simp only [twice,Fatal.handle,Trace.handle,ite_true,and_self,
      Fatal.bind,Trace.bind,Trace.Fits] at h
    exact h.1
  · simp only [twice,Fatal.handle,Trace.handle,hit,false_and,ite_false,Trace.Fits] at h
    exact h.1

/-- An ordinary element can always be returned. Reaching the arm
    imposes the additional constraint that all pairwise sums fit. -/
theorem Report.twoShot (g : Report) (valid : g.check = true)
    (op : Mark n) (left right target : Row n) (item out : Nat → Prop) :
    Observes op left right target item out ↔
      (∀ o, g.forced left right g.finalRow o → target o) ∧
      Report.Sub item out ∧
      (g.forced left right g.finalRow op → ∀ x y, item x → item y → out (x+y)) := by
  rw [(g.flow valid left right).2]
  constructor
  · intro all
    refine ⟨?_,?_,?_⟩
    · intro o h
      rcases h with l | r
      · exact again op o target out (fun _ => ListFlow.read (value []) (value 0))
          (all (.ask o 0 fun _ => .ask o 0 fun _ => value []) (value 0)
            ⟨l,fun _ => ⟨l,fun _ _ m => nomatch m⟩⟩ True.intro)
      · exact again op o target out (fun _ => ListFlow.read (value []) (value 0))
          (all (value []) (.ask o 0 fun _ => .ask o 0 fun _ => value 0)
            (fun _ m => nomatch m) ⟨r,fun _ => ⟨r,fun _ => True.intro⟩⟩)
    · intro x hx
      exact all (value [x]) (value 0) (by
        change ∀ a ∈ [x], item a
        simpa using hx) True.intro
    · intro h x y hx hy
      rcases h with l | r
      · have ok := all (.ask op 0 fun i => value [if i = 0 then x else y]) (value 0)
          ⟨l,fun i => by
            change ∀ a ∈ [if i = 0 then x else y], item a
            simp only [List.mem_singleton,forall_eq]
            split <;> assumption⟩ True.intro
        simp only [twice,Fatal.handle,ListFlow.read,Fatal.bind,Trace.bind,
          Trace.handle,and_self,ite_true] at ok
        exact ok
      · have ok := all (value [x,y]) (.ask op 0 fun i => value (Int.ofNat i))
          (by change ∀ a ∈ [x,y], item a
              simp [hx,hy]) ⟨r,fun _ => True.intro⟩
        simp only [twice,Fatal.handle,ListFlow.read,Fatal.bind,Trace.bind,
          Trace.handle,and_self,ite_true,Fatal.value,Fatal.thenDo] at ok
        exact ok
  · rintro ⟨keep,sub,sum⟩ xs key hx hk
    have reads := (ListFlow.read_exact item item left right (join left right)).mpr
      ⟨fun _ => id,fun _ => id⟩
    exact twice_ok keep sub sum _ (reads xs key hx hk)

end Fresh.Effect.ScriptRows.Index
