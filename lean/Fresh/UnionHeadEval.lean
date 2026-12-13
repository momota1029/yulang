import Fresh.UnionHeadSource

/-! The source memory is addressed by slot alone. Compiled execution
    uses an annotated place. Only lexical scope and head consistency
    are needed for agreement, including when a let shadows an old slot. -/
namespace Fresh.Interval.UnionFlow.Returns.Heads

abbrev Locals := Nat → Datum
def save (b : Locals) (x : Nat) (v : Datum) : Locals := fun y => if y = x then v else b y

def scalarStore (b : Locals) : Store := fun i =>
  match b i with
  | .scalar v => v
  | _ => .bit false

def sourceExpr (f : Exec) (b : Locals) := eval (scalarsOf f) (scalarStore b)

def Raw.eval (f : Exec) (b : Locals) : Raw → Result
  | .scalar e => next (sourceExpr f b e) fun v => .ok (.scalar v)
  | .read x => .ok (b x)
  | .bind a c => (a.eval f b).bind fun v => c.eval f (save b a.slot v)
  | .make _ o tag none => .ok (.tagged o tag (.bit false))
  | .make _ o tag (some e) => next (sourceExpr f b e) fun v => .ok (.tagged o tag v)
  | .branch _ c a d => next (sourceExpr f b c) (test (fun _ => a.eval f b) (fun _ => d.eval f b))
  | .jump _ i e => next (sourceExpr f b e) (f i)
  | .cases _ o fs a => (a.eval f b).bind (dispatch f o fs)
  | .abort _ e => next (sourceExpr f b e) die

def Source.run (m : Source) : Nat → Exec
  | 0 => fun _ _ => .timeout
  | n+1 => fun i v => (m.defs i).body.eval (m.run n) (fun _ => .scalar v)

def Agree (s : Env) (ns : List Place) (locals : Locals) (mem : Memory) :=
  ∀ x ∈ ns, place s x.first = x ∧ locals x.first = mem x

theorem Agree.add {s ns b mem} (ok : Agree s ns b mem) (i v) :
    Agree s (place s i :: ns) (save b i v) (store mem (place s i) v) := by
  intro x h
  rcases List.mem_cons.mp h with eq|old
  · subst x; simp [place,save,store]
  obtain ⟨same,val⟩ := ok _ old
  refine ⟨same,?_⟩
  unfold save store
  by_cases hit : x.first = i
  · rw [hit] at same
    rw [ite_eq_left hit,ite_eq_left same.symm]
  · have ne : x ≠ place s i := fun e => hit (congrArg Place.first e)
    rw [ite_eq_right hit,ite_eq_right ne,val]

theorem Agree.scalar {s ns b mem} (ok : Agree s ns b mem) : ∀ i ∈ names ns,
    scalarStore b i = projectStore mem i := by
  intro i h
  obtain ⟨⟨k,j⟩,m,eq⟩ := List.mem_filterMap.mp h
  cases k <;> simp at eq
  subst i
  have e : b j = mem (.scalar j) := (ok _ m).2
  rw [scalarStore,projectStore,e]
  cases mem (.scalar j) <;> rfl

def Same (f g : Exec) (xs : List Nat) := ∀ i ∈ xs, f i = g i

theorem scalar_sim {r t f g b mem ns e} (ty : Typed r t ns e)
    (h : ∀ i ∈ ns, b i = mem i) (calls : Same f g e.targets) :
    eval (scalarsOf f) b e = eval (scalarsOf g) mem e := by
  induction e generalizing ns b mem with
  | lit | action => rfl
  | read i => rw [eval,eval,h i ty]
  | call _ i a ia =>
    obtain ⟨same,rest⟩ := List.forall_mem_cons.mp calls
    rw [eval,eval,ia ty.1 h rest]
    apply congrArg (Outcome.bind _)
    funext w
    simp only [scalarsOf,same]
  | bind i a c ia ic =>
    obtain ⟨l,u⟩ := List.forall_mem_append.mp calls
    rw [eval,eval,ia ty.1 h l]
    apply congrArg (Outcome.bind _)
    funext v
    apply ic ty.2.2 _ u
    intro j m
    unfold put
    split
    · rfl
    next ne => exact h j ((List.mem_cons.mp m).resolve_left ne)
  | binary _ _ _ _ ia ic =>
    obtain ⟨l,u⟩ := List.forall_mem_append.mp calls
    simp only [eval,ia ty.1 h l,ic ty.2.1 h u]
  | branch _ _ _ _ ic ia id =>
    obtain ⟨ca,d⟩ := List.forall_mem_append.mp calls
    obtain ⟨c,a⟩ := List.forall_mem_append.mp ca
    simp only [eval,ic ty.1 h c,ia ty.2.2.1 h a,id ty.2.2.2.1 h d]
  | index _ r _ ih =>
    have agree : r.slots.map b = r.slots.map mem :=
      List.map_congr_left fun j m => h j (ty.2.2 j m).1
    have get (i : Int) : r.get b i = r.get mem i := by
      rw [ListSpan.get_exact,ListSpan.get_exact,agree]
    rw [eval,eval,ih ty.1 h calls]
    apply congrArg (Outcome.bind _)
    funext v
    cases v <;> simp only [ListSpan.read,get]
  | display _ _ ih | abort _ _ ih => exact congrArg (fun x : Outcome => x.bind _) (ih ty.1 h calls)
  | ascribe _ _ _ ih => exact ih ty.1 h calls
  | cover _ _ _ ih => exact ih ty.1 h (List.forall_mem_append.mp calls).2

theorem dispatch_eq {f g : Exec} {o fs} (h : Same f g (fs : Array Nat).toList) :
    dispatch f o fs = dispatch g o fs := by
  funext v
  cases v with
  | scalar => rfl
  | tagged l t v =>
    rw [dispatch,dispatch]
    by_cases eq : l = o
    · cases hit : fs[t]? with
      | none => rfl
      | some j =>
        have m := h j (List.mem_of_getElem? (i := t) (by simpa using hit))
        simp [eq,m]
    · simp [eq]

theorem adapt_check {s slot out a ds r t ns} (ty : Term.Check ds r t ns (adapt s slot out a)) :
    a.Check ds r t ns := by
  unfold adapt at ty
  split at ty
  · exact ty.1
  exact ty

theorem adapt_targets (s slot out a) : (adapt s slot out a).targets = a.targets :=
  by unfold adapt; split <;> rfl

theorem adapt_eval (s slot out a f mem) :
    evaluate f mem (adapt s slot out a) = evaluate f mem a := by
  unfold adapt; split <;> rfl

theorem Raw.simulation {m s a} (rule : Rule m s a) {r t ns}
    (ty : Term.Check m.catalog r t ns (a.lower m s)) {b mem} (ok : Agree s ns b mem)
    {f g} (cs : Same f g (a.lower m s).targets) :
    a.eval f b = evaluate g mem (a.lower m s) := by
  have exprEq {b mem ns} (ok : Agree s ns b mem) {e}
      (ty : Typed (scalars r) t (names ns) e) (agree : Same f g e.targets) :
      sourceExpr f b e = expr g mem e := scalar_sim ty ok.scalar agree
  induction a generalizing ns b mem with
  | scalar e =>
    rw [eval,lower,evaluate,exprEq ok ty cs]
  | abort x e =>
    rw [eval,lower,evaluate,exprEq ok ty.1 cs]
  | read x => exact congrArg Result.ok (ok _ ty).2
  | make x o k a =>
    cases a with
    | none => rfl
    | some e => rw [eval,lower,evaluate,exprEq ok ty.1 cs]
  | bind a d ia id =>
    obtain ⟨l,u⟩ := List.forall_mem_append.mp cs
    rw [eval,lower,evaluate,ia rule.1 ty.1 ok l]
    apply congrArg (Result.bind _)
    funext v
    apply id rule.2 ty.2 _ u
    rw [placed rule.1]
    exact ok.add _ _
  | branch x c a d ia id =>
    simp only [lower,Term.targets,adapt_targets] at cs
    obtain ⟨ca,right⟩ := List.forall_mem_append.mp cs
    obtain ⟨ct,left⟩ := List.forall_mem_append.mp ca
    simp only [lower,Term.Check] at ty
    have ea := ia rule.1 (adapt_check ty.2.2.1) ok left
    have ed := id rule.2.1 (adapt_check ty.2.2.2.1) ok right
    simp only [eval,lower,evaluate,exprEq ok ty.1 ct,adapt_eval,ea,ed]
  | jump x i e =>
    obtain ⟨h,c⟩ := List.forall_mem_cons.mp cs
    rw [eval,lower,evaluate,exprEq ok ty.1 c,h]
  | cases x o fs a ia =>
    simp only [lower,Term.targets,adapt_targets] at cs
    obtain ⟨h,c⟩ := List.forall_mem_append.mp cs
    simp only [lower,Term.Check] at ty
    simp only [eval,lower,evaluate,adapt_eval,ia rule.1 (adapt_check ty.1) ok c,dispatch_eq h]

theorem Source.simulation (m : Source) {s} (heads : m.Rules s)
    (ok : (m.lower s).Valid) (n) (i) (mem : i ∈ m.names) :
    m.run n i = Returns.run (m.lower s).defs n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    obtain ⟨closed,r,valid⟩ := ok
    obtain ⟨t,group⟩ := (valid i mem).1
    have typed := group.1 i (Scc.Program.self mem)
    funext v
    rw [run,Returns.run]
    apply Raw.simulation (heads i mem).2 typed
    · intro x h
      cases List.mem_singleton.mp h
      simp [lower,place,Place.scalar,(heads i mem).1]
    · exact fun j h => ih j (closed i mem j h)

end Fresh.Interval.UnionFlow.Returns.Heads
