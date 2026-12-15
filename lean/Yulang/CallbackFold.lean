import Yulang.SubHandler

/-!
§3c.1–4, §5.4. A finite stream of visits supplied by Fold, with no
loop-control requests. The executable traversal is recursive on the
remaining stream. Its proof uses expressions in the existing core.
-/
namespace Yulang.UnifiedInference.CallbackFold

open Directed OperationalTyping InfiniteOperationalCorrespondence
open OperationalCorrespondence (erase)
open InfiniteRowHygiene (emptyRow joinRow protectRow residualRow)
open RecursiveRows (SetRow)

variable {n : Nat} {Key Atom : Type}
    (ret : Key) (scope : Fin n) (fallback : Atom)

/-- Runtime traversal. The tail is entered only on a normal reply. -/
def walk (cb : Tree n Key Atom (.arrow .atom .atom)) :
    List Atom → Tree n Key Atom .atom
  | [] => .request (raw ret) fallback (fun v => .pure v)
  | x :: xs =>
    (Computation.mapRequests (protect scope allowNone)
      (cb.bind fun f => f (.pure x))).bind fun _ => walk cb xs

def visit : {Γ : List Shape} → Var Γ (.arrow .atom .atom) →
    List Atom → Expr n Key Atom Γ .atom
  | _, _, [] => .request ret (.lit fallback)
  | _, cb, x :: xs =>
    .letE (.boundary (.protect scope allowNone) (.app (.var cb) (.lit x)))
      (visit (.there cb) xs)

def helper (xs : List Atom) : Expr n Key Atom [] (.arrow (.arrow .atom .atom) .atom) :=
  .lam (.pure (.arrow .atom [] .atom [])) (.boundary (.release scope allowNone)
    (SubHandler.run ret (visit ret scope fallback .here xs)))

def call (key : Key) (xs : List Atom) : Expr n Key Atom [] .atom :=
  .app (helper ret scope fallback xs) (.lam (.pure .atom) (.request key (.var .here)))

def program (xs : List Atom) (post : Expr n Key Atom [.atom] .atom) :
    Expr n Key Atom [] .atom :=
  SubHandler.run ret (.letE (call ret scope fallback ret xs) post)

variable [DecidableEq Key]

theorem visit_tree {Γ : List Shape} (cb : Var Γ (.arrow .atom .atom))
    (xs : List Atom) (env : Env (Tree n Key Atom) Γ) :
    eval env (visit ret scope fallback cb xs) =
      walk ret scope fallback (env cb) xs := by
  induction xs generalizing Γ with
  | nil => rfl
  | cons x xs ih =>
    simp only [visit,eval,ih,Env.cons_there,walk,Boundary.transform]

def execute (cb : Tree n Key Atom (.arrow .atom .atom)) (xs : List Atom) :
    Tree n Key Atom .atom :=
  Computation.mapRequests (release scope allowNone)
    (Computation.shallowHandle [ret] Computation.pure (fun _ a _ => .pure a)
      (walk ret scope fallback cb xs))

theorem helper_tree (xs : List Atom) :
    eval Env.nil (helper ret scope fallback xs) =
      .pure (fun cb => execute ret scope fallback cb xs) := by
  simp only [helper,SubHandler.run,eval,visit_tree,Env.cons_here,Boundary.transform,execute]

theorem call_head (key : Key) (x : Atom) (xs : List Atom) :
    ∃ resume, eval Env.nil (call ret scope fallback key (x :: xs)) =
      .request (raw key) x resume := by
  have blocked := protected_not_capturable [ret] scope allowNone (raw key) rfl rfl
  simp only [call,eval,helper_tree,execute,walk,Computation.bind,Env.cons_here,
    Computation.mapRequests,Computation.shallowHandle,ite_eq_right blocked,release_protect]
  exact ⟨_,rfl⟩

theorem early_return (x : Atom) (xs : List Atom) (post : Expr n Key Atom [.atom] .atom) :
    eval Env.nil (program ret scope fallback (x :: xs) post) = .pure x := by
  obtain ⟨k,sent⟩ := call_head ret scope fallback ret x xs
  apply SubHandler.stop (mark := raw ret)
    (resume := fun v => (k v).bind fun b => eval (Env.cons (.pure b) Env.nil) post)
  · simp only [eval,sent,Computation.bind]
  · simp [Capturable,raw]

theorem empty_return :
    eval Env.nil (program ret scope fallback [] (.var .here)) = .pure fallback := by
  have visible : Capturable [ret] (raw (n := n) ret) := by simp [Capturable,raw]
  simp only [program,SubHandler.run,call,eval,helper_tree,execute,walk,Computation.bind,
    Computation.shallowHandle,ite_eq_left visible,Computation.mapRequests,Env.cons_here]

/-- The residual of a callback, expressed in the caller's coordinates.
A negative weight already on the same coordinate may cancel the shift. -/
def kept (r : SetRow n Key) : SetRow n Key :=
  fun mark => r mark ∧ ¬ Capturable [ret] (protect scope allowNone mark)

def signature (r out : SetRow n Key) : CoreComp n Key :=
  (.arrow (.arrow (.base .unit) emptyRow .top r) emptyRow (.base .unit) out, emptyRow)

private def before (r : SetRow n Key) : CoreComp n Key :=
  (.base .unit, joinRow (protectRow scope allowNone r) (fun mark => mark = raw ret))

omit [DecidableEq Key] in
private theorem visit_typed {Γ : List Shape} (cb : Var Γ (.arrow .atom .atom))
    (xs : List Atom) (r : SetRow n Key) (bs : List (CoreBinding n Key))
    (bound : bs[OperationalCorrespondence.varIndex cb]? =
      some (.mono (.arrow (.base .unit) emptyRow .top r,emptyRow))) :
    CoreTyping bs (erase (visit ret scope fallback cb xs)) (before ret scope r) := by
  induction xs generalizing Γ bs with
  | nil =>
    apply RecursiveEffects.Typing.request (er := emptyRow)
    · exact .lit ⟨.refl _,fun _ h => h⟩
    · exact .refl _
    · exact fun _ h => h.elim False.elim (fun e => e.elim Or.inr False.elim)
  | cons x xs ih =>
    let once : CoreComp n Key := (.top,protectRow scope allowNone r)
    let called : CoreComp n Key := (.top,r)
    let arg : CoreComp n Key := (.base .unit,emptyRow)
    apply RecursiveEffects.Typing.letComputed (a := once) (b := before ret scope r)
    · apply RecursiveEffects.Typing.boundary (input := called)
      · apply RecursiveEffects.Typing.app (a := arg) (b := called) (ef := emptyRow)
        · exact .var bound (.mono ⟨.refl _,fun _ h => h⟩)
        · exact .lit ⟨.refl _,fun _ h => h⟩
        · exact ⟨.refl _,fun _ h => h.elim False.elim id⟩
      · exact .refl _
      · exact fun _ h => h
    · exact ih (.there cb) _ bound
    · exact ⟨.refl _,fun _ h => h.elim Or.inl id⟩

private theorem closed {s : Shape} (e : Expr n Key Atom [] s) (c : CoreComp n Key) :
    Instance (infer (α := Empty) [] (.last e)) Empty.elim c ↔ CoreTyping [] (erase e) c :=
  infer_exact [] (.last e) Empty.elim c [] (RecursiveEffects.EnvRel.nil _ _ _ _)

theorem helper_infer (xs : List Atom) (r out : SetRow n Key)
    (allows : InfiniteRowHygiene.Included (kept ret scope r) out) :
    Instance (infer (α := Empty) [] (.last (helper ret scope fallback xs)))
      Empty.elim (signature r out) := by
  let cb : CoreComp n Key := (.arrow (.base .unit) emptyRow .top r,emptyRow)
  let unit : CoreComp n Key := (.base .unit,emptyRow)
  let result : CoreComp n Key := (.base .unit,out)
  let localResult : CoreComp n Key :=
    (.base .unit,residualRow [ret] (protectRow scope allowNone r))
  apply (closed _ _).mpr
  apply RecursiveEffects.Typing.lam (a := cb) (b := result)
  · apply RecursiveEffects.Typing.boundary (input := localResult)
    · apply RecursiveEffects.Typing.handler (input := before ret scope r)
        (returned := unit) (operated := unit)
      · exact visit_typed ret scope fallback .here xs r _ rfl
      · exact .var rfl (.mono ⟨.refl _,fun _ h => h⟩)
      · exact .var rfl (.mono ⟨.refl _,fun _ h => h⟩)
      · exact .unionElim (.refl _) (.refl _)
      · rintro mark (⟨(arrived | localRet), hidden⟩ | bad | bad) <;> try exact False.elim bad
        · exact ⟨arrived,hidden⟩
        · change mark = raw ret at localRet
          subst mark
          exact False.elim (hidden ⟨by simp [signatures,raw],fun _ => rfl⟩)
    · exact .refl _
    · rintro mark ⟨k,⟨⟨u,m,rfl⟩,blocked⟩,rfl⟩
      change out (release scope allowNone (protect scope allowNone u))
      rw [release_protect]
      exact allows u ⟨m,blocked⟩
  · exact ⟨.refl _,fun _ h => h⟩

/-- Test an arbitrary member of the callback row via the function
interpretation supplied by the core soundness theorem. -/
theorem helper_exact (x : Atom) (xs : List Atom) (r out : SetRow n Key) :
    Instance (infer (α := Empty) [] (.last (helper ret scope fallback (x :: xs))))
      Empty.elim (signature r out) ↔ InfiniteRowHygiene.Included (kept ret scope r) out := by
  refine ⟨?_,helper_infer ret scope fallback _ r out⟩
  intro typed mark h
  have good := sound (α := Empty) [] _ Empty.elim _ Env.nil 1 typed
    ⟨[], RecursiveEffects.EnvRel.nil _ _ _ _, Environment.nil⟩
  simp only [code,helper_tree,SafePrefix] at good
  let cb : Tree n Key Atom (.arrow .atom .atom) :=
    .pure (fun _ => .request mark x (fun _ => .pure x))
  have ok : CompHolds ((.arrow (.base .unit) emptyRow .top r, emptyRow) : CoreComp n Key) cb :=
    ⟨trivial,fun _ _ _ => ⟨⟨h.1,fun _ => trivial⟩,fun _ => trivial⟩⟩
  have valid := (good cb ok.1 ok.2).1
  simp only [execute,walk,cb,Computation.bind,Computation.mapRequests,
    Computation.shallowHandle,ite_eq_right h.2,release_protect] at valid
  exact valid.1

/-- A new coordinate labelled by the caller has no pre-existing debt.
Every old signed occurrence survives the complete crossing. -/
theorem fresh_exact (x : Atom) (xs : List Atom) (r : SetRow n Key) (out : SetRow (n+1) Key) :
    Instance (infer (α := Empty) []
      (.last (helper ret FreshBoundaries.fresh fallback (x :: xs)))) Empty.elim
      (signature (InfiniteRowHygiene.liftRow r) out) ↔
        InfiniteRowHygiene.Included (InfiniteRowHygiene.liftRow r) out := by
  rw [helper_exact]
  refine ⟨fun h mark m => h mark ⟨m,?_⟩,fun h mark m => h mark m.1⟩
  exact protected_not_capturable [ret] FreshBoundaries.fresh allowNone mark rfl
    (InfiniteRowHygiene.liftRow_zero r mark m)

private def sent (key : Key) : CoreComp n Key := (.base .unit, fun mark => mark = raw key)

theorem call_infer (key : Key) (xs : List Atom) (r : SetRow n Key) (allowed : r (raw key)) :
    Instance (infer (α := Empty) [] (.last (call ret scope fallback key xs)))
      Empty.elim (.base .unit,r) := by
  let one := sent (n := n) key
  let callback : CoreComp n Key := (.arrow (.base .unit) emptyRow .top one.2,emptyRow)
  have method := helper_infer ret scope fallback xs one.2 r (by
    rintro mark ⟨e,_⟩
    change mark = raw key at e
    exact e.symm ▸ allowed)
  apply (closed _ _).mpr
  apply RecursiveEffects.Typing.app (a := callback)
    (b := ((.base .unit,r) : CoreComp n Key)) (ef := emptyRow)
  · exact (closed _ _).mp method
  · apply RecursiveEffects.Typing.lam (a := ((.base .unit,emptyRow) : CoreComp n Key))
      (b := ((.top,one.2) : CoreComp n Key))
    · apply RecursiveEffects.Typing.request (er := emptyRow)
      · exact .var rfl (.mono ⟨.refl _,fun _ h => h⟩)
      · exact .top _
      · exact fun _ h => h.elim False.elim (fun e => e.elim id False.elim)
    · exact ⟨.refl _,fun _ h => h⟩
  · exact ⟨.refl _,fun _ h => h.elim False.elim id⟩

theorem call_exact (key : Key) (x : Atom) (xs : List Atom) (r : SetRow n Key) :
    Instance (infer (α := Empty) [] (.last (call ret scope fallback key (x :: xs))))
      Empty.elim (.base .unit,r) ↔ r (raw key) := by
  refine ⟨?_,call_infer ret scope fallback key (x :: xs) r⟩
  intro ok
  obtain ⟨k,head⟩ := call_head ret scope fallback key x xs
  have valid := sound (α := Empty) [] _ Empty.elim _ Env.nil 1 ok
    ⟨[], RecursiveEffects.EnvRel.nil _ _ _ _, Environment.nil⟩
  simp only [code,head,SafePrefix] at valid
  exact valid.1

/-- Type the code following the call even when the callback exits on
the first element. The response type of a request is atomic here. -/
theorem program_infer (xs : List Atom) (post : Expr n Key Atom [.atom] .atom)
    (r : SetRow n Key)
    (postOk : CoreTyping [.mono (.base .unit,emptyRow)] (erase post) (.base .unit,r)) :
    Instance (infer (α := Empty) [] (.last (program ret scope fallback xs post)))
      Empty.elim (.base .unit,residualRow [ret] r) := by
  let one := sent (n := n) ret
  let after : CoreComp n Key := (.base .unit,r)
  let both : CoreComp n Key := (.base .unit,joinRow one.2 r)
  unfold program
  apply (SubHandler.run_exact ..).mpr
  refine ⟨both,(closed _ _).mpr ?_,.unionElim (.refl _) (.refl _),?_⟩
  · apply RecursiveEffects.Typing.letComputed (a := one) (b := after)
    · exact (closed _ _).mp (call_infer ret scope fallback ret xs one.2 rfl)
    · exact postOk
    · exact ⟨.refl _,fun _ h => h⟩
  · rintro mark ⟨(rawRet | m),outside⟩
    · change mark = raw ret at rawRet
      subst mark
      exact False.elim (outside ⟨by simp [raw],fun _ => rfl⟩)
    · exact ⟨m,outside⟩

theorem returned_sound (xs : List Atom) :
    let term := program ret scope fallback xs (.var .here)
    Instance (infer (α := Empty) [] (.last term)) Empty.elim (.base .unit,emptyRow) ∧
    ∀ depth, SafePrefix (.base .unit,emptyRow) depth (eval Env.nil term) := by
  have typed := program_infer ret scope fallback xs (.var .here) emptyRow
    (.var rfl (.mono ⟨.refl _,fun _ h => h⟩))
  have eq : residualRow [ret] (emptyRow (n := n)) = emptyRow := by
    funext mark
    exact propext ⟨And.left,False.elim⟩
  rw [eq] at typed
  exact ⟨typed,fun depth => sound (α := Empty) [] _ Empty.elim _ Env.nil depth typed
    ⟨[], RecursiveEffects.EnvRel.nil _ _ _ _,Environment.nil⟩⟩

/-- The recursive traversal itself inherits the semantic guarantee
for any inhabitant of the callback type, at every depth. -/
theorem execute_typed (xs : List Atom) (r : SetRow n Key)
    (cb : Tree n Key Atom (.arrow .atom .atom))
    (typed : CompHolds ((.arrow (.base .unit) emptyRow .top r, emptyRow) : CoreComp n Key) cb) :
    CompHolds ((.base .unit,kept ret scope r) : CoreComp n Key)
      (execute ret scope fallback cb xs) := by
  have ok := helper_infer ret scope fallback xs r (kept ret scope r) (fun _ h => h)
  have good := sound (α := Empty) [] _ Empty.elim _ Env.nil 1 ok
    ⟨[], RecursiveEffects.EnvRel.nil _ _ _ _, Environment.nil⟩
  simp only [code,helper_tree,SafePrefix] at good
  exact good cb typed.1 typed.2

def after (printKey : Key) (done : Atom) : Expr n Key Atom [.atom] .atom :=
  .letE (.request printKey (.var .here)) (.lit done)

theorem post_sound (xs : List Atom) (printKey : Key) (done : Atom) :
    let c : CoreComp n Key := (.base .unit,residualRow [ret] (fun mark => mark = raw printKey))
    let term := program ret scope fallback xs (after printKey done)
    Instance (infer (α := Empty) [] (.last term)) Empty.elim c ∧
      ∀ depth, SafePrefix c depth (eval Env.nil term) := by
  have typed := program_infer ret scope fallback xs (after printKey done) (sent (n:=n) printKey).2 (by
    apply RecursiveEffects.Typing.letComputed (a := sent (n:=n) printKey)
      (b:=((.base .unit,emptyRow):CoreComp n Key))
    · apply RecursiveEffects.Typing.request (er := emptyRow)
      · exact .var rfl (.mono ⟨.refl _,fun _ h => h⟩)
      · exact .refl _
      · exact fun _ h => h.elim False.elim (fun e => e.elim id False.elim)
    · exact .lit ⟨.refl _,fun _ h => h⟩
    · exact ⟨.refl _,fun _ h => h.elim id False.elim⟩)
  exact ⟨typed,fun depth => sound (α := Empty) [] _ Empty.elim _ Env.nil depth typed
    ⟨[], RecursiveEffects.EnvRel.nil _ _ _ _,Environment.nil⟩⟩

/-- Static lower bound, including when the first callback exits. -/
theorem post_required (xs : List Atom) (printKey : Key) (done : Atom)
    (distinct : printKey ≠ ret) (c : CoreComp n Key)
    (ok : Instance (infer (α := Empty) []
      (.last (program ret scope fallback xs (after printKey done)))) Empty.elim c) :
    c.2 (raw printKey) := by
  unfold program at ok
  obtain ⟨input,called,lower⟩ := (SubHandler.run_exact ..).mp ok
  have typed := (closed _ _).mp called
  simp only [after,erase,call] at typed
  cases typed with
  | letValue impossible _ _ => contradiction
  | letComputed _ post bound =>
    cases post with
    | letValue impossible _ _ => contradiction
    | letComputed send _ row =>
      cases send with
      | request _ _ charge =>
        have pass : ¬ Capturable [ret] (raw (n:=n) printKey) := by simp [Capturable,raw,distinct]
        exact lower.2 _ ⟨bound.2 _ (.inr (row.2 _ (.inl (charge _ (.inr (.inl rfl)))))),pass⟩

theorem empty_post (printKey : Key) (done : Atom) (distinct : printKey ≠ ret) :
    eval Env.nil (program ret scope fallback [] (after printKey done)) =
      .request (raw printKey) fallback (fun _ => .pure done) := by
  have visible : Capturable [ret] (raw (n := n) ret) := by simp [Capturable,raw]
  have pass : ¬ Capturable [ret] (raw (n := n) printKey) := by simp [Capturable,raw,distinct]
  simp only [program,SubHandler.run,call,eval,helper_tree,execute,walk,Computation.bind,
    Computation.shallowHandle,ite_eq_left visible,Computation.mapRequests,Env.cons_here,
    after,ite_eq_right pass]

theorem post_least (xs : List Atom) (printKey : Key) (done : Atom) :
    let c : CoreComp n Key := (.base .unit,residualRow [ret] (fun mark => mark = raw printKey))
    let s := infer (α := Empty) []
      (.last (program ret scope fallback xs (after printKey done)))
    Instance s Empty.elim c ∧
    ∀ d, Instance s Empty.elim d → Inference.Comp.le (Model n Key) c d := by
  refine ⟨(post_sound ret scope fallback xs printKey done).1,?_⟩
  intro d h
  obtain ⟨_,_,bound⟩ := (SubHandler.run_exact ..).mp h
  refine ⟨.trans (.unionRight _ _) bound.1,?_⟩
  rintro mark ⟨rfl,pass⟩
  exact post_required ret scope fallback xs printKey done
    (by intro eq; exact pass ⟨by simp [raw,eq],fun _ => rfl⟩) d h

private def rowOf {A : Type} (action : Expr 1 Nat A [] .atom) : Option (Row 1 Nat) :=
  (Projection.leastResult (infer (α := Empty) [] (.last action)) Empty.elim).map Prod.snd

#guard rowOf (call 0 0 1 0 [0]) == some [raw 0]
#guard rowOf (program 0 0 1 [0] (.var .here)) == some []
#guard rowOf (program 0 0 1 [0] (.lit 2)) == some []
#guard rowOf (program 0 0 1 [0,1,2,3] (after 1 2)) == some [raw 1]
#guard match eval (n := 1) (Key := Nat) Env.nil
    (program 0 0 (1 : Int) [0,1,2,3] (after 1 2)) with
  | .pure v => (0 : Int) == v
  | _ => false
#guard match eval (n := 1) (Key := Nat) Env.nil (program 0 0 (1 : Int) [] (.var .here)) with
  | .pure v => (1 : Int) == v
  | _ => false

end Yulang.UnifiedInference.CallbackFold
