import Fresh.ScriptLayout
import Fresh.ScriptList

/-! Execution of specialized operations from ScriptLayout. Paths can
    revisit a site. The trace gives the Boolean test on each visit.
    Scalar operations and formatting are parameters shared by the
    reference semantics and the register machine. -/
namespace Fresh.ScriptLayout.Run
open ScriptList

variable {α : Type}

inductive Value (α β : Type) where
  | atom (x : α)
  | seq (xs : β)
  deriving Repr

abbrev Flat (α : Type) := Value α (List α)
abbrev Cell (α : Type) := Value α (Chunk α)

structure Prim (α : Type) where
  plus : α → α → α
  render : Flat α → α

structure Job where
  site : Site
  other : Nat
  out : Nat
  guard : Bool

/-- For unary operations repeat the input as the unused operand. -/
def Fits (r : Nat → Bool) (j : Job) :=
  r j.other = r j.site.reg ∧
  r j.out = if j.site.op = .showValue then false else r j.site.reg

def reference (p : Prim α) (op : Operation) (b : Bool) (x y : Flat α) : Option (Flat α) :=
  match op,x,y with
  | .add,.atom a,.atom c => some (.atom (p.plus a c))
  | .add,.seq a,.seq c => some (.seq (a ++ c))
  | .add,_,_ => none
  | .select,_,_ => some (if b then x else y)
  | .copy,_,_ => some x
  | .showValue,_,_ => some (.atom (p.render x))

def execute (p : Prim α) (op : Code) (b : Bool) (x y : Cell α) : Option (Cell α) :=
  match op,x,y with
  | .scalar .add,.atom a,.atom c => some (.atom (p.plus a c))
  | .scalar .copy,.atom _,_ => some x
  | .scalar .select,.atom _,.atom _ => some (if b then x else y)
  | .scalar .showValue,.atom a,_ => some (.atom (p.render (.atom a)))
  | .alias,.seq _,_ => some x
  | .append,.seq a,.seq c => some (.seq (Chunk.append a c))
  | .pick,.seq _,.seq _ => some (if b then x else y)
  | .display,.seq t,_ => some (.atom (p.render (.seq (Chunk.flatten [t]))))
  | _,_,_ => none

inductive Represents : Bool → Flat α → Cell α → Prop
  | scalar (x : α) : Represents false (.atom x) (.atom x)
  | list (t : Chunk α) (ok : t.valid) : Represents true (.seq t.items) (.seq t)

theorem step (p : Prim α) (r : Nat → Bool) (j : Job) (shape : Fits r j)
    {x y : Flat α} {a b : Cell α}
    (l : Represents (r j.site.reg) x a) (h : Represents (r j.other) y b) :
    ∃ v w, reference p j.site.op j.guard x y = some v ∧
      execute p (lower r j.site) j.guard a b = some w ∧ Represents (r j.out) v w := by
  rcases j with ⟨⟨i,op⟩,k,o,test⟩
  obtain ⟨same,out⟩ := shape
  rw [same] at h
  rw [out]
  simp only [lower]
  generalize r i = which at *
  cases l with
  | scalar x =>
    cases h with
    | scalar y =>
      cases op <;> cases test <;> simp [reference,execute] <;> exact .scalar _
  | list x hx =>
    cases h with
    | list y hy =>
      cases op with
      | copy => exact ⟨_,_,rfl,rfl,.list x hx⟩
      | select => cases test <;> exact ⟨_,_,rfl,rfl,.list _ (by assumption)⟩
      | add =>
        simp only [reference,execute,← Chunk.append_items hx hy]
        exact ⟨_,_,rfl,rfl,.list _ (Chunk.append_valid hx hy)⟩
      | showValue =>
        simp [reference,execute,Chunk.flatten_exact]
        exact .scalar _

def put {β : Type} (s : Nat → β) (i : Nat) (x : β) := fun k => if k = i then x else s k

def run {β : Type} (eval : Job → β → β → Option β) :
    List Job → (Nat → β) → Option (Nat → β)
  | [],s => some s
  | j::js,s => do
    let v ← eval j (s j.site.reg) (s j.other)
    run eval js (put s j.out v)

def agrees (r : Nat → Bool) (f : Nat → Flat α) (m : Nat → Cell α) :=
  ∀ i, Represents (r i) (f i) (m i)

theorem simulate (p : Prim α) (r : Nat → Bool) (jobs : List Job)
    (typed : ∀ j ∈ jobs, Fits r j) {f : Nat → Flat α} {m : Nat → Cell α}
    (start : agrees r f m) :
    ∃ g n, run (fun j => reference p j.site.op j.guard) jobs f = some g ∧
      run (fun j => execute p (lower r j.site) j.guard) jobs m = some n ∧ agrees r g n := by
  induction jobs generalizing f m with
  | nil => exact ⟨_,_,rfl,rfl,start⟩
  | cons j js ih =>
    obtain ⟨v,w,src,dst,ok⟩ := step p r j (typed j (by simp)) (start _) (start _)
    have next : agrees r (put f j.out v) (put m j.out w) := by
      intro k
      by_cases hit : k = j.out
      · subst k; simpa [put] using ok
      · simpa [put,hit] using start k
    obtain ⟨g,n,a,b,c⟩ := ih (fun x h => typed x (.tail _ h)) next
    exact ⟨g,n,by simp [run,src,a],by simp [run,dst,b],c⟩

def add (c : Constraints) (j : Job) : Constraints :=
  let inputs := (j.other,j.site.reg)::c.same
  if j.site.op = .showValue then
    { c with same := inputs, scalars := j.out::c.scalars }
  else
    { c with same := (j.out,j.site.reg)::inputs }

def generate (c : Constraints) (jobs : List Job) :=
  jobs.foldr (fun j d => add d j) c

theorem generated (c : Constraints) (jobs : List Job) (r : Nat → Bool) :
    Valid (generate c jobs) r ↔ Valid c r ∧ ∀ j ∈ jobs, Fits r j := by
  induction jobs with
  | nil => simp [generate]
  | cons j js ih =>
    change Valid (add (generate c js) j) r ↔ _
    have more : ∀ d, Valid (add d j) r ↔ Valid d r ∧ Fits r j := by
      intro d
      unfold add
      split <;> rename_i h <;> simp [Valid,Fits,h,or_imp,forall_and,and_left_comm,and_comm,and_assoc]
    rw [more,ih]
    simp [and_left_comm,and_comm]

theorem infer (c : Constraints) (jobs : List Job) :
    (specialize (generate c jobs) (jobs.map Job.site)).isSome = true ↔
      ∃ r, Valid c r ∧ ∀ j ∈ jobs, Fits r j := by
  simp only [← generated,← complete,specialize]
  split <;> simp_all

def runImage (p : Prim α) : List Code → List Job → (Nat → Cell α) → Option (Nat → Cell α)
  | [],[],s => some s
  | op::ops,j::js,s => do
    let result ← execute p op j.guard (s j.site.reg) (s j.other)
    runImage p ops js (put s j.out result)
  | _,_,_ => none

theorem compiled (p : Prim α) (c : Constraints) (jobs : List Job) (image : List Code)
    (ok : specialize (generate c jobs) (jobs.map Job.site) = some image)
    {f : Nat → Flat α} {m : Nat → Cell α} (start : agrees (mark (generate c jobs)) f m) :
    ∃ g n, run (fun j => reference p j.site.op j.guard) jobs f = some g ∧
      runImage p image jobs m = some n ∧ agrees (mark (generate c jobs)) g n := by
  have same : ∀ (r : Nat → Bool) (js : List Job) (s : Nat → Cell α),
      runImage p ((js.map Job.site).map (lower r)) js s =
        run (fun j => execute p (lower r j.site) j.guard) js s := by
    intro r js
    induction js with
    | nil => intro; rfl
    | cons j js ih => intro s; simp only [List.map_cons,runImage,run,ih]
  obtain ⟨valid,rfl⟩ := (ScriptLayout.exact ..).mp ok
  rw [same]
  exact simulate p _ jobs ((generated ..).mp valid).2 start

theorem cost (c : Constraints) (jobs : List Job) :
    let d := generate c jobs
    d.lists.length + 2*d.same.length + d.scalars.length + jobs.length ≤
      c.lists.length + 2*c.same.length + c.scalars.length + 5*jobs.length := by
  induction jobs with
  | nil => simp [generate]
  | cons j js ih =>
    change (add (generate c js) j).lists.length + 2*(add (generate c js) j).same.length +
      (add (generate c js) j).scalars.length + _ ≤ _
    unfold add
    split <;> simp only [List.length_cons] <;> omega

end Fresh.ScriptLayout.Run
