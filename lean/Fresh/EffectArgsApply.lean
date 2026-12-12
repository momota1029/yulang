import Fresh.EffectArgsPrepare

/-! The input node is the type after applying the record parameter.
    Follow as many curried arrows as the call actually supplies. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args

structure Route (k : Nat) where
  result : Ref k
  edges : List (Edge k)

variable {n k : Nat}

def Route.prepend (a b : Ref k) (p : Route k) : Stage (Route k) :=
  .ready ⟨p.result,(a,b) :: p.edges⟩

def walk (ns : Nodes n k) (f : Ref k) : List (Ref k) → Stage (Route k)
  | [] => .ready ⟨f,[]⟩
  | x :: xs =>
    match layout ns f with
    | .arrow a _ b _ => (walk ns b xs).bind (Route.prepend x a)
    | .var | .top | .bottom => .wait
    | _ => .fail

inductive Applied (ns : Nodes n k) (le : Order k) : Ref k → List (Ref k) → Ref k → Prop
  | stop (f) : Applied ns le f [] f
  | step {f x a ri b ro xs z} :
      layout ns f = .arrow a ri b ro → le x a →
      Applied ns le b xs z → Applied ns le f (x :: xs) z

theorem walk_exact (ns : Nodes n k) (le : Order k) (f xs z) :
    (∃ p, walk ns f xs = .ready p ∧ p.result = z ∧ SatisfiesEdges le p.edges) ↔
      Applied ns le f xs z := by
  induction xs generalizing f with
  | nil =>
    constructor
    · rintro ⟨p,h,rfl,_⟩
      cases h
      exact .stop _
    · intro h
      cases h
      exact ⟨_,rfl,rfl,by simp [SatisfiesEdges]⟩
  | cons x xs ih =>
    constructor
    · rintro ⟨p,h,rfl,sat⟩
      rw [walk] at h
      cases e : layout ns f <;> rw [e] at h <;> try contradiction
      obtain ⟨r,w,eq⟩ := (Stage.bound ..).mp h
      cases eq
      exact .step e (sat _ (.head _))
        ((ih _).mp ⟨r,w,rfl,fun e m => sat e (.tail _ m)⟩)
    · intro h
      cases h with
      | step e ok rest =>
        obtain ⟨p,w,rfl,sat⟩ := (ih _).mpr rest
        simp only [walk,e,w]
        exact ⟨_,rfl,rfl,List.forall_mem_cons.mpr ⟨ok,sat⟩⟩

def checkInput (p : Problem n k) (ps : Pattern (Ref k)) (arg : Input (Ref k)) :
    Stage (Problem n k) :=
  match translate (Pattern.generate ps arg.src) with
  | none => .fail
  | some cs => (walk p.nodes p.focus arg.rest).bind fun path =>
    .ready ⟨p.nodes,{p.batch with base := p.batch.base ++ cs ++ path.edges},path.result⟩

def Accept (p : Problem n k) (ps : Pattern (Ref k)) (arg : Input (Ref k)) (z : Ref k)
    {S : Type} (s : Env (Ref k)) (m : Graph n S) (v : Ref k → S) :=
  p.Models s m v ∧ Pattern.Typing ps (order m v) arg.src ∧
    Applied p.nodes (order m v) p.focus arg.rest z

theorem check_exact (p : Problem n k) (ps arg z) {S : Type} (s) (m : Graph n S) (v) :
    (∃ q, checkInput p ps arg = .ready q ∧ q.focus = z ∧ q.Models s m v) ↔
      Accept p ps arg z s m v := by
  have parts (cs ds : List (Edge k)) (j : Ref k) :
      Problem.Models ⟨p.nodes,{p.batch with base := p.batch.base ++ cs ++ ds},j⟩ s m v ↔
        p.Models s m v ∧ SatisfiesEdges (order m v) cs ∧ SatisfiesEdges (order m v) ds := by
    simp only [Problem.Models,Batch.Meets,SatisfiesEdges,List.forall_mem_append,
      and_left_comm,and_assoc,and_comm]
  rw [Accept,← Pattern.exact,← translate_exact,← walk_exact,checkInput]
  cases translate (Pattern.generate ps arg.src) with
  | none => simp
  | some cs =>
    simp only [Stage.bound,Stage.ready.injEq,Option.some.injEq,exists_eq_left']
    constructor
    · rintro ⟨_,⟨r,h,rfl⟩,eq,sat⟩
      obtain ⟨mdl,b,c⟩ := (parts ..).mp sat
      exact ⟨mdl,b,r,h,eq,c⟩
    · rintro ⟨mdl,b,r,h,eq,c⟩
      exact ⟨_,⟨r,h,rfl⟩,eq,(parts ..).mpr ⟨mdl,b,c⟩⟩

end Fresh.Effect.Branch.Regular.Nested.Args
