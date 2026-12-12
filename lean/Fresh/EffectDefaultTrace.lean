import Fresh.EffectDefaultSafety

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults

namespace Tree
variable {A B : Type}

/-- Every possible execution encounters exactly this sequence of
    operation keys. Payloads may depend on earlier replies. -/
def Follows (trace : List Op) : Tree A → Prop
  | .fail => False
  | .done _ => trace = []
  | .request op _ k => ∃ tail, trace = op :: tail ∧ ∀ x, Follows tail (k x)

/-- An ill-typed expression may stop before the end of the trace. -/
def Along (trace : List Op) : Tree A → Prop
  | .fail => True
  | .done _ => trace = []
  | .request op _ k => ∃ tail, trace = op :: tail ∧ ∀ x, Along tail (k x)

theorem Along.bind {xs ys : List Op} {t : Tree A} {f : A → Tree B}
    (h : Along xs t) (rest : ∀ v, Along ys (f v)) :
    Along (xs ++ ys) (t.bind f) := by
  induction t generalizing xs with
  | fail => trivial
  | done v =>
    change xs = [] at h
    subst xs
    exact rest v
  | request op i k ih =>
    obtain ⟨tail,rfl,sub⟩ := h
    exact ⟨tail ++ ys,rfl,fun x => ih x (sub x)⟩

theorem Along.exact {t : Tree A} {xs row post} (h : Along xs t) (ok : Safe row post t) :
    Follows xs t := by
  induction t generalizing xs with
  | fail => contradiction
  | done => exact h
  | request op i k ih =>
    obtain ⟨tail,rfl,sub⟩ := h
    exact ⟨tail,rfl,fun x => ih x (sub x) (ok.2 x)⟩

theorem Follows.bound {xs : List Op} {t : Tree A} {row post}
    (h : Follows xs t) (ok : Safe row post t) : xs ⊆ row := by
  induction t generalizing xs with
  | fail => contradiction
  | done =>
    change xs = [] at h
    subst xs
    exact List.nil_subset _
  | request op i k ih =>
    obtain ⟨tail,rfl,sub⟩ := h
    have ans : op.Reply := by cases op with | number _ => exact (0 : Int) | flag _ => exact false
    intro o mem
    rcases List.mem_cons.mp mem with rfl|hit
    · exact ok.1
    · exact ih ans (sub ans) (ok.2 ans) hit

end Tree

theorem Rhs.along (rhs : Rhs) (env : Store) :
    Tree.Along rhs.events (rhs.run env) := by
  induction rhs generalizing env with
  | pure e =>
    rw [run]
    cases e.run env with
    | none => trivial
    | some => rfl
  | ask op p x rest ih =>
    rw [run]
    cases e : p.run env with
    | none => trivial
    | some v =>
      cases v with
      | bit => trivial
      | num => exact ⟨_,rfl,fun _ => ih _⟩

def Field.trace (r : Store) (p : Field) : List Op :=
  match r p.label, p.fallback with
  | none, some d => d.events
  | _, _ => []

theorem Field.along (p : Field) (r env) :
    Tree.Along (p.trace r) (p.select env r) := by
  rw [trace,select]
  cases r p.label with
  | some => rfl
  | none =>
    cases p.fallback with
    | none => trivial
    | some d => exact d.along env

def traceFor (r : Store) (ps : List Field) := ps.flatMap (Field.trace r)

theorem capture_along (xs body r vs env ps) :
    Tree.Along (traceFor r ps) (capture xs body r vs env ps) := by
  induction ps generalizing env with
  | nil =>
    rw [capture]
    cases Returned.supply body env xs vs with
    | none => trivial
    | some => rfl
  | cons p ps ih =>
    rw [capture,traceFor,List.flatMap_cons]
    exact (p.along r env).bind fun _ => ih _

theorem capture_trace (xs body r vs env ps) {row post}
    (ok : Tree.Safe row post (capture xs body r vs env ps)) :
    Tree.Follows (traceFor r ps) (capture xs body r vs env ps) :=
  (capture_along ..).exact ok

def Call.trace (p : Call) :=
  match p.args.run empty with
  | none => []
  | some (r,_) => traceFor r p.params

theorem Call.along (p : Call) : Tree.Along p.trace p.start := by
  rw [trace,start]
  cases p.args.run empty with
  | none => trivial
  | some pair => exact capture_along ..

theorem Call.order_exact (p : Call) {a} (ok : p.infer = .ready a) :
    Tree.Follows p.trace p.start :=
  p.along.exact (p.safe ok)

abbrev Use.trace (e : Use) := e.initial.trace

theorem Use.order_exact (e : Use) {a n} (ok : e.infer = .ready (a,n)) :
    Tree.Follows e.trace e.run := by
  apply Tree.Along.exact _ (e.safe ok)
  rw [run,trace,← List.append_nil e.initial.trace]
  apply e.initial.along.bind
  intro r
  cases e.body.run (save empty e.name r) with
  | none => trivial
  | some => rfl

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults
