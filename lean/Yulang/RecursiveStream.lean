import Yulang.UnfoldingOrder

/-! Non-vacuity: a strict recursive call can generate an arbitrary
number of requests. The same inferred instance covers every prefix. -/
namespace Yulang.UnifiedInference.RecursiveExecution.Stream

open Directed OperationalTyping
open InfiniteOperationalCorrespondence (CoreType CoreComp Model CoreBinding rowView)
open InfiniteRowHygiene (emptyRow joinRow)
open OperationPackets (Protocol Interface Related erase compile_exact)
open PartialEvaluation (Result)
open RecursiveEffects (Scheme)
open Inference (Comp extend)

private def signature : FieldInference.Layout := .arrow .atom .atom
private def fn : Shape := .arrow .atom .atom

def decls : Decls 1 Nat Nat where
  roles := {
    visible := ⟨[], by simp⟩
    decreasing := by intro i h; cases h
    roles := fun _ => {
      arity := 1
      assoc := fun _ => some none
      defaultsScoped := by simp }
    fields := fun _ => none
    layouts := fun _ => none
    result := fun _ => 0
    methods := fun _ => none
    references := fun _ => none }
  headers := []
  members := []
  references := fun _ => none

theorem valid_decls : CompanionInference.ValidDecls decls := by
  exact ⟨fun _ h => (by cases h), fun _ => ⟨none, rfl⟩⟩

def protocol : Protocol Nat Nat Empty :=
  ⟨fun _ => .scalar .int, fun _ => .base .int, fun _ => .base .int⟩

def api : Interface 1 Nat Nat := protocol.eval Empty.elim

def program (key start : Nat) : Program 1 Nat Nat :=
  .group signature (.lam .atom (.app (.var 1) (.request key (.var 0))))
    (.finish (.last (.app (.var 0) (.lit start))))

def body (key : Nat) : Expr 1 Nat Nat [fn] fn :=
  .lam (.pure .atom) (StrictApplication.forceApplication (.var (.there .here))
    (.request key (.var .here)))

def entry (start : Nat) : Expr 1 Nat Nat [fn] .atom :=
  StrictApplication.forceApplication (.var .here) (.lit start)

def machine (key start : Nat) : Code 1 Nat Nat [] .atom :=
  .group (body key) (.finish (entry start))

def stream (key : Nat) : Nat → Nat → Result 1 Nat Nat .atom
  | 0, _ => PartialEvaluation.stop
  | k+1, v => .request (raw key) v (stream key k)

theorem run_eq (key k start : Nat) :
    run (k+1) Env.nil (machine key start) = stream key k start := by
  induction k generalizing start with
  | zero => rfl
  | succ k ih =>
    change Computation.request (raw key) start
      (fun v => run (k+1) Env.nil (machine key v)) = _
    exact congrArg (Computation.request (raw key) start) (funext ih)

def fixed (key : Nat) : Scheme Nat (Fin 1) Empty :=
  tie (OperationPackets.compile (protocol.rename some) (inside []) (.last (body key)))

def result (key start : Nat) : Artifact 1 Nat Nat [] Empty :=
  ⟨.atom, machine key start, combine (fixed key)
    (OperationPackets.compile protocol [expose (fixed key)] (.last (entry start)))⟩

theorem inferred (key start : Nat) :
    infer decls protocol [] [] (program key start) = some (result key start) := by rfl

def atom : CoreComp 1 Nat := (.base .int, emptyRow)
def output (key : Nat) : CoreComp 1 Nat := (.bottom, (RecursiveRows.algebra 1 Nat).head key)
def closure (key : Nat) : CoreComp 1 Nat :=
  (.arrow (.base .int) emptyRow .bottom (output key).2, emptyRow)

private theorem refl (x : CoreComp 1 Nat) : Comp.le (Model 1 Nat) x x :=
  ⟨.refl _, fun _ => id⟩

theorem body_instance (key : Nat) : Instance (fixed key) Empty.elim (closure key) := by
  have related : Related api Empty.elim ([] : Ctx 1 Nat Empty) [] :=
    RecursiveEffects.EnvRel.nil _ _ _ _
  apply (tie_exact _ _ _).mpr
  apply (compile_exact (protocol.rename some) _ _ (extend (m := Model 1 Nat) Empty.elim (closure key)) _ _ ((related.lift (closure key)).mono (.pure (.var none)))).mpr
  change OperationPackets.Typing api [.mono (closure key)] (erase api.describe (body key)) (closure key)
  apply RecursiveEffects.Typing.lam (a := atom) (b := output key) _ (refl _)
  apply RecursiveEffects.Typing.letComputed (a := closure key) (b := output key)
  · exact .var (b := .mono (closure key)) rfl (.mono (refl _))
  · apply RecursiveEffects.Typing.letComputed (a := (atom.1, (output key).2)) (b := output key)
    · apply RecursiveEffects.Typing.request (er := emptyRow)
      · exact .var (b := .mono atom) rfl (.mono (refl _))
      · exact .refl _
      · exact fun _ h => h.elim (fun z => z.elim) (fun z => z.elim id (fun w => w.elim))
    · apply RecursiveEffects.Typing.app (a := atom) (b := output key) (ef := emptyRow)
      · exact .var (b := .mono (closure key)) rfl (.mono (refl _))
      · exact .var (b := .mono atom) rfl (.mono (refl _))
      · exact ⟨.refl _, fun _ h => h.elim (fun z => z.elim) id⟩
    · exact ⟨.refl _, fun _ h => h.elim id id⟩
  · exact ⟨.refl _, fun _ h => h.elim (fun z => z.elim) id⟩


private theorem empty_env :
    EnvRel api ([] : Ctx 1 Nat Empty) Empty.elim (Env.nil : Env (Result 1 Nat Nat) []) :=
  ⟨[], RecursiveEffects.EnvRel.nil _ _ _ _, fun i => nomatch i⟩

private theorem available (key : Nat) :
    ∃ bs, Related api Empty.elim [expose (fixed key)] bs := by
  let first := fun arg => PartialEvaluation.run
    (Env.cons (s := .atom) arg
      (Env.cons (s := fn) (PartialEvaluation.stop : Result 1 Nat Nat fn) Env.nil))
    (StrictApplication.forceApplication (.var (.there .here)) (.request key (.var .here)))
  have env := extend_group (a := fn) empty_env ⟨_, body_instance key⟩ first (by
    intro x hx
    have valid := unroll_valid (p := protocol) (δ := decls) (Γ := []) (l := signature)
      (rhs := .lam .atom (.app (.var 1) (.request key (.var 0))))
      (expr := body key) (scheme := OperationPackets.compile (protocol.rename some) (inside []) (.last (body key)))
      rfl hx empty_env 1
    exact valid)
  obtain ⟨bs, rel, _⟩ := env
  exact ⟨bs, rel⟩

theorem has_instance (key start : Nat) :
    Instance (result key start).scheme Empty.elim (output key) := by
  apply (combine_exact (fixed key) _ _ _).mpr
  refine ⟨⟨_, body_instance key⟩, ?_⟩
  obtain ⟨bs, related⟩ := available key
  apply (compile_exact protocol _ _ _ _ _ related).mpr
  have self : RecursiveEffects.BindingLookup (Model 1 Nat) (rowView 1 Nat)
      api.ops bs 0 (closure key) := by
    apply (related 0 _).mp
    have ok := (expose_exact (fixed key) Empty.elim (closure key)).mpr
      ⟨_, body_instance key, refl _⟩
    unfold Instance at ok
    exact ok
  obtain ⟨b, lookup, good⟩ := self
  change OperationPackets.Typing api bs (erase api.describe (entry start)) (output key)
  apply RecursiveEffects.Typing.letComputed (a := closure key) (b := output key)
  · exact .var lookup good
  · apply RecursiveEffects.Typing.letComputed (a := atom) (b := output key)
    · exact .lit (refl _)
    · apply RecursiveEffects.Typing.app (a := atom) (b := output key) (ef := emptyRow)
      · exact .var (b := .mono (closure key)) rfl (.mono (refl _))
      · exact .var (b := .mono atom) rfl (.mono (refl _))
      · exact ⟨.refl _, fun _ h => h.elim (fun z => z.elim) id⟩
    · exact ⟨.refl _, fun _ h => h.elim (fun z => z.elim) id⟩
  · exact ⟨.refl _, fun _ h => h.elim (fun z => z.elim) id⟩

theorem safe (key start depth : Nat) :
    SafePrefix api (output key) depth (fun k => run k Env.nil (machine key start)) :=
  (sound decls protocol [] [] (program key start) (result key start) Empty.elim (output key)
    Env.nil depth valid_decls (inferred key start) (has_instance key start) empty_env).1

/-- The request is unavoidable. Together with has_instance this gives
the least pair of value type and row for the call, including divergence. -/
theorem least (key start : Nat) (c : CoreComp 1 Nat)
    (ok : Instance (result key start).scheme Empty.elim c) :
    Comp.le (Model 1 Nat) (output key) c := by
  have checked : Prefix api c 1 (run (1+1) Env.nil (machine key start)) :=
    (sound decls protocol [] [] (program key start) (result key start) Empty.elim c
      Env.nil 1 valid_decls (inferred key start) ok empty_env).1 2
  rw [run_eq] at checked
  refine ⟨.bottom _, ?_⟩
  intro mark hit
  change mark = raw key at hit
  subst mark
  exact checked.1

theorem productive (key start : Nat) (answers : List Nat) :
    ∃ v f, Observed api (fun k => run k Env.nil (machine key start)) answers
      (.request (raw key) v f) := by
  suffices ∃ v f, follow answers (stream key (answers.length+1) start) = .request (raw key) v f by
    obtain ⟨v, f, seen⟩ := this
    refine ⟨v, f, (answers.length+1)+1, ?_⟩
    dsimp only
    rw [run_eq]
    refine ⟨?_, seen⟩
    clear seen
    induction answers generalizing start with
    | nil => trivial
    | cons z zs ih => exact ⟨.scalar, ih z⟩
  induction answers generalizing start with
  | nil => exact ⟨start, stream key 0, rfl⟩
  | cons v vs ih => exact ih v

end Yulang.UnifiedInference.RecursiveExecution.Stream
