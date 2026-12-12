import Fresh.ScalarImage

namespace Fresh.Mono
open Fresh.Effect.Branch.Regular.Nested.Args
open Source Link Link.Rec Defaults

/-- Use the entry index of each syntactic invocation, with the same
    depth limit for each independent call. -/
def execute (invoke : Nat → Value → Outcome Value) (idx : Nat) (s : Store) :
    Client [] → Outcome Value
  | .result i => ((s i).map Outcome.ok).getD .stuck
  | .letVal i rhs b =>
    match rhs.run s with
    | none => .stuck
    | some w => execute invoke idx (set s i w) b
  | .invoke i _ arg b =>
    match arg.run s with
    | none => .stuck
    | some w => (invoke idx w).bind fun v => execute invoke (idx+1) (set s i v) b
  | .apply .. => .stuck

def ScalarProgram.run (p : ScalarProgram) (depth : Nat) :=
  let code := p.program.image.load
  execute (fun i => code.run i depth) 0 p.captured p.body

def observe : Outcome Value → Tree (Option Returned)
  | .ok w => .done (some (.scalar w))
  | .timeout => .done none
  | .stuck => .fail

theorem store_frame (s : Store) : store (Poly.frame s) = s := by
  funext i
  cases h : s i <;> simp [store,Poly.frame,h,Returned.value?]

theorem frame_set (s i w) : Poly.frame (set s i w) = save (Poly.frame s) i (.scalar w) := by
  funext j
  by_cases h : i = j <;> simp [Source.set,Poly.frame,save,overlay,single,h]

theorem scalar_execute_eq (invoke : Nat → Value → Outcome Value) (idx env s) (b : Client []) :
    observe (execute invoke idx s b) =
      b.interpret (fun i _ => invoke i) idx env (Poly.frame s) := by
  induction b generalizing idx s with
  | result i =>
    cases h : s i <;> simp [execute,Client.interpret,Poly.frame,h,Tree.lift,observe]
  | letVal i rhs b ih =>
    rw [execute,Client.interpret,store_frame]
    cases rhs.run s with
    | none => rfl
    | some v => simp only [Tree.lift,Tree.bind,ih,frame_set]
  | invoke i a arg b ih =>
    rw [execute,Client.interpret,store_frame]
    cases arg.run s with
    | none => rfl
    | some v =>
      simp only [Tree.lift,Tree.bind]
      cases invoke idx v with
      | ok _ => simp only [Outcome.bind,ih,frame_set]
      | stuck | timeout => rfl
  | apply i f arg b =>
    rw [execute,Client.interpret,store_frame]
    cases h : s f <;> cases arg.run s <;>
      simp [Poly.frame,h,Returned.apply,Tree.lift,Tree.bind,observe]
  | call _ i => exact Fin.elim0 i

variable {ds : Definitions} {s : Store} {b : Link.Uses []} {p : ScalarProgram}

theorem direct_execution (out : direct ds s b = some p) {r}
    (mem : r ∈ (scalarModule ds s b).infer) (depth) :
    observe (p.run depth) = (scalarModule ds s b).run r depth := by
  have compiled : compile (scalarModule ds s b) = some p.program := by
    rw [← direct_eq,out]; rfl
  rw [← runDense_correct compiled mem depth]
  exact scalar_execute_eq (fun i => p.program.image.load.run i depth) 0 p.captured p.captured p.body

theorem direct_witness (out : direct ds s b = some p) :
    ∃ r ∈ (scalarModule ds s b).infer, r.Offers p.witness ∧
      r.report.answer.types.output = p.output.ref ∧ r.report.remaining = 0 := by
  simp only [direct,resolve_eq,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at out
  obtain ⟨x,h,a,chosen,_,_,rfl⟩ := out
  have eq := Local.select_eq ds.group s b
  rw [Local.select,h,Option.bind_some,chosen,Option.map_some] at eq
  obtain ⟨r,hit,same⟩ := Option.map_eq_some_iff.mp eq.symm
  have mem := List.mem_of_mem_head? hit
  simp only [Local.view,Local.Choice.view,Prod.mk.injEq] at same
  obtain ⟨_,ty,n,w⟩ := same
  refine ⟨r,?_,?_,ty,n⟩
  · rw [Rec.Module.infer,Block.pruned_eq]
    exact mem
  · change r.Offers a.witness
    rw [← w]
    exact (Local.client ds.group s b).witnessed mem

theorem direct_safe (out : direct ds s b = some p) (depth) :
    (p.run depth).Safe p.output.Accepts := by
  obtain ⟨r,mem,_,ty,_⟩ := direct_witness out
  have safe := ((scalarModule ds s b).safe mem depth).safe
  rw [← direct_execution out mem] at safe
  generalize h : p.run depth = result at safe ⊢
  cases result with
  | timeout => trivial
  | stuck => contradiction
  | ok v =>
    change r.report.Supports (.scalar v) at safe
    obtain ⟨_,bare,typed⟩ := safe.2 (fun _ : Unit => .bottom) (fun _ => .bottom)
    apply (Scalar.accepts_iff (proper bare) p.output v).mpr
    rw [← ty]
    exact typed.2

end Fresh.Mono
