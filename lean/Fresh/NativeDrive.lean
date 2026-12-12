import Fresh.NativeLoop

/-! Glue for the direct branches. Only a chain pushes an explicit
    continuation. None requests a restart from the original entry. -/
namespace Fresh.Mono.Native
open Fresh.Effect.Branch.Regular.Nested.Args.Source
open Link

def attempt (f : Fetch) (d pc : Nat) (x : Int) (s : Pending) : Option (Outcome Int) :=
  if _ok : fits x then
    match _h : jump f d pc x with
    | .retry => none
    | .timeout => some .timeout
    | .ret w => match s with
      | [] => some (.ok w)
      | (i,k)::rest => attempt f k i w rest
    | .chain i j k w => attempt f k i w ((j,k)::s)
  else none
termination_by weight d + reserve s
decreasing_by
  all_goals
    have eq := jump_exact f d pc x [] _ok
    rw [_h,Exit.Agrees] at eq
    simp only [reserve] at *
    omega

theorem attempt_exact (f d pc x s) {v} (hit : attempt f d pc x s = some v) :
    dispatch f d pc x s = v := by
  induction d,pc,x,s using attempt.induct f with
  | case6 => rename_i no; rw [attempt,dite_eq_right no] at hit; contradiction
  | case1 =>
    rename_i ok h
    rw [attempt,dite_eq_left ok] at hit
    split at hit <;> rename_i eq <;> rw [h] at eq <;> contradiction
  | case2 =>
    rename_i d pc x s ok h
    have a := jump_exact f d pc x s ok
    rw [h] at a
    rw [attempt,dite_eq_left ok] at hit
    split at hit <;> rename_i eq <;> rw [h] at eq <;> cases eq
    simp only [Option.some.injEq] at hit
    exact Eq.trans a hit
  | case3 =>
    rename_i d pc x ok w h
    have a := jump_exact f d pc x [] ok
    rw [h] at a
    rw [attempt,dite_eq_left ok] at hit
    split at hit <;> rename_i eq <;> rw [h] at eq <;> cases eq
    simp only [Option.some.injEq] at hit
    exact a.2.2.trans hit
  | case4 =>
    rename_i d pc x ok w h i k rest ih
    have a := jump_exact f d pc x ((i,k)::rest) ok
    rw [h] at a
    rw [attempt,dite_eq_left ok] at hit
    split at hit <;> rename_i eq <;> rw [h] at eq <;> cases eq
    exact a.2.2.trans (ih hit)
  | case5 =>
    rename_i d pc x s ok i j k w h ih
    have a := jump_exact f d pc x s ok
    rw [h] at a
    rw [attempt,dite_eq_left ok] at hit
    split at hit <;> rename_i eq <;> rw [h] at eq <;> cases eq
    exact a.2.2.trans (ih hit)

def run (f : Fetch) (d pc : Nat) (x : Int) :=
  match attempt f d pc x [] with
  | none => dispatch f d pc x []
  | some v => v

theorem run_exact (f d pc x) : run f d pc x = dispatch f d pc x [] := by
  rw [run]
  cases h : attempt f d pc x [] with
  | none => rfl
  | some v => exact (attempt_exact _ _ _ _ _ h).symm

def invoke (m : Dense) (entry depth : Nat) (v : Value) : Outcome Value :=
  match m.entries[entry]? with
  | none => .stuck
  | some a => a.run (run m.fetch depth) v

theorem invoke_exact (m e d v) : invoke m e d v = m.run e d v := by
  have eq : run m.fetch d = fun i x => dispatch m.fetch d i x [] :=
    funext fun i => funext fun x => run_exact ..
  rw [invoke,Dense.run,eq]
  cases m.entries[e]? <;> rfl

def executeClient (p : ScalarProgram) (depth : Nat) :=
  let m := p.program.image.load
  execute (fun i => invoke m i depth) 0 p.captured p.body

theorem client_exact (p d) : executeClient p d = p.run d := by
  simp only [executeClient,ScalarProgram.run,funext (fun i => funext (invoke_exact p.program.image.load i d))]

theorem source {ds s b p} (out : Compact.compile ds s b = some p)
    {r} (mem : r ∈ (scalarModule ds s b).infer) (depth) :
    observe (executeClient p depth) = (scalarModule ds s b).run r depth := by
  rw [Compact.compile_eq] at out
  rw [client_exact,fast_execution out mem]

theorem safe {ds s b p} (out : Compact.compile ds s b = some p) (depth) :
    (executeClient p depth).Safe p.output.Accepts := by
  rw [Compact.compile_eq] at out
  rw [client_exact]
  exact fast_safe out depth

end Fresh.Mono.Native
