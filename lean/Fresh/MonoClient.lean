import Fresh.MonoEntry

namespace Fresh.Mono
open Fresh.Effect.Branch.Regular.Nested.Args.Source
open Link Link.Rec Interval

open Defaults

/-- The client contains neither a method plan nor a signature
    lookup. Each invocation has a concrete callee and convention. -/
inductive Client (fs : Functions) where
  | result (name : Nat)
  | letVal (name : Nat) (rhs : Term) (body : Client fs)
  | call (name : Nat) (fn : Fin fs.length) (args : Arguments) (body : Client fs)
  | apply (name fn : Nat) (arg : Term) (body : Client fs)
  | invoke (name : Nat) (entry : Entry) (arg : Term) (body : Client fs)

variable {fs : Functions}

def lower : Link.Uses fs → Route → Option (Client fs)
  | .result x, [] => some (.result x)
  | .result _, _ :: _ => none
  | .letVal x rhs b, r => (lower b r).map (.letVal x rhs ·)
  | .call x i args b, r => (lower b r).map (.call x i args ·)
  | .apply x fn arg b, r => (lower b r).map (.apply x fn arg ·)
  | .invoke _ _ _ _, [] => none
  | .invoke x i arg b, (j,s) :: r =>
    if i = j then (lower b r).map (.invoke x (specialize i s) arg ·) else none

theorem lowers {b : Link.Uses fs} {r} (mem : r ∈ b.routes) :
    ∃ c, lower b r = some c := by
  induction b generalizing r with
  | result =>
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨_,rfl⟩
  | letVal _ _ _ ih | call _ _ _ _ ih | apply _ _ _ _ ih =>
    obtain ⟨c,h⟩ := ih mem
    rw [lower,h]
    exact ⟨_,rfl⟩
  | invoke =>
    rename_i ih
    obtain ⟨s,r,m,rfl⟩ := (Link.Uses.invoke_routes ..).mp mem
    obtain ⟨c,h⟩ := ih m
    rw [lower,ite_eq_left rfl,h]
    exact ⟨_,rfl⟩

def Client.interpret (f : Nat → Entry → Value → Outcome Value) (idx : Nat) (env : Store) (s : Frame) : Client fs → Tree (Option Returned)
  | .result i => .lift ((s i).map some)
  | .letVal x rhs b => (Tree.lift (rhs.run (store s))).bind fun v =>
    b.interpret f idx env (save s x (.scalar v))
  | .call x i args b => ((fs.get i).invoke env (store s) args).bind fun ret =>
    b.interpret f idx env (save s x ret)
  | .apply x fn arg b =>
    (Tree.lift (do
      let g ← s fn
      let v ← arg.run (store s)
      g.apply v)).bind fun next => b.interpret f idx env (save s x next)
  | .invoke x entry arg b => (Tree.lift (arg.run (store s))).bind fun v =>
    match f idx entry v with
    | .timeout => .done none
    | .stuck => .fail
    | .ok w => b.interpret f (idx+1) env (save s x (.scalar w))

def Client.run (f : Machine) (env : Store) (s : Frame) (c : Client fs) :=
  c.interpret (fun _ a => a.run f) 0 env s

theorem lower_at {b : Link.Uses fs} {r c} (ok : lower b r = some c) (f env s) (idx : Nat) :
    c.interpret (fun _ a => a.run f) idx env s =
      b.specialize (fun i sig => (specialize i sig).run f) env s r := by
  induction b generalizing s r c idx with
  | result =>
    cases r with
    | nil => cases ok; rfl
    | cons => contradiction
  | letVal _ _ _ ih | call _ _ _ _ ih | apply _ _ _ _ ih =>
    rw [lower] at ok
    obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    simp only [Client.interpret,Link.Uses.specialize,ih h]
  | invoke x i arg b ih =>
    cases r with
    | nil => contradiction
    | cons p r =>
      obtain ⟨j,sig⟩ := p
      rw [lower] at ok
      split at ok
      next eq =>
        obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp ok
        simp only [Client.interpret,Link.Uses.specialize,eq,↓reduceIte,ih h]
        rfl
      · contradiction

theorem lower_eq {b : Link.Uses fs} {r c} (ok : lower b r = some c) (f env s) :
    c.run f env s =
      b.specialize (fun i sig => (specialize i sig).run f) env s r :=
  lower_at ok f env s 0

end Fresh.Mono
