import Yulang.JumpOperand

/-!
# Calls, returns, and suspended callers

A body ID identifies a body with its active entry. The shared resolver
looks up the slot in that entry and (for SWITCH) selects on the
argument's kind. It may fail. It supplies only the address, never a
callee result. All callees step in the same machine.

Depth is represented by its predecessor: active frames always have
at least one unit. Saving the caller also saves the budget for its
siblings. Omitting a physical frame does not save a unit of depth.
-/

namespace Yulang.Jump.VM
open Fresh.Interval.UnionFlow (Value Outcome)
open Fresh.WordMachine (Word pack roundtrip)

abbrev Resolver := Nat → Nat → Fresh.Base → Option Nat
abbrev Renaming := Nat → Nat → Nat
abbrev Aligned := Nat → Nat → Prop

structure Frame where
  body : Nat
  pc : Nat
  base : Nat
  budget : Nat

structure State (α : Type) where
  top : Frame
  stack : Array α
  saved : List Frame

inductive Status (α : Type) where
  | live (s : State α)
  | done (out : Outcome)

variable {α : Type}

def finish (b : Backend α) (resolve : Resolver) (s : State α) : Move α → Status α
  | .fail e => .done e
  | .go pc vs => .live { s with top.pc := pc, stack := vs }
  | .leave v =>
    match s.saved with
    | [] => .done (.ok (b.decode v))
    | caller :: rest =>
      let prefixStack := s.stack.pop.extract 0 s.top.base
      .live ⟨caller,prefixStack.push v,rest⟩
  | .enter pc slot omitCaller =>
    match s.top.budget with
    | 0 => .done .timeout
    | fuel + 1 =>
      match s.stack.back? with
      | none => .done .stuck
      | some v =>
        match resolve s.top.body slot (b.decode v).kind with
        | none => .done .stuck
        | some dest =>
          if omitCaller then
            let prefixStack := s.stack.pop.extract 0 s.top.base
            .live ⟨⟨dest,0,s.top.base,fuel⟩,prefixStack.push v,s.saved⟩
          else
            .live ⟨⟨dest,0,s.stack.size-1,fuel⟩,s.stack,{s.top with pc} :: s.saved⟩

def Frame.rename (ρ : Renaming) (f : Frame) := { f with pc := ρ f.body f.pc }

def State.translate (ρ : Renaming) (s : State Value) : State Word :=
  ⟨s.top.rename ρ,s.stack.map pack,s.saved.map (Frame.rename ρ)⟩

def Status.translate (ρ : Renaming) : Status Value → Status Word
  | .done out => .done out
  | .live s => .live (s.translate ρ)

theorem finish_eq {ρ : Renaming} (entry : ∀ j, ρ j 0 = 0)
    (resolve : Resolver) (s : State Value) (m : Move Value) :
    finish words resolve (s.translate ρ) (m.packAt (ρ s.top.body)) =
      (finish plain resolve s m).translate ρ := by
  cases m with
  | fail | go => rfl
  | leave v =>
    cases h : s.saved <;>
      simp [finish,State.translate,Status.translate,Frame.rename,Move.packAt,
        h,words,plain,roundtrip]
  | enter pc slot omitCaller =>
    simp only [finish,State.translate,Move.packAt,Frame.rename,Array.back?_map,words,plain]
    cases s.top.budget with
    | zero => rfl
    | succ n =>
      cases s.stack.back? with
      | none => rfl
      | some v =>
        simp only [Option.map_some,roundtrip,id_eq]
        cases resolve s.top.body slot v.kind with
        | none => rfl
        | some j =>
          cases omitCaller <;> simp [Status.translate,State.translate,Frame.rename,entry]

def State.Ready (P : Aligned) (s : State α) : Prop :=
  P s.top.body s.top.pc ∧ ∀ f ∈ s.saved, P f.body f.pc

def Status.Ready (P : Aligned) : Status α → Prop
  | .done _ => True
  | .live s => s.Ready P

def Move.Ready (P : Nat → Prop) : Move α → Prop
  | .go pc _ | .enter pc .. => P pc
  | .leave _ | .fail _ => True

theorem finish_ready {P : Aligned} (entry : ∀ j, P j 0)
    {s : State α} (hs : s.Ready P) {m : Move α} (hm : m.Ready (P s.top.body))
    (b : Backend α) (resolve : Resolver) :
    (finish b resolve s m).Ready P := by
  cases m with
  | fail => trivial
  | go => exact ⟨hm,hs.2⟩
  | leave v =>
    cases h : s.saved with
    | nil => simp [finish,h,Status.Ready]
    | cons f rest =>
      simp only [finish,h,Status.Ready,State.Ready]
      exact ⟨hs.2 f (by simp [h]),fun g hg => hs.2 g (by simp [h,hg])⟩
  | enter pc slot omitCaller =>
    rw [finish]
    split; · trivial
    split; · trivial
    split; · trivial
    cases omitCaller
    · refine ⟨entry _,?_⟩
      intro f hf
      simp only [List.mem_cons] at hf
      rcases hf with rfl|h
      · exact hm
      · exact hs.2 _ h
    · exact ⟨entry _,hs.2⟩

def Command.Ready (P : Nat → Prop) (p : Nat) : Command α → Prop
  | .ret => True
  | .jump d => P d
  | .test d => P p ∧ P d
  | _ => P p

theorem execute_ready {P : Nat → Prop} (cells s : Array Value) (base p : Nat)
    (cmd : Command Value) (ok : cmd.Ready P p) :
    (execute plain cells s base p cmd).Ready P := by
  have emitted {p : Nat} (h : P p) (v : Outcome) (xs : Array Value) :
      (emit id p xs v).Ready P := by cases v <;> first | exact h | trivial
  cases cmd with
  | jump | invoke => exact ok
  | get => rw [execute]; split; · exact ok
           trivial
  | unary => rw [execute]; split; · exact emitted ok _ _
             trivial
  | binary => rw [execute]; split; · exact emitted ok _ _
              trivial
  | ret => rw [execute]; split <;> trivial
  | test d =>
    rw [execute]
    split
    · rename_i cond _; cases cond
      · exact ok.2
      · exact ok.1
    trivial
  | pair x y op =>
    rw [execute,pair]
    cases read cells s base x with
    | none => trivial
    | some v =>
      simp only [Option.bind_eq_bind,Option.bind_some]
      cases after cells s base v y with
      | none => trivial
      | some w => exact emitted ok _ _

end Yulang.Jump.VM
