import Yulang.WindowByteHigher

/-!
# Slot lookup retains full values

The relation on two captured values compares the entire semantic object,
including the complete saved continuation and closure environment.
Equality of the displayed tags alone would not support later calls.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Higher

open Byte (PC)
open Image (Word)
open Physical hiding Item Work Pulse Runtime State Feed Env
open Physical.Eager (BareItem BareEnv BareWork Inputs BareTurns)

variable {n : Nat} {Key : Type}

def Values (x : Physical.Item n Key) (y : Item n Key) :=
  BareItem x ∧ x.Valid ∧ x.read = y.tree.read

def Jobs (x : Physical.Work n Key) (y : Work n Key) :=
  BareWork x ∧ Physical.Pair x y

def Arguments (xs : Physical.Env n Key) (ys : Env n Key) :=
  BareEnv xs ∧ Agreement xs ys

abbrev DirectSlot (n : Nat) (Key : Type) := Slot (Physical.Item n Key) (Physical.Work n Key)
abbrev CodeSlot (n : Nat) (Key : Type) := Slot (Item n Key) (Work n Key)

inductive Slots : DirectSlot n Key → CodeSlot n Key → Prop where
  | strict {a b} : Values a b → Slots (.inl a) (.inl b)
  | delayed {a b} : Jobs a b → Slots (.inr a) (.inr b)

def Store (xs : List (DirectSlot n Key)) (ys : List (CodeSlot n Key)) :=
  ∀ i : Nat, Option.Rel Slots xs[i]? ys[i]?

theorem Store.nil : Store (n := n) (Key := Key) [] [] := by
  intro i; simp

variable {xs : List (DirectSlot n Key)} {ys : List (CodeSlot n Key)}

theorem Store.cons {a : DirectSlot n Key} {b : CodeSlot n Key} (x : Slots a b)
    (h : Store xs ys) : Store (a::xs) (b::ys) := by
  intro i
  cases i with
  | zero => exact .some x
  | succ i => exact h i

theorem Values.ready {x : Physical.Item n Key} {y : Item n Key} (rep : Values x y) :
    Jobs (.value x) (.value y) :=
  ⟨.value rep.1,.value rep.2.1,by
    rw [Physical.Work.read,Work.tree,Windows.Work.read,rep.2.2]⟩

def Pairing (x : Option (Physical.Feed n Key)) (y : Option (Feed n Key)) :=
  Inputs x ∧ Trace.Aligned x y

def Schedules (xs : List (Turn (Physical.Item n Key) (Physical.Work n Key)))
    (ys : List (Turn (Item n Key) (Work n Key))) :=
  BareTurns (xs.map physicalTurn) ∧ Trace.Schedule (xs.map physicalTurn) (ys.map logicalTurn)

variable [DecidableEq Key] (R : Physical.Runtime n Key)

theorem lift_job {x : DirectSlot n Key} {y : CodeSlot n Key} (h : Slots x y) :
    Jobs (job (physical R) x) (job (logical R.table) y) := by
  cases h with
  | strict v => exact v.ready
  | delayed j => exact j

theorem bind_pairs (h : Store xs ys) (is : List Nat) :
    Option.Rel Arguments (bindings (physical R) xs is) (bindings (logical R.table) ys is) := by
  induction is with
  | nil =>
    exact .some ⟨.nil,by simp [Agreement,EnvValid]⟩
  | cons i is ih =>
    rw [bindings,bindings]
    rcases options (h i) with ⟨a,b⟩ | ⟨_,_,a,b,rep⟩ <;> rw [a,b]
    · exact .none
    · rcases options ih with ⟨c,d⟩ | ⟨_,_,c,d,args⟩ <;> rw [c,d]
      · exact .none
      · have job := lift_job R rep
        exact .some ⟨.cons job.1 args.1,.cons job.2 args.2⟩

omit [DecidableEq Key] in
theorem Pairing.none : Pairing (n := n) (Key := Key) none none := by
  simp [Pairing,Inputs,Trace.Aligned,Trace.Good]

omit [DecidableEq Key] in
theorem Pairing.answer {x : Physical.Item n Key} {y : Item n Key} (rep : Values x y) :
    Pairing (some (.answer x)) (some (.answer y)) := by
  simp [Pairing,Inputs,Eager.BareFeed,Trace.Aligned,Trace.Good,FeedValid,
    Physical.decode,Windows.decode,intent,rep.1,rep.2.1,rep.2.2]

omit [DecidableEq Key] in
theorem Pairing.calls {x : Physical.Work n Key} {y : Work n Key} (rep : Jobs x y) :
    Pairing (some (.callResult x)) (some (.callResult y)) ∧
    Pairing (some (.callPayload x)) (some (.callPayload y)) ∧
    Pairing (some (.callResume x)) (some (.callResume y)) := by
  simp [Pairing,Inputs,Eager.BareFeed,Trace.Aligned,Trace.Good,FeedValid,
    Physical.decode,Windows.decode,intent,rep.1,rep.2.1,rep.2.2]

theorem input_pairs (h : Store xs ys) (i : Option (Action Nat Nat)) :
    Option.Rel Pairing (input (physical R) xs i) (input (logical R.table) ys i) := by
  cases i with
  | none => exact .some .none
  | some a =>
    cases a with
    | answer i =>
      rw [input,input]
      rcases options (h i) with ⟨a,b⟩ | ⟨_,_,a,b,rel⟩ <;> rw [a,b]
      · exact .none
      · cases rel with
        | strict v => exact .some (.answer v)
        | delayed => exact .none
    | callResult i | callPayload i | callResume i =>
      rw [input,input]
      rcases options (h i) with ⟨a,b⟩ | ⟨_,_,a,b,rel⟩ <;> rw [a,b]
      · exact .none
      · have pair := Pairing.calls (lift_job R rel)
        first | exact .some pair.1 | exact .some pair.2.1 | exact .some pair.2.2

theorem action_pairs (h : Store xs ys) (ts : List (Nat × Option (Action Nat Nat))) :
    Option.Rel Schedules (actions (physical R) xs ts) (actions (logical R.table) ys ts) := by
  induction ts with
  | nil => exact .some ⟨by simp [BareTurns],.nil⟩
  | cons hd rest ih =>
    obtain ⟨m,i⟩ := hd
    rw [actions,actions]
    rcases options (input_pairs R h i) with ⟨a,b⟩ | ⟨x,y,a,b,pair⟩ <;> rw [a,b]
    · exact .none
    · rcases options ih with ⟨c,d⟩ | ⟨_,_,c,d,tails⟩ <;> rw [c,d]
      · exact .none
      · refine .some ⟨?_,.cons pair.2 tails.2⟩
        intro t mem
        rcases List.mem_cons.mp mem with rfl | tail
        · exact pair.1
        · exact tails.1 _ tail

theorem consume_eq (p : PC n Key Word) {us : Physical.Env n Key} {vs : Env n Key}
    {as bs} (args : Arguments us vs) (ts : Schedules as bs) :
    (physical R).consume p us as = (logical R.table).consume p vs bs := by
  have ready : Eager.Ready (some (Trace.start R p us)) := by
    rintro _ h; cases h; exact Eager.start_bare _ _ args.1
  dsimp only [physical,logical]
  rw [Eager.direct_measure R _ ready ts.1]
  exact Trace.measure_eq R ts.2 (.some (Trace.start_related _ _ args.2))

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Higher
