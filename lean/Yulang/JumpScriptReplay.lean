import Yulang.JumpControl

/-!
# Checking script traces from the actual initialized machine

Each event names the actual control PC. Only Eval supplies a sample.
A normal execution has one additional event at the final end check.
The checker reconstructs the cells, checking each recorded snapshot
against them, then compares the entire final store including its word
representations. A prefix of successful evaluations remains visible on
abort or timeout. Host filtering and effects are deliberately external.
-/
namespace Yulang.Jump.VM.Script
open Fresh.Interval.UnionFlow (Value Outcome)
open Fresh.WordMachine (Word pack unpack)
open Replay (Sample sample)

abbrev Mark := Nat × Option Sample

def event (p : Program) (m : Mark) : Option (Nat × Value) :=
  match m.2 with
  | some a => match a.out with
    | .ok v => some (a.body-p.first,v)
    | _ => none
  | none => none

def answer (p : Program) (b : Nat) (s : State) (m : Mark) : Option Outcome :=
  match p.code[s.pc]?, m.2 with
  | some (.eval i), some a =>
    if a.body == p.first + i && a.budget == b &&
        decide ((a.cells.map unpack).toList = s.cells.toList) && sample p.rows a
    then some a.out else none
  | some (.eval _), none => none
  | _, none => some (.ok (.bit false))
  | _, _ => none

def advance (p : Program) (budget : Nat) (s : State) (m : Mark) : Option State :=
  if s.stop.isNone && s.pc == m.1 then
    (answer p budget s m).bind (perform p s)
  else none

def replay (p : Program) (budget : Nat) : State → List Mark → Option State
  | s, [] => some s
  | s, m::ms => (advance p budget s m).bind (fun t => replay p budget t ms)

local instance : DecidableEq Word := by
  intro x y
  cases x <;> cases y
  case small.small a b => exact decidable_of_iff (a = b) ⟨congrArg Word.small,Word.small.inj⟩
  case bit.bit a b => exact decidable_of_iff (a = b) ⟨congrArg Word.bit,Word.bit.inj⟩
  case boxed.boxed a b => exact decidable_of_iff (a = b) ⟨congrArg Word.boxed,Word.boxed.inj⟩
  all_goals exact isFalse (fun h => nomatch h)

def matched (p : Program) (budget : Nat) (ms : List Mark) (result : Outcome) (cells : Array Word) :=
  match replay p budget (startState p) ms with
  | some s => decide (s.stop = some result) && decide ((s.cells.map pack).toList = cells.toList)
  | none => false

variable {p : Program} {b : Nat} {s t : State} {m : Mark} {out : Outcome}
private def Expected (p : Program) (m : Mark) (code : Option Step) (r : Outcome) :=
  match code, r with
  | some (.eval i), .ok v => event p m = some (i,v)
  | _,_ => event p m = none


private theorem response_ok (ok : check p = true) (h : answer p b s m = some out) :
    Responds p b s out .packed ∧
    Expected p m p.code[s.pc]? out := by
  unfold answer at h
  unfold Responds Expected event
  split at h
  · rename_i i a op hit
    split at h
    · rename_i cond
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at cond
      obtain ⟨⟨⟨id,depth⟩,eq⟩,sampled⟩ := cond
      have obs := (Replay.observed (Bool.and_eq_true_iff.mp ok).1 sampled).2.1
      obtain rfl := Option.some.inj h
      have values : a.cells.map unpack = s.cells := by
        simpa only [Array.toArray_toList] using congrArg List.toArray eq
      have canonical : s.cells.map pack = a.cells := by
        unfold sample at sampled
        split at sampled
        · have c := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp sampled).1).2
          rw [← values]
          simpa only [Array.toArray_toList] using congrArg List.toArray (of_decide_eq_true c)
        contradiction
      rw [op,hit]
      constructor
      · simp only [Eval,canonical,← depth,← id]
        exact ⟨_,obs⟩
      · cases e : a.out <;> simp [id,e]
    contradiction
  · contradiction
  · rename_i op he
    have e := Option.some.inj h
    subst out
    cases eq : p.code[s.pc]? with
    | none => simp [op]
    | some instr =>
      cases instr <;> simp_all
  · contradiction

private theorem advanced (ok : check p = true) (h : advance p b s m = some t) :
    Tick p b .packed s t ∧ t.events = (event p m).toList ++ s.events := by
  unfold advance at h
  split at h
  · rename_i guard
    obtain ⟨out,respond,exec⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨valid,emit⟩ := response_ok ok respond
    refine ⟨⟨Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp guard).1,out,valid,exec⟩,?_⟩
    unfold perform at exec
    split at exec
    · rename_i pc
      split at exec <;> cases exec
      simp [Expected,pc] at emit; simp [emit]
    · rename_i i pc
      simp only [Expected,pc] at emit
      split at exec
      · split at exec <;> cases exec
        simp [emit]
      · contradiction
      · cases exec
        cases out <;> simp_all
    · rename_i to src pc
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp exec
      obtain ⟨_,_,put⟩ := Option.bind_eq_some_iff.mp rest
      split at put <;> cases put
      simp [Expected,pc] at emit; simp [store,emit]
    · rename_i i d pc
      split at exec <;> cases exec
      simp [Expected,pc] at emit; simp [emit]
    · rename_i d pc
      cases exec
      simp [Expected,pc] at emit; simp [emit]
  contradiction

theorem replay_sound (ok : check p = true) {ms : List Mark} {n : Nat}
    (h : replay p b s ms = some t) (initial : Path p b .packed n s) :
    Path p b .packed (n + ms.length) t ∧
    t.events.reverse = s.events.reverse ++ ms.filterMap (event p) := by
  induction ms generalizing s n with
  | nil =>
    cases h
    exact ⟨initial,by simp⟩
  | cons a ms ih =>
    obtain ⟨u,step,remaining⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨next,emit⟩ := advanced ok step
    obtain ⟨path,events⟩ := ih remaining (.step initial next)
    refine ⟨by simpa [Nat.add_right_comm,← Nat.add_assoc] using path,?_⟩
    rw [events,emit]
    cases h' : event p a <;> simp [h']

/-- A successful measurement is an actual common execution from
the blank store. Cells are reconstructed solely by the transitions;
the supplied snapshots serve as checks, never initial assumptions. -/
theorem observed (ok : check p = true) {ms : List Mark} {final : Array Word}
    (evidence : matched p b ms out final = true) :
    ∃ s, s.stop = some out ∧ s.cells.map pack = final ∧
      s.events.reverse = ms.filterMap (event p) ∧
      Valid p s ∧ ∀ engine, Path p b engine ms.length s := by
  unfold matched at evidence
  split at evidence
  · rename_i state run
    obtain ⟨path,events⟩ := replay_sound ok run .first
    obtain ⟨valid,both⟩ := synchronized ok path
    obtain ⟨result,cells⟩ := Bool.and_eq_true_iff.mp evidence
    refine ⟨state,of_decide_eq_true result,?_,?_,valid,?_⟩
    · simpa only [Array.toArray_toList] using congrArg List.toArray (of_decide_eq_true cells)
    · simpa [startState] using events
    · simpa using both
  contradiction

end Yulang.Jump.VM.Script
