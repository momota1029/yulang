import Yulang.WindowByteHigherSlots

/-!
# End-to-end check for constructed inputs

Provider observations, extraction success, feed acceptance, the whole
consumer log and all charged reads agree between the two drivers.
The measured arrays, chosen commands and observed fields still cross a
hand-written Rust serialization boundary. No claim of reconstructing
a closure or resumption from its printed tag is used.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Higher

open Byte (PC)
open Image (Word)
open Physical hiding Item Work Pulse Runtime State Feed Env

variable {n : Nat} {Key : Type}

theorem selected (kind : Pick) {p : Physical.Pulse n Key} {q : Pulse n Key}
    (bare : Eager.BarePulse p) (eq : Trace.Matches p q) :
    Option.Rel Values (captured kind p) (claimed kind q) := by
  obtain ⟨valid,same⟩ := eq
  cases p <;> cases q <;> simp only [Physical.Pulse.read,Pulse.tree,Windows.Pulse.read]
    at same <;> try contradiction
  all_goals cases kind <;> try exact .none
  · exact .some ⟨bare,valid,Head.done.inj same⟩
  · exact .some ⟨bare.1,valid.1,(Head.request.inj same).2.1⟩

variable [DecidableEq Key] (R : Physical.Runtime n Key)

theorem provider (kind : Pick) (p : PC n Key Word) (m : Nat)
    {xs : Physical.Env n Key} {ys : Env n Key} (pair : Arguments xs ys) :
    let a := (physical R).collect kind p xs m
    let b := (logical R.table).collect kind p ys m
    a.1 = b.1 ∧ Option.Rel Values a.2 b.2 := by
  have rep := Trace.start_related R p pair.2
  have clean := Eager.start_bare R p pair.1
  obtain ⟨old,bill,_⟩ := Trace.drive_spec R m rep
  have new := Eager.direct_drive R m clean (t := Trace.start R p xs) rfl
  have same : Trace.Matches (Eager.drive R Eager.direct m (Trace.start R p xs)).1
      (Control.drive R.table m (Replay.start R.table p ys)).1 := by
    rw [new]
    exact ⟨(Eager.pulse_valid _).mpr old.1,(Eager.pulse_read _).trans old.2⟩
  dsimp only [physical,logical]
  refine ⟨?_,selected kind (Eager.bare_drive R m clean).1 same⟩
  rw [Trace.inspect_eq same,new]
  exact congrArg (Sample.mk _) bill

theorem provide_eq (t : Trial n Key) (src : List (Source n Key))
    {xs : List (DirectSlot n Key)} {ys : List (CodeSlot n Key)} (h : Store xs ys) :
    provide (physical R) t src xs = provide (logical R.table) t src ys := by
  induction src generalizing xs ys with
  | nil =>
    rw [provide,provide]
    rcases options (bind_pairs R h t.bindings) with ⟨a,b⟩ | ⟨u,v,a,b,pair⟩ <;> rw [a,b]
    · rfl
    · rcases options (action_pairs R h t.turns) with ⟨c,d⟩ | ⟨_,_,c,d,ts⟩ <;> rw [c,d]
      · rfl
      · exact congrArg (fun z => Report.mk [] (some z)) (consume_eq R _ pair ts)
  | cons src rest ih =>
    cases src with
    | word w => exact ih (.cons (.strict ⟨.leaf,.leaf,by
        simp only [physical,logical,Physical.Item.read,Item.tree,Windows.Item.read]⟩) h)
    | external w => exact ih (.cons (.strict ⟨.external,.external,by
        simp only [physical,logical,Physical.Item.read,Item.tree,Windows.Item.read]⟩) h)
    | abort => exact ih (.cons (.strict ⟨.abort,.abort,by
        simp only [physical,logical,Physical.Item.read,Item.tree,Windows.Item.read]⟩) h)
    | delay p indices =>
      rw [provide,provide]
      rcases options (bind_pairs R h indices) with ⟨a,b⟩ | ⟨_,_,a,b,pair⟩ <;> rw [a,b]
      · exact ih (.cons (.delayed ⟨.code pair.1,Agreement.code p pair.2⟩) h)
    | obtain kind p indices m =>
      rw [provide,provide]
      rcases options (bind_pairs R h indices) with ⟨a,b⟩ | ⟨_,_,a,b,pair⟩ <;> rw [a,b]
      · obtain ⟨seen,result⟩ := provider R kind p m pair
        dsimp only
        rw [seen]
        rcases options result with ⟨c,d⟩ | ⟨_,_,c,d,rep⟩ <;> rw [c,d]
        · dsimp only
          rw [ih (.cons (.strict rep) h)]

theorem report_eq (t : Trial n Key) :
    report (physical R) t = report (logical R.table) t := provide_eq _ _ _ .nil

theorem certified (t : Trial n Key) (actual : Report Key) :
    check R.table t actual ↔ actual = report (physical R) t := by
  rw [check,decide_eq_true_eq,report_eq,eq_comm]

theorem faithful (table : Runtime n Key) {t : Trial n Key} {actual : Report Key}
    (ok : check table t actual) (other : Report Key) :
    check table t other ↔ other = actual := by
  rw [check,decide_eq_true_eq,of_decide_eq_true ok,eq_comm]

/-- Change one fetch charge, preferring an earlier producer when
available. An empty report instead changes setup success. -/
def extraRead (r : Report Key) : Report Key :=
  match r.providers,r.body with
  | p :: ps,b => ⟨{p with fetches := p.fetches + 1} :: ps,b⟩
  | [],some (m::ms) => ⟨[],some (Replay.extraRead (m::ms))⟩
  | [],some [] => ⟨[],none⟩
  | [],none => ⟨[],some []⟩

/-- Flip the acceptance bit of the first exchange. An unavailable
exchange instead changes the presence of the consumer trace. -/
def wrongFeed (r : Report Key) : Report Key :=
  match r.body with
  | some (m::ms) => ⟨r.providers,some ({m with seen :=
      {m.seen with continues := !m.seen.continues}} :: ms)⟩
  | some [] => ⟨r.providers,none⟩
  | none => ⟨r.providers,some []⟩

theorem detects (table : Runtime n Key) {t : Trial n Key} {actual : Report Key}
    (ok : check table t actual) :
    ¬ check table t (extraRead actual) ∧ ¬ check table t (wrongFeed actual) := by
  rw [faithful _ ok,faithful _ ok]
  obtain ⟨ps,b⟩ := actual
  constructor
  · cases ps with
    | cons p ps =>
      intro h
      exact Nat.succ_ne_self _ (congrArg Sample.fetches (List.cons.inj (Report.mk.inj h).1).1)
    | nil =>
      cases b with
      | none => simp [extraRead]
      | some ms =>
        cases ms with
        | nil => simp [extraRead]
        | cons =>
          intro h
          have m := (List.cons.inj (Option.some.inj (Report.mk.inj h).2)).1
          exact Nat.succ_ne_self _ (congrArg Replay.Measurement.fetches m)
  · cases b with
    | none => simp [wrongFeed]
    | some ms =>
      cases ms with
      | nil => simp [wrongFeed]
      | cons m ms =>
        intro h
        have eq := (List.cons.inj (Option.some.inj (Report.mk.inj h).2)).1
        have same : (!m.seen.continues) = m.seen.continues :=
          congrArg (fun z => z.seen.continues) eq
        cases e : m.seen.continues <;> simp [e] at same

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Higher
