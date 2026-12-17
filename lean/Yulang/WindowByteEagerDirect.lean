import Yulang.WindowByteEagerData

/-!
# No pending jobs in direct execution

Every instruction and interaction preserves the runtime data fragment.
The fast entry `direct` may therefore skip the compatibility operation
even after a call to a saved or externally supplied continuation.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical.Eager

open Image (Word truth)
open Byte (Op Addr)
open Trace (Jump Plan Turn)

variable {n : Nat} {Key : Type}
variable {s : Stack n Key} {v : Item n Key} {k : Saved n Key}
    {x : Work n Key} {f : Cell n Key}

theorem bare_enter (e : Op n Key Word (Addr n Key Word))
    {env : Env n Key} (h : BareEnv env) (vs : BareStack s) :
    BareState (enter env s e) := by
  cases e with
  | var i => exact ⟨h.get i,vs⟩
  | lit => exact ⟨.value .leaf,vs⟩
  | lam => exact ⟨.value (.closure h),vs⟩
  | emptyRecord => exact ⟨.value .emptyRecord,vs⟩
  | handler => exact ⟨.eval h,vs.delimiter (.handle h)⟩
  | boundary => exact ⟨.eval h,vs.delimiter .boundary⟩
  | _ => refine ⟨.eval h,vs.push ?_⟩; constructor <;> exact h

theorem bare_reply (vk : BareSaved k) (vv : BareItem v) (vs : BareStack s) :
    BareState (reply k v s) := ⟨.value vv,vs.restore vk⟩

theorem bare_lookup {v : Item n Key} (i : Nat) (h : BareItem v) :
    BareWork (((v.lookup i).map Work.value).getD .stuck) := by
  cases h with
  | record a b =>
    simp only [Item.lookup]; split
    · exact .value a
    · exact bare_lookup i b
  | _ => exact .stuck

variable (R : Runtime n Key)

theorem bare_invoke (vv : BareItem v) (vx : BareWork x) (vs : BareStack s) :
    BareState ((invoke v x s).run R) := by
  cases vv with
  | closure h => exact ⟨.eval (BareEnv.cons vx h),vs⟩
  | resume h => exact ⟨vx,vs.push (.resume h)⟩
  | abort => exact ⟨vx,vs.push .abort⟩
  | @external w =>
    cases w with
    | int i =>
      cases i with
      | ofNat i =>
        simp only [invoke,Jump.run,Jump.finish,Jump.need,Control.Demand.read]
        cases R.table.lib[i]? with
        | none => exact ⟨.stuck,vs⟩
        | some p => exact ⟨.code (BareEnv.cons vx (bare_globals R)),vs⟩
      | negSucc => exact ⟨.stuck,vs⟩
    | _ => exact ⟨.stuck,vs⟩
  | _ => exact ⟨.stuck,vs⟩

theorem bare_accept (vs : BareStack s) (vf : BareCell f) (vv : BareItem v) :
    BareState ((accept s f v).run R) := by
  cases vf with
  | group h => exact ⟨.code (BareEnv.cons (.value vv) h),vs⟩
  | apply h => exact bare_invoke R vv (.eval h) vs
  | letE h | handle h => exact ⟨.eval (BareEnv.cons (.value vv) h),vs⟩
  | branch a =>
    cases vv <;> try exact ⟨.stuck,vs⟩
    rw [accept]; split <;> exact ⟨.eval a,vs⟩
  | left h => exact ⟨.eval h,vs.push (.right vv)⟩
  | right h => exact ⟨.value (.pair h vv),vs⟩
  | fst | snd =>
    cases vv <;> first | exact ⟨.stuck,vs⟩ | exact ⟨.value (by assumption),vs⟩
  | first h => exact ⟨.eval h,vs.push (.rest vv)⟩
  | rest h => exact ⟨.value (.record h vv),vs⟩
  | field => exact ⟨bare_lookup _ vv,vs⟩
  | variant => exact ⟨.value (.variant vv),vs⟩
  | emit => exact ⟨.ask vv,vs⟩
  | boundary => exact ⟨.value vv,vs⟩
  | resume h => exact bare_reply h vv vs
  | abort =>
    cases vv <;> first | exact ⟨.stuck,vs⟩ | exact ⟨.abort,vs⟩

theorem bare_complete (vs : BareStack s) (vv : BareItem v) :
    BarePulse (execute R (complete v s)) := by
  unfold complete
  cases e : s.pop with
  | none => exact vv
  | some a =>
    obtain ⟨g,t⟩ := a
    obtain ⟨vg,vt⟩ := vs.pop e
    exact bare_accept R vt vg vv

def Ready (a : Option (State n Key)) : Prop := ∀ t, a = some t → BareState t

def Inputs (i : Option (Feed n Key)) : Prop := ∀ f, i = some f → BareFeed f

theorem bare_advance {h : Pulse n Key} {i : Option (Feed n Key)}
    (vh : BarePulse h) (vf : Inputs i) : Ready (advance R h i) := by
  intro y hit
  cases i with
  | none =>
    cases h <;> try contradiction
    cases hit; exact vh
  | some f =>
    have a := vf f rfl
    cases h <;> cases f <;> simp only [advance,respond,Option.map_some,Option.map_none,
      Option.some.injEq,reduceCtorEq] at hit <;> try contradiction
    all_goals subst y
    · exact bare_invoke R vh a .empty
    · exact bare_reply vh.2 a .empty
    · exact bare_invoke R vh.1 a .empty
    · exact bare_invoke R (.resume vh.2) a .empty

variable [DecidableEq Key]

theorem bare_node (vx : BareWork x) (vs : BareStack s) : BarePulse (execute R (node x s)) := by
  cases vx with
  | value h => exact bare_complete R vs h
  | ask h => exact bare_dispatch _ _ _ _ h .nil vs
  | eval h => exact bare_enter _ h vs
  | @code p env h =>
    simp only [node,execute,finish,Plan.need,Control.Demand.read]
    cases p.fetch with
    | finish => exact ⟨.eval h,vs⟩
    | group => exact ⟨.fix h,vs.push (.group h)⟩
  | fix h => exact ⟨.eval (BareEnv.cons (.fix h) h),vs⟩
  | stuck => trivial
  | abort =>
    rw [node]; split <;> trivial

variable {u t : State n Key}

theorem bare_schedule (h : BareState u) : schedule u = direct u := by
  rw [schedule,bare_normalize h]

theorem bare_loop (m acc : Nat) (h : BareState u) :
    BarePulse (loop R direct m u acc).1 ∧
    loop R direct m u acc = loop R schedule m u acc := by
  induction m generalizing acc u with
  | zero =>
    exact ⟨bare_node R h.1 h.2,by simp only [loop,bare_schedule h]⟩
  | succ m ih =>
    have good : BarePulse (execute R (direct u)) := bare_node R h.1 h.2
    simp only [loop,bare_schedule h]
    cases eq : execute R (direct u) <;> rw [eq] at good
    all_goals first | exact ⟨good,rfl⟩ | exact ih _ good

theorem bare_drive (m : Nat) (h : BareState u) :
    BarePulse (drive R direct m u).1 ∧ drive R direct m u = drive R schedule m u :=
  bare_loop R m 0 h

/-- Before any conversion the fast result equals the delayed result
with just its pending frames installed. This includes exact pauses,
all values, payloads, continuations, failures and the accumulated gas. -/
theorem direct_eq (m acc : Nat) (h : BareState u) (rep : normalize u = normalize t) :
    loop R direct m u acc = Prod.map pulse id (Trace.loop R m t acc) := by
  obtain ⟨bare,same⟩ := bare_loop R m acc h
  rw [← loop_eq R m acc rep,← same]
  exact Prod.ext (bare_pulse bare).symm rfl

theorem direct_drive (m : Nat) (h : BareState u) (rep : normalize u = normalize t) :
    drive R direct m u = Prod.map pulse id (Trace.drive R m t) :=
  direct_eq R m 0 h rep

omit [DecidableEq Key] in
theorem direct_advance {p q : Pulse n Key} {i : Option (Feed n Key)}
    (vp : BarePulse p) (vf : Inputs i) (rep : pulse p = pulse q) :
    advance R p i = (Trace.advance R q i).map normalize ∧
    exchangeCost p i = Trace.exchangeCost q i := by
  refine ⟨?_,exchange_eq rep i⟩
  rw [← advance_eq R rep]
  cases e : advance R p i with
  | none => rfl
  | some t => exact congrArg some (bare_normalize (bare_advance R vp vf _ e)).symm

def BareTurns (ts : List (Turn n Key)) := ∀ t ∈ ts, Inputs t.input

theorem direct_measure (ts : List (Turn n Key)) {first : Option (State n Key)}
    (a : Ready first) (b : BareTurns ts) :
    measure R direct ts first = Trace.measure R ts first := by
  rw [← measure_eq R ts (a := first) rfl]
  induction ts generalizing first with
  | nil => rfl
  | cons t ts ih =>
    cases first with
    | none => rfl
    | some u =>
      obtain ⟨good,same⟩ := bare_drive R t.extra (a u rfl)
      have step := bare_advance R good (b _ (List.mem_cons_self ..))
      have tail := ih step (fun x m => b x (List.mem_cons_of_mem _ m))
      simp only [measure,← same,tail]

theorem direct_checked {xs : List (Turn n Key)} {ys : List (Replay.Turn n Key)}
    {v : Bytecode.State n Key} (turns : Trace.Schedule xs ys) (rep : Related u v)
    (h : BareState u) (b : BareTurns xs) (actual : List (Replay.Measurement Key)) :
    Replay.check R.table ys v actual ↔ actual = measure R direct xs (some u) := by
  rw [Trace.checked_iff R turns rep,direct_measure R xs (by rintro _ e; cases e; exact h) b]

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical.Eager
