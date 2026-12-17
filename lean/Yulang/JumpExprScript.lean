import Yulang.JumpExprSound
import Yulang.JumpScriptReplay

/-!
# From a resolved scalar script to the raw and packed machines

The script interpreter has the same source step addresses as
Script.steps. It evaluates initializer expressions, has no image,
extra Set type guards, entry specializations or bytecode PCs, and
starts with the physical blank store. A run of exactly n steps is
absent after it has stopped. Infinite loops are covered by prefixes.
-/

namespace Yulang.Jump.VM.Expr
open Fresh.Interval.UnionFlow (Value Outcome)
open Script (Program State Step Valid Path Engine Tick)
open Replay (source)

structure Module where
  functions : Defs
  initializers : Defs
  steps : Array Step

def Module.defs (m : Module) := m.functions ++ m.initializers

def Module.start (m : Module) : Script.State :=
  ⟨0, Array.replicate m.initializers.size (.bit false),[],none⟩

def Module.step (m : Module) (depth : Nat) (s : Script.State) : Option Script.State :=
  if s.stop.isSome then none else
  match m.steps[s.pc]? with
  | none => if s.pc = m.steps.size then some {s with stop := some (.ok (.bit false))} else none
  | some (.eval i) =>
    match run m.defs s.cells depth (m.functions.size+i) (.bit false) with
    | .ok v => some {s with pc := s.pc+1, cells := s.cells.setIfInBounds i v, events := (i,v)::s.events}
    | .stuck => none
    | e => some {s with stop := some e}
  | some (.copy i j) =>
    s.cells[j]?.map fun v => {s with pc := s.pc+1, cells := s.cells.setIfInBounds i v}
  | some (.test i d) =>
    match s.cells[i]? with
    | some (.bit b) => some {s with pc := if b then s.pc+1 else d}
    | _ => none
  | some (.jump d) => some {s with pc := d}

def Module.prefixAt (m : Module) (depth : Nat) : Nat → Option Script.State
  | 0 => some m.start
  | n+1 => (m.prefixAt depth n).bind (m.step depth)

def Module.program (m : Module) (rs : Replay.File) : Program :=
  ⟨rs,m.initializers.size,m.steps⟩

variable {m : Module} {rs : Replay.File} {b n : Nat} {s t : Script.State} {engine : Engine}
  {p : Program}

theorem Module.first (ok : check m.defs rs = true) :
    (m.program rs).first = m.functions.size := by
  have len := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).1
  simp [program,Program.first,← len,defs]

private theorem unstuck (h : Tick p b .raw s t) {i : Nat} (atEval : p.code[s.pc]? = some (.eval i)) :
    ∃ out, out ≠ Outcome.stuck ∧ Script.Eval p b i s.cells out .raw ∧ Script.perform p s out = some t := by
  obtain ⟨_,out,resp,exec⟩ := h
  refine ⟨out,?_,by simpa only [Script.Responds,atEval] using resp,exec⟩
  intro eq
  simp [Script.perform,atEval,eq] at exec

private theorem advance (ok : check m.defs rs = true) (safe : Script.check (m.program rs) = true)
    (v : Valid (m.program rs) s) (tick : Tick (m.program rs) b .raw s t) :
    m.step (b+1) s = some t := by
  unfold Module.step
  rw [ite_eq_right (by simp [tick.1])]
  have act : ∃ out, Script.perform (m.program rs) s out = some t := by
    obtain ⟨_,out,_,act⟩ := tick
    exact ⟨_,act⟩
  obtain ⟨out,act⟩ := act
  unfold Script.perform at act
  cases pc : m.steps[s.pc]? with
  | none => simp only [Module.program,pc] at act; exact act
  | some instr =>
    cases instr with
    | jump | test => simp only [Module.program,pc] at act; exact act
    | copy i j =>
      simp only [Module.program,pc] at act
      obtain ⟨x,get,rest⟩ := Option.bind_eq_some_iff.mp act
      obtain ⟨_,_,put⟩ := Option.bind_eq_some_iff.mp rest
      split at put <;> cases put
      simp only [get]
      rfl
    | eval i =>
      obtain ⟨Γ,_,_,checked⟩ := Script.local_ok (Bool.and_eq_true_iff.mp safe).2 v.here
      have h : (m.program rs).code[s.pc]? = some (.eval i) := pc
      obtain ⟨out,good,⟨k,result⟩,performed⟩ := unstuck tick h
      cases found : (m.program rs).entry i with
      | none => simp [Script.valid,h,found] at checked
      | some e =>
        have eq := agreement (arg := .bit false) ok (i := (m.program rs).first+i)
          found b k _ result good
        unfold Script.perform at performed
        simp only [h] at performed
        simp only [← Module.first ok,← eq]
        cases out <;> simp only at performed <;> try exact performed
        split at performed <;> cases performed
        rfl

private theorem one (ok : check m.defs rs = true) (safe : Script.check (m.program rs) = true)
    (v : Valid (m.program rs) s) :
    m.step (b+1) s = some t ↔ Tick (m.program rs) b engine s t := by
  cases live : s.stop with
  | some r =>
    constructor
    · simp [Module.step,live]
    intro tick
    simp [Tick,live] at tick
  | none =>
    obtain ⟨u,_,both⟩ := Script.progress safe v live b
    have eq := advance ok safe v (both .raw)
    rw [eq,Option.some.injEq]
    exact ⟨fun h => h ▸ both engine,fun h => Script.deterministic (both engine) h⟩

/-- Neither the cells nor a sampled control path are hypotheses. -/
theorem script (ok : check m.defs rs = true) (safe : Script.check (m.program rs) = true)
    (budget n : Nat) (s : Script.State) (engine : Engine) :
    m.prefixAt (budget+1) n = some s ↔ Path (m.program rs) budget engine n s := by
  induction n generalizing s with
  | zero =>
    constructor
    · intro h
      cases h
      exact .first
    intro h; cases h; rfl
  | succ n ih =>
    rw [Module.prefixAt,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨u,prev,last⟩
      have path := (ih _).mp prev
      exact .step path ((one ok safe (Script.synchronized safe path).1).mp last)
    intro h
    cases h with
    | step prev last =>
      exact ⟨_,(ih _).mpr prev,(one ok safe (Script.synchronized safe prev).1).mpr last⟩

theorem safe_prefix (ok : check m.defs rs = true) (safe : Script.check (m.program rs) = true)
    (h : m.prefixAt (b+1) n = some s) :
    Valid (m.program rs) s ∧ (s.stop = none → ∃ t, m.prefixAt (b+1) (n+1) = some t) := by
  have path := (script ok safe b n s .raw).mp h
  have v := (Script.synchronized safe path).1
  refine ⟨v,fun live => ?_⟩
  obtain ⟨t,_,both⟩ := Script.progress safe v live b
  exact ⟨t,(script ok safe _ _ _ .raw).mpr (.step path (both .raw))⟩

theorem observed (ok : check m.defs rs = true) (safe : Script.check (m.program rs) = true)
    {ms : List Script.Mark} {out : Outcome} {final}
    (sample : Script.matched (m.program rs) b ms out final = true) :
    ∃ s, m.prefixAt (b+1) ms.length = some s ∧ s.stop = some out ∧
      s.cells.map Fresh.WordMachine.pack = final ∧
      s.events.reverse = ms.filterMap (Script.event (m.program rs)) ∧ Valid (m.program rs) s := by
  obtain ⟨s,result,store,events,v,both⟩ := Script.observed safe sample
  exact ⟨s,(script ok safe _ _ _ .raw).mpr (both .raw),result,store,events,v⟩

end Yulang.Jump.VM.Expr
