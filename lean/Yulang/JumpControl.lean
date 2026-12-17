import Yulang.JumpStore

/-!
# Sequencing independent frame evaluations

The store is represented by decoded scalars at instruction boundaries.
A word evaluation starts on their canonical encodings. Copy, assignment
and branching on these cells do not involve representation selection.

A trace records successful Eval events in reverse order *before* any
filter or external output. The theorem neither performs nor assumes
I/O. To continue a run past such an event with an attached observer,
the observer must accept it and leave the machine state unchanged.
-/

namespace Yulang.Jump.VM.Script
open Fresh.Interval.UnionFlow (Value Outcome)
open Fresh.WordMachine (pack)

inductive Engine where | raw | packed

structure State where
  pc : Nat
  cells : Array Value
  events : List (Nat × Value)
  stop : Option Outcome

def startState (p : Program) : State :=
  ⟨0,Array.replicate p.count (.bit false),[],none⟩

def Published (p : Program) (ev : Nat × Value) : Prop :=
  ∃ e, p.entry ev.1 = some e ∧ ev.2.kind ∈ e.results

structure Valid (p : Program) (s : State) : Prop where
  size : s.cells.size = p.count
  here : At (infer p) s.pc s.cells
  emitted : ∀ e ∈ s.events, Published p e
  result : s.stop ≠ some .stuck

def Eval (p : Program) (budget i : Nat) (xs : Array Value) (out : Outcome) : Engine → Prop
  | .raw =>
    ∃ k, steps (original (Replay.source p.rows xs)) k
      (start (Replay.address (p.first+i) .bool) budget (.bit false)) = .done out
  | .packed =>
    ∃ k, steps (prepared (Replay.measured p.rows (xs.map pack))) k
      (start (Replay.address (p.first+i) .bool) budget (.bit false)) = .done out

def Responds (p : Program) (budget : Nat) (s : State) (out : Outcome) (engine : Engine) :=
  match p.code[s.pc]? with
  | some (.eval i) => Eval p budget i s.cells out engine
  | _ => out = Outcome.ok (.bit false)

def store (s : State) (i : Nat) (v : Value) : State :=
  {s with pc := s.pc+1,cells := s.cells.setIfInBounds i v}

def perform (p : Program) (s : State) (out : Outcome) : Option State :=
  match p.code[s.pc]? with
  | none => if s.pc = p.code.size then some {s with stop := some (.ok (.bit false))} else none
  | some (.eval i) =>
    match out with
    | .ok v =>
      if i < s.cells.size then some {store s i v with events := (i,v)::s.events} else none
    | .stuck => none
    | e => some {s with stop := some e}
  | some (.copy to src) => do
    let x ← s.cells[src]?
    let e ← p.entry to
    if to < s.cells.size ∧ x.kind ∈ e.results then some (store s to x) else none
  | some (.test i d) =>
    match s.cells[i]? with
    | some (.bit b) => some {s with pc := if b then s.pc+1 else d}
    | _ => none
  | some (.jump d) => some {s with pc := d}

def Tick (p : Program) (budget : Nat) (engine : Engine) (s t : State) : Prop :=
  s.stop = none ∧ ∃ out, Responds p budget s out engine ∧ perform p s out = some t

variable {p : Program} {s t u : State} {budget : Nat} {engine : Engine}

theorem initial (ok : check p = true) : Valid p (startState p) := by
  have entry := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).1).2
  have blank : Typed p.blank (startState p).cells := by
    constructor
    · simp [Program.blank,startState]
    · intro j m hit
      simp only [Types.read,Program.blank,Array.getElem?_replicate] at hit
      split at hit <;> contradiction
  exact ⟨by simp [startState],follows blank entry,by simp [startState],by simp [startState]⟩

private theorem unique {α : Type} {f : Status α → Status α} {x : Status α}
    (fixed : ∀ out, f (.done out) = .done out) {a b}
    (ha : ∃ n, steps f n x = .done a) (hb : ∃ n, steps f n x = .done b) : a = b := by
  obtain ⟨m,h⟩ := ha
  obtain ⟨n,k⟩ := hb
  exact Status.done.inj ((stable f fixed h (Nat.le_max_left m n)).symm.trans
    (stable f fixed k (Nat.le_max_right m n)))

theorem deterministic (a : Tick p budget engine s t) (b : Tick p budget engine s u) :
    t = u := by
  obtain ⟨_,x,hx,h⟩ := a
  obtain ⟨_,y,hy,k⟩ := b
  have eq : x = y := by
    unfold Responds at hx hy
    cases e : p.code[s.pc]? with
    | none => simp [e] at hx hy; exact hx.trans hy.symm
    | some op =>
      cases op <;> simp only [e] at hx hy
      case eval =>
        cases engine <;> simp only [Eval] at hx hy <;> exact unique (fun _ => rfl) hx hy
      all_goals exact hx.trans hy.symm
  subst y
  exact Option.some.inj (h.symm.trans k)

private theorem on_eval (ok : check p = true) {Γ : Types} (fit : Typed Γ s.cells)
    {i : Nat} (valid : evalCheck p Γ i = true) {e : Replay.Entry} (entry : p.entry i = some e)
    (budget : Nat) :
    ∃ out, out.Safe (· ∈ e.results) ∧ ∀ engine, Eval p budget i s.cells out engine := by
  let δ := scope p Γ i
  have call := Typing.contract (δ := δ) (i := p.first+i)
    (Bool.and_eq_true_iff.mp ok).1 (Bool.and_eq_true_iff.mp valid).2 (fit.cells p i)
    (by simp [δ,scope]) (.bit false) budget entry (post := (· ∈ e.results)) (fun _ => id)
  obtain ⟨out,n,m,orig,opt,_,_,safe⟩ := call
  exact ⟨out,safe,by
    intro machine
    cases machine
    · exact ⟨n,orig.1⟩
    · exact ⟨m,opt.1⟩⟩

/-- Every live control state with a checked store has a next step
in *both* machines. No premise describes the result of an Eval. -/
theorem progress (ok : check p = true) (hs : Valid p s) (live : s.stop = none)
    (budget : Nat) : ∃ t, Valid p t ∧ ∀ engine, Tick p budget engine s t := by
  obtain ⟨Γ,fit,h⟩ := local_ok (Bool.and_eq_true_iff.mp ok).2 hs.here
  suffices ∃ out t, (∀ e, Responds p budget s out e) ∧ perform p s out = some t ∧ Valid p t by
    obtain ⟨out,t,hout,exec,v⟩ := this
    exact ⟨t,v,fun e => ⟨live,out,hout e,exec⟩⟩
  unfold valid at h
  simp only [Responds,perform]
  cases op : p.code[s.pc]? with
  | none =>
    have endPC : s.pc = p.code.size := by simpa [op] using h
    exact ⟨.ok (.bit false),{s with stop := some (.ok (.bit false))},fun _ => rfl,by simp [endPC],hs.size,hs.here,hs.emitted,by simp⟩
  | some step =>
    cases step with
    | jump d =>
      have to := follows fit (c := infer p) (pc := d) (by simpa [op] using h)
      exact ⟨_,_,fun _ => rfl,rfl,hs.size,to,hs.emitted,hs.result⟩
    | test i d =>
      cases e : Γ.read i with
      | none => simp [op,e] at h
      | some m =>
        simp only [op,e,Bool.and_eq_true] at h
        obtain ⟨x,r,hx⟩ := fit.slot i m e
        have bit := Typing.sub_mem h.1.1 hx
        cases x <;> simp [Value.kind] at bit
        rename_i b
        simp only [r]
        exact ⟨_,_,fun _ => rfl,rfl,hs.size,
          follows fit (by cases b; exact h.2; exact h.1.2),hs.emitted,hs.result⟩
    | copy to src =>
      cases r : Γ.read src with
      | none => simp [op,r] at h
      | some m =>
        cases entry : p.entry to with
        | none => simp [op,r,entry] at h
        | some e =>
          simp only [op,r,entry,Bool.and_eq_true,decide_eq_true_eq] at h
          obtain ⟨x,v,hx⟩ := fit.slot src m r
          have hit := Typing.sub_mem h.1.2 hx
          have lt : to < s.cells.size := fit.size ▸ h.1.1
          refine ⟨_,store s to x,fun _ => rfl,?_,by simpa [store] using hs.size,
            follows (fit.update hx to) h.2,hs.emitted,hs.result⟩
          simp [v,entry,hit,lt]
    | eval i =>
      cases entry : p.entry i with
      | none => simp [op,entry] at h
      | some e =>
        simp only [op,entry,Bool.and_eq_true,decide_eq_true_eq] at h
        have lt : i < s.cells.size := fit.size ▸ h.1.1
        obtain ⟨out,admit,exec⟩ := on_eval (s := s) ok fit h.1.2 entry budget
        refine ⟨out,?_⟩
        cases out with
        | stuck => contradiction
        | abort | timeout => exact ⟨_,exec,rfl,hs.size,hs.here,hs.emitted,by simp⟩
        | ok v =>
          simp only [ite_eq_left lt]
          refine ⟨_,exec,rfl,by simpa [store] using hs.size,
            follows (fit.update (x := v) (m := e.results) admit i) h.2,?_,hs.result⟩
          intro a ha
          rcases List.mem_cons.mp ha with rfl | prev
          · exact ⟨e,entry,admit⟩
          · exact hs.emitted _ prev

/-- The elapsed counter counts script steps, including the final
end-of-code check, not instructions charged inside an Eval. -/
inductive Path (p : Program) (budget : Nat) (engine : Engine) : Nat → State → Prop
  | first : Path p budget engine 0 (startState p)
  | step {n s t} : Path p budget engine n s → Tick p budget engine s t →
      Path p budget engine (n+1) t

theorem synchronized {n} (ok : check p = true) (run : Path p budget engine n s) :
    Valid p s ∧ ∀ other, Path p budget other n s := by
  induction run with
  | first => exact ⟨initial ok,fun _ => .first⟩
  | step _ tick ih =>
    obtain ⟨t,valid,both⟩ := progress ok ih.1 tick.1 budget
    have eq := deterministic tick (both engine)
    subst t
    exact ⟨valid,fun other => .step (ih.2 other) (both other)⟩

/-- No cell or execution evidence is needed. The initial state is
fixed. Back edges are allowed, so the claim is over every finite
prefix, including those of nonterminating programs. -/
theorem script (ok : check p = true) (budget n : Nat) (s : State) :
    (Path p budget .raw n s ↔ Path p budget .packed n s) ∧
    (Path p budget .packed n s →
      Valid p s ∧ (s.stop = none → ∃ t, Valid p t ∧ ∀ e, Tick p budget e s t)) := by
  exact ⟨⟨fun h => (synchronized ok h).2 _,fun h => (synchronized ok h).2 _⟩,
    fun h => let v := (synchronized ok h).1
             ⟨v,fun live => progress ok v live budget⟩⟩

/-- Acyclicity is needed only for the bound on the number of
control steps, not for local preservation or progress. -/
def later (pc : Nat) : Option Step → Bool
  | some (.test _ d) | some (.jump d) => decide (pc < d)
  | _ => true

def forward (p : Program) := (List.range p.code.size).all fun i => later i p.code[i]?

private theorem later_pc (hf : forward p = true) (h : Tick p budget engine s t)
    (live : t.stop = none) : s.pc < t.pc := by
  obtain ⟨_,out,_,action⟩ := h
  have strict : later s.pc p.code[s.pc]? = true := by
    by_cases lt : s.pc < p.code.size
    · exact List.all_eq_true.mp hf s.pc (List.mem_range.mpr lt)
    · simp [Array.getElem?_eq_none (Nat.le_of_not_lt lt),later]
  unfold perform at action
  split at action
  · split at action <;> cases action; contradiction
  · split at action
    · split at action <;> cases action; exact Nat.lt_succ_self _
    · contradiction
    · cases action; contradiction
  · obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp action
    obtain ⟨_,_,put⟩ := Option.bind_eq_some_iff.mp rest
    split at put <;> cases put
    exact Nat.lt_succ_self _
  · rename_i i d e
    simp [later,e] at strict
    split at action
    · rename_i b _
      cases action; cases b <;> simp [strict]
    contradiction
  · rename_i d e
    cases action; exact of_decide_eq_true (by simpa only [e,later] using strict)

theorem finished (ok : check p = true) (hf : forward p = true) (budget : Nat) :
    ∃ n ≤ p.code.size+1, ∃ s, s.stop ≠ none ∧ Valid p s ∧ ∀ e, Path p budget e n s := by
  suffices ∀ k n s, Path p budget .raw n s → p.code.size+1 = n+k →
      (s.stop = none → n ≤ s.pc) →
      ∃ m ≤ p.code.size+1, ∃ t, t.stop ≠ none ∧ Valid p t ∧ ∀ e, Path p budget e m t from
    this (p.code.size+1) 0 _ .first (by omega) (by simp)
  intro k
  induction k with
  | zero =>
    intro n s run left dist
    obtain ⟨valid,both⟩ := synchronized ok run
    refine ⟨n,by omega,s,?_,valid,both⟩
    intro live
    obtain ⟨_,present,_⟩ := valid.here
    have lt : s.pc < (infer p).size := by
      apply Nat.lt_of_not_ge
      intro ge
      simp [Array.getElem?_eq_none ge] at present
    have checkChart := (Bool.and_eq_true_iff.mp ok).2
    simp only [validate,Bool.and_eq_true,beq_iff_eq] at checkChart
    have len := checkChart.1.1.2
    have := dist live
    omega
  | succ k ih =>
    intro n s run left dist
    obtain ⟨valid,both⟩ := synchronized ok run
    by_cases live : s.stop = none
    · obtain ⟨t,_,step⟩ := progress ok valid live budget
      exact ih (n+1) t (.step run (step _)) (by omega)
        (fun next => Nat.lt_of_le_of_lt (dist live) (later_pc hf (step .raw) next))
    exact ⟨n,by omega,s,live,valid,both⟩

end Yulang.Jump.VM.Script
