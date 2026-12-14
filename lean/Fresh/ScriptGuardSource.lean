import Fresh.ScriptGuardDispatch
import Fresh.ScriptArmSource

/-! Ordered choice clauses. Each test can read a channel or resume
    the action. A final miss reaches an outer choice handler which
    replies true and reinstalls itself. -/
namespace Fresh.ScriptSuffix.Multiplicity.Replay.Shots.Effects.Guards.Source
open Yulang.Directed Yulang.SignatureRequests Shots.Source

inductive Test where
  | bit (b : Bool)
  | resume (expected : Nat)
  | read

inductive Last where
  | stop
  | call
  | read

inductive Program where
  | miss
  | total (x : Last)
  | guard (g : Test) (x : Last) (rest : Program)

abbrev Piece := Part 1 sig Bool Nat

def Test.part : Test → Piece Bool
  | .bit b => ⟨.done b,⟨0,0⟩⟩
  | .resume expected => ⟨.shot false false fun n => .done (n == expected),⟨0,1⟩⟩
  | .read => ⟨.emit (raw .ask) () fun _ => .done false,⟨1,0⟩⟩

def Last.part : Last → Piece Nat
  | .stop => ⟨.done 4,⟨0,0⟩⟩
  | .call => ⟨.shot false true .done,⟨0,1⟩⟩
  | .read => ⟨.emit (raw .ask) () fun _ => .shot false true .done,⟨1,1⟩⟩

def Program.table : Program → Table 1 sig Bool Nat
  | .miss => .miss
  | .total x => .total x.part
  | .guard g x rest => .test true g.part x.part rest.table

def Program.openEnd : Program → Bool
  | .miss => true
  | .total _ => false
  | .guard _ _ rest => rest.openEnd

theorem Program.bounded (p : Program) :
    p.table.Valid Shots.Source.cost p.openEnd := by
  have done (x : Last) (b : Bool) :
      x.part.work.Bounded Shots.Source.cost b x.part.limit := by
    cases x <;> simp [Last.part,Work.Bounded,Shots.Source.cost,raw]
  induction p with
  | miss => rfl
  | total x => exact done x false
  | guard g x rest ih =>
    refine ⟨?_,done x _,ih⟩
    cases g <;> simp [Test.part,Work.Bounded,Shots.Source.cost,raw]

def Program.arm (p : Program) : Arm :=
  ⟨false, if 1 < p.table.limit.shots then some false else none⟩

def Program.search (p : Program) : Search 1 sig Nat where
  toPolicy := (handler p.arm).toPolicy
  reinstall := p.openEnd
  cases
    | .pick, _ => p.table
    | .ask, _ => .miss

theorem Program.valid (p : Program) :
    p.search.Valid Shots.Source.cost p.table.limit.emits := by
  intro op mem x
  have eq : op = .pick := by simpa [search,handler] using mem
  subst op
  refine ⟨p.bounded,rfl,Nat.le_refl _,fun high => ?_⟩
  simp [search,handler,arm,show 1 < p.table.limit.shots from high]

def relay : Tree 1 sig Nat → Tree 1 sig Nat
  | .pure v => .pure v
  | .request ⟨.ask,w⟩ a k => .request ⟨.ask,w⟩ a (fun y => relay (k y))
  | .request ⟨.pick,w⟩ a k =>
    if Capturable [.pick] (⟨.pick,w⟩ : Occurrence 1 Op) then relay (k true)
    else .request ⟨.pick,w⟩ a (fun y => relay (k y))

theorem relay_preserves (t : Tree 1 sig Nat) (m : Nat) (ok : Fits Shots.Source.cost t m) :
    Fits Shots.Source.cost (relay t) m := by
  induction t generalizing m with
  | pure => exact ok
  | request o a k ih =>
    by_cases high : 2 ≤ m
    · exact .inl high
    obtain ⟨le,rest⟩ := ok.resolve_left high
    have next (x) := ih x _ (.inr (rest x))
    obtain ⟨op,w⟩ := o
    cases op
    · exact .inr ⟨le,fun x => (next x).resolve_left (by omega)⟩
    rw [relay]
    split
    · exact next true
    · exact .inr ⟨le,fun x => (next x).resolve_left (by omega)⟩

def execute (p : Program) (ops : List Op) (inner outer : Nat) :=
  observe inner outer (relay (Effects.run p.search.handler (lower ops)))

def limit (p : Program) (ops : List Op) (visits : Nat) :=
  min 2 (charge false (ops.map (stage p.arm)) + bill p.openEnd visits p.table.limit.emits)

theorem accepted (p : Program) (ops : List Op) (visits : Nat)
    (input : min 2 (Effects.Source.picks ops) ≤ visits)
    (g : Graph) (steps : List (Nat × Nat)) (j : Nat)
    (ok : check g steps = true) (covers : limit p ops visits ≤ solved g steps j)
    (inner outer : Nat) (read : Nat → Prop)
    (allowed : Accepts (read inner) (read outer) (solved g steps j))
    (ys : List Nat) (v : Nat) (result : execute p ops inner outer = some (ys,v)) :
    (∀ x ∈ ys, read x) ∧ Possible g j (limit p ops visits) := by
  have count : Fits (entry p.search.handler) (lower ops) visits := by
    by_cases high : 2 ≤ visits
    · exact .inl high
    exact weaken _ _ (by omega : Effects.Source.picks ops ≤ visits)
      (.inr (Effects.Source.count p.arm ops))
  have fits := budget Shots.Source.cost p.search.handler p.table.limit.emits visits
    (p.search.arms _ _ p.valid) (typed p.arm ops) count
  refine ⟨answers _ inner outer _ read (relay_preserves _ _ ?_) allowed _ _ result,
    (Multiplicity.exact _ _ ok _ _ (Nat.min_le_left ..)).mp covers⟩
  by_cases high : 2 ≤ solved g steps j
  · exact .inl high
  unfold limit at covers
  change Fits _ _ (charge false (ops.map (stage p.arm)) +
    bill p.openEnd visits p.table.limit.emits) at fits
  exact weaken _ _ (by omega) fits

end Fresh.ScriptSuffix.Multiplicity.Replay.Shots.Effects.Guards.Source
