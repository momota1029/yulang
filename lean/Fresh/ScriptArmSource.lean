import Fresh.ScriptArmEffects
import Fresh.ScriptShotSource

/-! A choice handler reads one external reply on entry. The action
    has its own independent sequence of reads and choices. -/
namespace Fresh.ScriptSuffix.Multiplicity.Replay.Shots.Effects.Source
open Yulang.Directed Yulang.SignatureRequests Shots.Source

def reading (a : Arm) : Effects.Handler 1 sig Nat where
  toPolicy := (handler a).toPolicy
  reinstall := a.again || a.second.getD false
  body
    | .ask, _ => .done 0
    | .pick, _ =>
      .emit (raw .ask) () fun _ =>
        .shot a.again true fun x =>
          match a.second with
          | none => .done x
          | some wrap => .shot wrap false fun y => .done (x+y)

theorem one (a : Arm) : Local Shots.Source.cost (reading a) 1 := by
  intro op mem p
  have eq : op = .pick := by simpa [reading,handler] using mem
  subst op
  obtain ⟨again,_|second⟩ := a <;>
    simp [Body.Valid,reading,handler,Shots.Source.cost,raw]
  exact fun _ => ⟨Or.inl, Or.inr⟩

def picks : List Op → Nat
  | [] => 0
  | .ask :: xs => picks xs
  | .pick :: xs => picks xs + 1

theorem count (a : Arm) (ops : List Op) :
    Within (entry (reading a)) (lower ops) (picks ops) := by
  induction ops with
  | nil => trivial
  | cons op tail ih =>
    cases op <;>
      simp [picks,lower,single,Tree.bind,Within,entry,reading,handler,raw,Capturable] <;>
      exact fun _ => ih

def execute (a : Arm) (ops : List Op) (inner outer : Nat) :=
  observe inner outer (Effects.run (reading a) (lower ops))

theorem accepted (pin pout : Graph) (xin xout : List (Nat × Nat)) (i j : Nat)
    (a : Arm) (ops : List Op) (inOK : check pin xin = true) (outOK : check pout xout = true)
    (triggers : min 2 (picks ops) ≤ solved pin xin i)
    (covers : min 2 (charge false (ops.map (stage a)) +
      bill (reading a).reinstall (solved pin xin i) 1) ≤ solved pout xout j)
    (inner outer : Nat) (read : Nat → Prop)
    (allowed : Accepts (read inner) (read outer) (solved pout xout j))
    (ys : List Nat) (v : Nat) (result : execute a ops inner outer = some (ys,v)) :
    ∀ x ∈ ys, read x := by
  have enough : Fits (entry (reading a)) (lower ops) (solved pin xin i) := by
    by_cases high : 2 ≤ solved pin xin i
    · exact .inl high
    exact weaken _ _ (by omega : picks ops ≤ solved pin xin i) (.inr (count a ops))
  exact answers _ inner outer _ read
    (Effects.checked Shots.Source.cost (reading a) pin pout xin xout i j inOK outOK _ 1 covers
      (one a) (typed a ops) enough).1 allowed ys v result

end Fresh.ScriptSuffix.Multiplicity.Replay.Shots.Effects.Source
