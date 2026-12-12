import Fresh.EffectBlock

/-! Read off the two sides of a state parameter at the handler's
    position. The state instance supplies a single center identity. -/
namespace Fresh.Effect
open Interval
open Named (Term eval)

structure Cell where
  parent : Nat
  put : Nat
  get : Nat
  distinct : put ≠ get
  index : Nat := 0

namespace Cell
variable (s : Cell) {n : Nat}

def write : Key := ⟨s.parent,s.put⟩
def read : Key := ⟨s.parent,s.get⟩

def modes : Signature := fun k i =>
  ⟨decide (k = s.write ∧ i = s.index),decide (k = s.read ∧ i = s.index)⟩

def interval (x : Groups n) (z : Place n) : Parameter :=
  (x.atArm s.modes s.write s.index z).merge (x.atArm s.modes s.read s.index z)

def Reaches (x : Groups n) (z : Place n) (k : Key) (t : Term) :=
  ∃ u ∈ x.slot s.parent, u.mark s.parent = origin z.zone k ∧ u.args[s.index]? = some t

theorem sides (x : Groups n) (z t) :
    (t ∈ (s.interval x z).lower ↔ s.Reaches x z s.write t) ∧
    (t ∈ (s.interval x z).upper ↔ s.Reaches x z s.read t) := by
  have ne : s.write ≠ s.read := fun e => s.distinct (congrArg Key.op e)
  have w := x.arm_exact s.modes s.write s.index z t
  have r := x.arm_exact s.modes s.read s.index z t
  simp only [interval,Parameter.merge,List.mem_append,w.1,w.2,r.1,r.2]
  simp only [modes,decide_eq_true_eq,ne,Ne.symm ne,Reaches,eq_self,true_and,false_and,false_or,or_false,show s.write.parent = s.parent from rfl,
    show s.read.parent = s.parent from rfl]

/-- Direct specification on the occurrences of each operation.
    Both quantifiers refer to the same substitution entry. -/
def Fits (x : Groups n) (z : Place n) (b : Nat) (v : Center.Declarations) (ρ : Substitution) :=
  (∀ t, s.Reaches x z s.write t → Center.Le v (eval ρ t) (ρ b)) ∧
  (∀ t, s.Reaches x z s.read t → Center.Le v (ρ b) (eval ρ t))

theorem interval_exact (x : Groups n) (z b v ρ) :
    (s.interval x z).Stores b v ρ ↔ s.Fits x z b v ρ := by
  simp only [← Parameter.stores_exact,Center.Holds,Fits,(s.sides x z _).1,(s.sides x z _).2]

theorem combine (x y : Groups n) (z b v ρ) :
    s.Fits (x.merge y) z b v ρ ↔ s.Fits x z b v ρ ∧ s.Fits y z b v ρ := by
  simp only [← interval_exact,interval,Groups.atArm,Groups.parameter_merge,Parameter.merge_stores]
  exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a,c⟩,b,d⟩,fun ⟨⟨a,c⟩,b,d⟩ => ⟨⟨a,b⟩,c,d⟩⟩

theorem cross {x : Groups n} {z b v ρ t u} (ok : s.Fits x z b v ρ)
    (write : s.Reaches x z s.write t) (read : s.Reaches x z s.read u) :
    Center.Le v (eval ρ t) (eval ρ u) :=
  Center.trans (ok.1 _ write) (ok.2 _ read)

def clauses (x : Groups n) (z : Place n) (b : Nat) :=
  (Use.store b).generate (s.interval x z)

theorem clauses_exact (x : Groups n) (z b v ρ) :
    Center.Satisfies v (s.clauses x z b) ρ ↔ s.Fits x z b v ρ :=
  (Use.generate_exact _ _ _ _).trans (s.interval_exact ..)

/-- Checking the two captured inputs independently with the same
    center is equivalent to checking their one merged interval. -/
theorem arms_exact (x : Groups n) (z b v ρ) :
    let a := (x.capture z s.write).parameter s.modes s.index
    let c := (x.capture z s.read).parameter s.modes s.index
    (a.Stores b v ρ ∧ c.Stores b v ρ) ↔ s.Fits x z b v ρ := by
  have w := x.captured_parameter s.modes s.write s.index z
  have r := x.captured_parameter s.modes s.read s.index z
  simp only [← interval_exact,interval,Parameter.merge_stores]
  simp only [← Parameter.stores_exact,
    Center.Holds,(w _).1,(w _).2,(r _).1,(r _).2]

end Cell
end Fresh.Effect
