import Fresh.UnionProgram
import Fresh.MonoListing

/-! Specialize a body for one concrete input kind. A direct call carries
    the address of a single instance. Each function has one address per
    concrete tag and a final address for dynamic dispatch. -/
namespace Fresh.Interval.UnionFlow.Specialize
open Fresh.Mono (Index)

def tag : Base → Nat
  | .int => 0
  | .bool => 1
  | .str => 2
  | .rat => 3
  | .float => 4

def key (i : Nat) (a : Base) := 6 * i + tag a
def switch (i : Nat) := 6 * i + 5

def resolve (op : Nat) (a : Base) := if op % 6 = 5 then op - 5 + tag a else op

theorem key_eq (i j a b) : key i a = key j b ↔ i = j ∧ a = b := by
  constructor
  · intro h
    have left : i = j := by cases a <;> cases b <;> simp only [key,tag] at h <;> omega
    subst j
    have right := Nat.add_left_cancel h
    exact ⟨rfl,by cases a <;> cases b <;> first | rfl | contradiction⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem direct (i a b) : resolve (key i a) b = key i a := by
  unfold resolve
  rw [ite_eq_right (by cases a <;> simp [key,tag] <;> omega)]

theorem dispatch (i a) : resolve (switch i) a = key i a := by
  unfold resolve switch key
  rw [ite_eq_left (by omega)]
  omega

abbrev Mask := Base → Bool
abbrev Locals := Index Mask

def singleton (a : Base) : Mask := fun b => decide (b = a)
def den (u : Mask) : Ty Base := fun a => u a = true

/-- Materialize the bits so that using a local twice does not
    recursively re-evaluate its predecessors. -/
def freeze (f : Mask) : Mask :=
  let i := f .int
  let b := f .bool
  let s := f .str
  let r := f .rat
  let d := f .float
  fun a => match a with
    | .int => i
    | .bool => b
    | .str => s
    | .rat => r
    | .float => d

@[simp] theorem frozen (f) : freeze f = f := by funext a; cases a <;> rfl

def converted (c : Cast) (u : Mask) : Mask :=
  freeze fun k => atoms.any fun i => u i && decide (c.tag i = k)

theorem converted_iff (c u k) :
    den (converted c u) k ↔ ∃ i, den u i ∧ c.tag i = k := by
  simp only [den,converted,frozen,List.any_eq_true,all,true_and,Bool.and_eq_true,decide_eq_true_eq]

def pick (i : Nat) (u : Mask) :=
  match atoms.filter u with
  | [a] => key i a
  | _ => switch i

theorem selected {u : Mask} {a} (h : den u a) (i) :
    resolve (pick i u) a = key i a := by
  have m : a ∈ atoms.filter u := List.mem_filter.mpr ⟨all a,h⟩
  unfold pick
  split
  next b eq =>
    rw [eq,List.mem_singleton] at m
    rw [m,direct]
  · exact dispatch ..

theorem static (i a) : pick i (singleton a) = key i a := by cases a <;> rfl

def apply (bank : Bank) (i : Nat) (u : Mask) : Mask :=
  match bank i with
  | some q => freeze fun k => q.lower k || (q.copy && u k)
  | none => fun _ => false

def lookup (l : Locals) (i : Nat) : Mask := (l.read i).getD (fun _ => false)

def elements (l : Locals) (r : ListSpan) : Mask :=
  freeze fun a => r.slots.any fun i => lookup l i a

theorem elements_exact (l r a) :
    den (elements l r) a ↔ ∃ j ∈ r.slots, den (lookup l j) a := by
  simp only [elements,frozen,den,List.any_eq_true]

structure Draft where
  body : Expr
  out : Mask

def plan (b : Bank) (l : Locals) : Expr → Draft
  | .lit i v => ⟨.lit i v,singleton v.kind⟩
  | .action i x => ⟨.action i x,x.out⟩
  | .read i => ⟨.read i,lookup l i⟩
  | .bind i a c =>
    let u := plan b l a
    let v := plan b (l.write i u.out) c
    ⟨.bind i u.body v.body,v.out⟩
  | .call x i a =>
    let u := plan b l a
    ⟨.call x (pick i u.out) u.body,apply b i u.out⟩
  | .binary x op a c =>
    ⟨.binary x op (plan b l a).body (plan b l c).body,singleton op.output⟩
  | .branch x c a d =>
    let u := plan b l a
    let v := plan b l d
    ⟨.branch x (plan b l c).body u.body v.body,freeze (fun k => u.out k || v.out k)⟩
  | .index x r a => ⟨.index x r (plan b l a).body,elements l r⟩
  | .display x a => ⟨.display x (plan b l a).body,singleton .str⟩
  | .ascribe x ks a =>
    let d := plan b l a
    ⟨.ascribe x ks d.body,converted (castTo ks) d.out⟩
  | .cover x us a =>
    let d := plan b l a
    ⟨.cover x us d.body,d.out⟩
  | .abort x a => ⟨.abort x (plan b l a).body,fun _ => false⟩

theorem size (b l e) : (plan b l e).body.nodes = e.nodes := by
  induction e generalizing l <;> simp [plan,Expr.nodes, *]

end Fresh.Interval.UnionFlow.Specialize
