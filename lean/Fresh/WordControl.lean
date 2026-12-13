import Fresh.WordProgram
import Fresh.ControlCode

/-! Control around a checked unary module. The straight-line operations
    model literals, mutable scalar cells, binary primitives and admitted
    calls. One trip across a control back edge does not consume call depth.
    A successful run charges the actual distance of each taken back edge. -/
namespace Fresh.WordControl
open Interval.UnionFlow
open WordMachine (Word pack unpack)
open ControlCode (Stmt Eval Sem Runs)

inductive Rhs where
  | literal (v : Value)
  | read (src : Nat)
  | binary (op : Op) (x y : Nat)
  | call (i x : Nat)

structure Write where
  dst : Nat
  rhs : Rhs

abbrev Block := Stmt Write Nat
abbrev Regs := Nat → Word
abbrev Code := ControlCode.Code Write Nat
abbrev Tape := Array (ControlCode.Op Write Nat)

variable {n : Nat} (p : Returns.Program n) (c : Tail.Choices n)

def source (depth : Nat) (s : Store) : Rhs → Value → Prop
  | .literal v,w => w = v
  | .read i,w => w = s i
  | .binary op i j,w => binary op (s i) (s j) = .ok w
  | .call i x,w => p.Supports i .scalar (s x).kind (fun _ _ => True) ∧
    p.reference c [] .empty depth i (s x) = .ok (.scalar w)

def semantics (depth : Nat) : Sem Write Nat Store where
  act a s t := ∃ v, source p c depth s a.rhs v ∧ t = put s a.dst v
  test i s b := s i = .bit b

def decode (r : Regs) : Store := fun i => unpack (r i)

def set (r : Regs) (i : Nat) (v : Word) : Regs := fun j => if j = i then v else r j

def operate (op : Op) (x y : Word) : Option Word :=
  match WordMachine.fast op x y with
  | some v => some v
  | none => match binary op (unpack x) (unpack y) with
    | .ok v => some (pack v)
    | _ => none

def eval (f : Returns.Exec) (r : Regs) : Rhs → Option Word
  | .literal v => some (pack v)
  | .read i => some (r i)
  | .binary op i j => operate op (r i) (r j)
  | .call i x => match f i (unpack (r x)) with
    | .ok (.scalar v) => some (pack v)
    | _ => none

def tick (f : Returns.Exec) (t : Tape) (pc : Nat) (r : Regs) : Option (Nat × Regs) := do
  match ← t[pc]? with
  | .act a => return (pc+1,set r a.dst (← eval f r a.rhs))
  | .test i alt =>
    let .bit b := unpack (r i) | none
    return (if b then pc+1 else alt,r)
  | .jump q => return (q,r)

structure State where
  pc : Nat
  regs : Regs
  rewind : Nat

/-- Execute exactly n control instructions. The sum of distances from
    the fall-through address to earlier destinations is proof accounting. -/
def advance (f : Returns.Exec) (t : Tape) : Nat → State → Option State
  | 0,s => some s
  | n+1,s => (tick f t s.pc s.regs).bind fun (q,r) =>
      advance f t n ⟨q,r,s.rewind + (s.pc + 1 - q)⟩

theorem compose (f t a b s) : advance f t (a+b) s =
    (advance f t a s).bind (advance f t b) := by
  induction a generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ _ ih =>
    rw [Nat.succ_add,advance,advance,Option.bind_assoc]
    simp only [ih]

theorem steps {f t k s u} (h : advance f t k s = some u) :
    s.pc + s.rewind + k ≤ u.pc + u.rewind := by
  induction k generalizing s with
  | zero => cases h; exact Nat.le_refl _
  | succ _ ih =>
    obtain ⟨⟨q,r⟩,_,ok⟩ := Option.bind_eq_some_iff.mp h
    have := ih ok
    dsimp only at this
    omega

def machine (file : WordProgram.File) (depth : Nat) :=
  WordProgram.vm (WordProgram.install file) id depth

variable {p c} {file : WordProgram.File} {depth : Nat}
theorem value (ok : WordProgram.compile p = some file) (sel : p.Selected c)
    {a v} (r : Regs) (h : source p c depth (decode r) a v) :
    ∃ w, eval (machine file depth) r a = some w ∧ unpack w = v := by
  cases a with
  | literal x => exact ⟨_,rfl,(WordMachine.roundtrip _).trans h.symm⟩
  | read i => exact ⟨_,rfl,h.symm⟩
  | binary op i j =>
    change binary op (unpack (r i)) (unpack (r j)) = .ok v at h
    rw [eval,operate]
    split
    next u hit =>
      exact ⟨u,rfl,Outcome.ok.inj ((WordMachine.fast_exact hit).symm.trans h)⟩
    rw [h]
    exact ⟨_,rfl,WordMachine.roundtrip _⟩
  | call i x =>
    obtain ⟨raw,built,rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨use,answer⟩ := h
    obtain ⟨raw',e,other,hit,_⟩ := (p.principal ..).mp use
    cases Option.some.inj (built.symm.trans other)
    have call := (p.executes built sel depth (decode r x) hit).1.trans answer
    rw [eval,machine,WordProgram.plain]
    unfold decode at call
    rw [call]
    exact ⟨_,rfl,WordMachine.roundtrip _⟩

theorem decoded (r i w) : decode (set r i w) = put (decode r) i (unpack w) := by
  funext j
  simp only [decode,set,put]
  split <;> rfl

theorem single {f t pc r q r'} (h : tick f t pc r = some (q,r')) (d) :
    advance f t 1 ⟨pc,r,d⟩ = some ⟨q,r',d + (pc+1-q)⟩ := by
  simp only [advance,h,Option.bind_some]

theorem trace (ok : WordProgram.compile p = some file) (sel : p.Selected c)
    {xs : Code} {pc q s t} (h : Runs (semantics p c depth) xs pc s q t)
    (r d) (same : decode r = s) : ∃ k u z,
      advance (machine file depth) xs.toArray k ⟨pc,r,d⟩ = some ⟨q,u,z⟩ ∧ decode u = t := by
  induction h generalizing r d with
  | refl => exact ⟨0,r,d,rfl,same⟩
  | @act pc a s t hit act =>
    subst s
    obtain ⟨v,hv,rfl⟩ := act
    obtain ⟨w,read,rfl⟩ := value ok sel r hv
    refine ⟨1,set r a.dst w,_,single ?_ d,decoded ..⟩
    simp [tick,hit,read]
  | @yes pc i s q hit test =>
    subst s
    change unpack (r i) = .bit true at test
    refine ⟨1,r,_,single ?_ d,rfl⟩
    simp [tick,hit,test]
  | @no pc i s q hit test =>
    subst s
    change unpack (r i) = .bit false at test
    refine ⟨1,r,_,single ?_ d,rfl⟩
    simp [tick,hit,test]
  | jump hit =>
    refine ⟨1,r,_,single ?_ d,same⟩
    simp [tick,hit]
  | trans _ _ left right =>
    obtain ⟨a,w,e,h,eq⟩ := left r d same
    obtain ⟨b,u,z,g,last⟩ := right w e eq
    exact ⟨a+b,u,z,by rw [compose,h,Option.bind_some,g],last⟩

def emit (x : Block) := (ControlCode.emit 0 (fun _ => 0) x).toArray

theorem size (x) : (emit x).size = ControlCode.size x := by
  simp [emit,ControlCode.words]

theorem compiled (ok : WordProgram.compile p = some file) (sel : p.Selected c)
    {x : Block} (ready : ControlCode.ready [] x = true) {s t b}
    (h : Eval (semantics p c depth) x s t b) :
    b = none ∧ ∃ k u z, advance (machine file depth) (emit x) k
      ⟨0,fun i => pack (s i),0⟩ = some ⟨(emit x).size,u,z⟩ ∧
      decode u = t ∧ k ≤ ControlCode.size x + z := by
  obtain ⟨exit,run⟩ := ControlCode.closed ready h
  obtain ⟨k,u,z,reached,result⟩ := trace ok sel run (fun i => pack (s i)) 0
    (funext fun i => WordMachine.roundtrip _)
  rw [size]
  exact ⟨exit,k,u,z,reached,result,by simpa only [Nat.zero_add] using steps reached⟩

/-- The same module, entries and method selection for all terminating
    control blocks, stores and depths. A call counts once here. Its body
    and any handler work are outside the control instruction counter. -/
structure Verified (p : Returns.Program n) (out : Option WordProgram.File) : Prop where
  checked : WordProgram.Verified p out (WordProgram.boot p)
  control : ∀ file, out = some file → ∃ c h,
    p.Selected c ∧ Returns.Heads.Least (p.lower c).Rules h ∧ WordProgram.Budget p c h file ∧
    ∀ x, ControlCode.ready [] x = true → (emit x).size = ControlCode.size x ∧
    ∀ depth s t b, Eval (semantics p c depth) x s t b →
      b = none ∧ ∃ k u z, advance (machine file depth) (emit x) k
        ⟨0,fun i => pack (s i),0⟩ = some ⟨(emit x).size,u,z⟩ ∧
        decode u = t ∧ k ≤ ControlCode.size x + z

theorem end_to_end (p : Returns.Program n) : Verified p (WordProgram.compile p) where
  checked := WordProgram.end_to_end p
  control := by
    intro file ok
    obtain ⟨c,h,sel,least,cost⟩ := WordProgram.charged p ok
    exact ⟨c,h,sel,least,cost,fun x ready =>
      ⟨size x,fun _ _ _ _ => compiled ok sel ready⟩⟩

end Fresh.WordControl
