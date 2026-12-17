import Yulang.JumpTotal

/-!
# Replaying a prepared image from a scalar script

The raw instruction rows and entries come from the ordinary compiler.
The commands are read independently from the WordPlan. The shared
entry table is data: neither function behavior nor type soundness is
assumed. Checking the rows suffices for the result at every initial
argument and logical depth. A second check replays a measured eval and
compares its value kind with the specialized return mask at that entry.
-/

namespace Yulang.Jump.VM.Replay
open Fresh (Base)
open Fresh.Interval.UnionFlow (Value Outcome)
open Fresh.WordMachine (Word unpack pack roundtrip)

local instance : DecidableEq Word := by
  intro x y
  cases x <;> cases y
  case small.small a b => exact decidable_of_iff (a = b) ⟨congrArg Word.small,Word.small.inj⟩
  case bit.bit a b => exact decidable_of_iff (a = b) ⟨congrArg Word.bit,Word.bit.inj⟩
  case boxed.boxed a b => exact decidable_of_iff (a = b) ⟨congrArg Word.boxed,Word.boxed.inj⟩
  all_goals exact isFalse (fun h => nomatch h)

structure Entry where
  results : List Base
  calls : Array Nat

structure Row where
  raw : Body
  entries : Array (Option Entry)
  actual : Array (Command Word)

abbrev File := Array Row

def tag : Base → Nat
  | .int => 0
  | .bool => 1
  | .str => 2
  | .rat => 3
  | .float => 4

def address (i : Nat) (b : Base) := 6*i + tag b

def lookup (rs : File) (pc : Nat) : Option Entry := do
  let r ← rs[pc / 6]?
  (r.entries[pc % 6]?).join

/-- A call slot contains either a direct active entry or the SWITCH
sentinel. Body and entry indices match the Rust STRIDE=6 encoding. -/
def resolve (rs : File) (caller slot : Nat) (kind : Base) : Option Nat := do
  let e ← lookup rs caller
  let dest ← e.calls[slot]?
  let target := if dest % 6 = 5 then address (dest/6) kind else dest
  let _ ← lookup rs target
  return target

/-- Missing bodies are inaccessible from a valid address via resolve.
A dummy total extension keeps the general theorem independent of image
size without certifying invalid entry points. -/
def source (rs : File) (cells : Array Value) : Image :=
  ⟨fun i => (rs[i/6]?.map Row.raw).getD #[.ret],resolve rs,cells⟩

def measured (rs : File) (cells : Array Word) : Plan :=
  ⟨fun i => (rs[i/6]?.map Row.actual).getD #[.ret],resolve rs,cells⟩

def checkRow (r : Row) : Bool :=
  (index r.raw.code).isSome && 0 < r.raw.size &&
    r.raw.code[r.raw.size-1]? == some .ret && r.entries.size == 5 &&
    decide (r.raw.prepare.toList = r.actual.toList)

def check (rs : File) : Bool := rs.toList.all checkRow

variable {r : Row} {rs : File}

theorem checked_row (h : checkRow r = true) :
    r.raw.Good ∧ r.raw.prepare = r.actual := by
  simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ok,sz⟩,last⟩,_⟩,eq⟩ := h
  refine ⟨⟨accepted_iff.mp (Option.isSome_iff_exists.mp ok),sz,?_⟩,?_⟩
  · intro p hp ne
    apply Nat.lt_of_not_ge; intro h'
    exact ne (by rw [show p = r.raw.size - 1 by omega]; exact last)
  · simpa using congrArg List.toArray eq

theorem checked (h : check rs = true) (cells : Array Value) :
    (source rs cells).good ∧ (source rs cells).prepare = measured rs (cells.map pack) := by
  have rows (j : Nat) :
      ((source rs cells).body j).Good ∧
      ((source rs cells).body j).prepare = (measured rs (cells.map pack)).body j := by
    simp only [source,measured]
    cases e : rs[j/6]? with
    | some r =>
      have mem := Array.mem_of_getElem? e
      exact checked_row (List.all_eq_true.mp h r (by simpa using mem))
    | none =>
      change Body.Good #[.ret] ∧ Body.prepare #[.ret] = #[.ret]
      have dummy : checkRow ⟨#[.ret],#[none,none,none,none,none],#[.ret]⟩ = true := by decide +kernel
      exact checked_row dummy
  exact ⟨fun j => (rows j).1,congrArg (fun code => Plan.mk code (resolve rs) (cells.map pack))
    (funext fun j => (rows j).2)⟩

theorem all_inputs (h : check rs = true) (cells : Array Value) (i budget : Nat)
    (arg : Value) (e : Entry) (_found : lookup rs (address i arg.kind) = some e) :
    ∃ out n m,
      Dispatches (original (source rs cells)) (start (address i arg.kind) budget arg) n out ∧
      Dispatches (prepared (measured rs (cells.map pack)))
        (start (address i arg.kind) budget (pack arg)) m out ∧ m ≤ n ∧ n ≤ 3*m := by
  obtain ⟨ok,eq⟩ := checked h cells
  rw [← eq]
  exact total ok _ _ _

/-- An eval starts at a Boolean entry, with a single false argument
and an empty temporary stack. The trace includes the actual packed
cell values and the reported result (or failure). -/
structure Sample where
  body : Nat
  budget : Nat
  cells : Array Word
  dispatches : Nat
  out : Outcome

def Sample.entry (s : Sample) := address s.body .bool

def admits (e : Entry) : Outcome → Bool
  | .ok v => e.results.contains v.kind
  | .abort _ | .timeout => true
  | .stuck => false

def matchesAt (n : Nat) (out : Outcome) (plan : Plan) (i : Nat) (budget : Nat) : Bool :=
  match steps (prepared plan) n (start i budget (.bit false)) with
  | .done observed => decide (observed = out)
  | .live _ => false

def sample (rs : File) (s : Sample) : Bool :=
  match lookup rs s.entry with
  | some e =>
    admits e s.out &&
      decide (((s.cells.map unpack).map pack).toList = s.cells.toList) &&
      matchesAt s.dispatches s.out (measured rs s.cells) s.entry s.budget
  | none => false

/-- A successful sample compares the *actual* commands with the
result, then transfers this fact to the unfused machine. The reported
n limits the packed dispatches. The mask is checked on the concrete
observation and is not an assumption that the whole program is typed. -/
theorem observed (h : check rs = true) {s : Sample} (hs : sample rs s = true) :
    (∃ e, lookup rs s.entry = some e ∧ admits e s.out = true) ∧
    steps (prepared (measured rs s.cells)) s.dispatches
      (start s.entry s.budget (.bit false)) = .done s.out ∧
    steps (original (source rs (s.cells.map unpack))) (3*s.dispatches)
      (start s.entry s.budget (.bit false)) = .done s.out := by
  unfold sample at hs
  cases found : lookup rs s.entry with
  | none => simp [found] at hs
  | some e =>
    simp only [found,Bool.and_eq_true,decide_eq_true_eq] at hs
    obtain ⟨⟨admit,eq⟩,result⟩ := hs
    have ce : (s.cells.map unpack).map pack = s.cells :=
      by simpa only [Array.toArray_toList] using congrArg List.toArray eq
    have exec : steps (prepared (measured rs s.cells)) s.dispatches
        (start s.entry s.budget (.bit false)) = .done s.out := by
      unfold matchesAt at result
      split at result
      · rename_i v ev
        exact ev.trans (congrArg _ (of_decide_eq_true result))
      · contradiction
    refine ⟨⟨e,rfl,admit⟩,exec,?_⟩
    let g := source rs (s.cells.map unpack)
    obtain ⟨ok,pe⟩ := checked h (s.cells.map unpack)
    rw [ce] at pe
    have r : (start s.entry s.budget (Value.bit false)).Ready g.labels :=
      ⟨(ok _).start.1,by simp⟩
    apply prepared_to_original ok r
    rw [pe]
    simp only [Status.translate,start,State.translate,Frame.rename,Image.ρ,(ok _).start.2]
    simpa [start,pack] using exec

/-! ## Scalar inference outputs

These are the VM's public body signatures, distinct from source-level
Script::schemes. For each input atom the specialized entry exists iff
the inferred upper mask allows it. On success its *entire* result mask
is the lower mask, joined with that input exactly when forwarded. -/

structure Signature where
  upper : List Base
  lower : List Base
  forwards : Bool

def atoms : List Base := [.int,.bool,.str,.rat,.float]

theorem exhaustive (a : Base) : a ∈ atoms := by cases a <;> simp [atoms]

def checkAt (rs : File) (i : Nat) (s : Signature) (a : Base) : Bool :=
  match lookup rs (address i a) with
  | none => !s.upper.contains a
  | some e => s.upper.contains a && atoms.all fun b =>
      e.results.contains b == (s.lower.contains b || (s.forwards && b == a))

def signatures (rs : File) (privateCount : Nat) (published : Array Signature) : Bool :=
  rs.size == published.size + privateCount &&
    (List.range published.size).all fun i =>
      match published[i]? with
      | none => false
      | some s => atoms.all (checkAt rs i s)

variable {privateCount : Nat} {published : Array Signature} {i : Nat} {sig : Signature}

theorem specialized (h : signatures rs privateCount published = true) (row : published[i]? = some sig)
    (a : Base) :
    (a ∈ sig.upper ↔ ∃ e, lookup rs (address i a) = some e) ∧
    ∀ e, lookup rs (address i a) = some e → ∀ b,
      (b ∈ e.results ↔ b ∈ sig.lower ∨ (sig.forwards = true ∧ b = a)) := by
  have all := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 i
    (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp row).choose)
  rw [row] at all
  have atA : checkAt rs i sig a = true := List.all_eq_true.mp all a (exhaustive a)
  unfold checkAt at atA
  cases e : lookup rs (address i a) with
  | none => simp [e] at atA; simp [atA]
  | some r =>
    simp only [e,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true] at atA
    constructor
    · exact ⟨fun _ => ⟨_,rfl⟩,fun _ => atA.1⟩
    intro entry eq b
    cases eq
    have eq := beq_iff_eq.mp (atA.2 b (exhaustive b))
    simpa using Bool.eq_iff_iff.mp eq

/-- Combine raw signature specialization with actual plan equality.
For every input allowed by inference the two executions agree. This
statement does not infer type safety from their agreement. -/
theorem admitted (checkedFile : check rs = true)
    (h : signatures rs privateCount published = true) (row : published[i]? = some sig)
    (cells : Array Value) (arg : Value) (budget : Nat) (allowed : arg.kind ∈ sig.upper) :
    ∃ e, lookup rs (address i arg.kind) = some e ∧
      (∀ b, b ∈ e.results ↔ b ∈ sig.lower ∨ (sig.forwards = true ∧ b = arg.kind)) ∧
      ∃ out n m,
        Dispatches (original (source rs cells)) (start (address i arg.kind) budget arg) n out ∧
        Dispatches (prepared (measured rs (cells.map pack)))
          (start (address i arg.kind) budget (pack arg)) m out ∧ m ≤ n ∧ n ≤ 3*m := by
  obtain ⟨domain,results⟩ := specialized h row arg.kind
  obtain ⟨e,eq⟩ := domain.mp allowed
  exact ⟨e,eq,results e eq,all_inputs checkedFile cells i budget arg e eq⟩

end Yulang.Jump.VM.Replay
