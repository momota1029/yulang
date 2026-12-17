import Yulang.WindowByteControl

/-!
# Loading physical instruction indices

A Rust term is a nonempty vector. Each operand naming a child has to
point strictly backwards. This permits sharing and multiple roots.
Checking is independent of the number of paths through the code. Only the
last cell of each vector is used as an entry point.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Replay

open Image (Word)
open Byte (Addr Cells PC)

variable {n : Nat} {Key : Type}

def valid (code : Cells n Key Word) : Bool :=
  0 < code.size && (List.finRange code.size).all fun i =>
    code[i].children.all fun child => child < i.val

theorem valid_iff (code : Cells n Key Word) :
    valid code ↔ 0 < code.size ∧ Byte.Good code := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    true_implies, Byte.good_iff]
  exact and_congr_right fun _ => ⟨fun h i hi => h ⟨i,hi⟩, fun h i => h _ i.isLt⟩

def address (code : Cells n Key Word) (ok : valid code) : Addr n Key Word :=
  ⟨code, code.size - 1, ((valid_iff code).mp ok).2, by
     have := ((valid_iff code).mp ok).1
     omega⟩

theorem accepted (e : Term n Key Word) : valid (Byte.compile e).cells := by
  refine (valid_iff _).mpr ⟨?_,(Byte.compile e).valid⟩
  exact Nat.zero_lt_of_lt (Byte.compile e).bound

theorem address_compile (e : Term n Key Word) :
    address (Byte.compile e).cells (accepted e) = Byte.compile e := by
  rfl

def entry (terms : Array (Addr n Key Word)) (h : 0 < terms.size) : PC n Key Word :=
  ⟨terms,terms.size - 1,by omega⟩

theorem entry_build (p : Program n Key Word) :
    entry (Byte.build p).roots (Nat.zero_lt_of_lt (Byte.build p).bound) = Byte.build p := by
  cases p <;> simp [entry,Byte.build,Byte.link]

def prepare (lib : Array (PC n Key Word)) : Runtime n Key :=
  ⟨lib,handles (List.range lib.size),rfl⟩

theorem prepare_build (lib : Image.Library n Key) :
    prepare (lib.map Byte.build) = assemble (Image.prepare lib) := by
  simp [prepare, assemble, Image.prepare, Image.slots]

def start (R : Runtime n Key) (p : PC n Key Word) (outer : Env n Key) : State n Key :=
  ⟨.code p (R.globals ++ outer), []⟩

theorem start_tree (R : Runtime n Key) (p : PC n Key Word) (outer : Env n Key) :
    (start R p outer).tree =
      ⟨.code p.read (R.tree.globals ++ outer.map Work.tree),[]⟩ := by
  simp [start, State.tree, Work.tree, Runtime.tree]

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Replay
