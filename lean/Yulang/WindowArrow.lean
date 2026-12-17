import Yulang.ArrowPackets

/-!
# Persistent windows for the universal object machine

Plain frames between two delimiters form one immutable list, innermost
first. An active stack keeps segments innermost first. A suspension keeps
references to the segments in the opposite order. Appending one skipped
segment and consuming a plain frame touch only list heads.

Closures, the argument job of an application, request payloads and
replies can themselves contain continuations. All of them use the new
representation. Only at the interface of an arbitrary external function
do we convert to and from the original representation.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows

open Directed (Occurrence Capturable raw)
open OperationalTyping (Boundary)

variable {n : Nat} {Key Atom : Type}

mutual
inductive Item (n : Nat) (Key Atom : Type) where
  | leaf (a : Atom)
  | pair (x y : Item n Key Atom)
  | emptyRecord
  | record (i : Nat) (x tail : Item n Key Atom)
  | variant (i : Nat) (x : Item n Key Atom)
  | closure (body : Term n Key Atom) (env : List (Work n Key Atom))
  | resume (stack : List (Segment n Key Atom))
  | external (handle : Atom)
  | abort

inductive Work (n : Nat) (Key Atom : Type) where
  | value (v : Item n Key Atom)
  | ask (m : Occurrence n Key) (d : Item n Key Atom) (stack : List (Segment n Key Atom))
  | eval (e : Term n Key Atom) (env : List (Work n Key Atom))
  | code (program : Program n Key Atom) (env : List (Work n Key Atom))
  | fix (rhs : Term n Key Atom) (env : List (Work n Key Atom))
  | frame (x : Work n Key Atom) (plain : Plain n Key Atom)
  | seal (x : Work n Key Atom) (wall : Wall n Key Atom)
  | stuck
  | abort (diagnostic : Atom)

inductive Plain (n : Nat) (Key Atom : Type) where
  | group (tail : Program n Key Atom) (env : List (Work n Key Atom))
  | apply (x : Work n Key Atom)
  | letE (body : Term n Key Atom) (env : List (Work n Key Atom))
  | branch (yes no : Work n Key Atom)
  | left (y : Work n Key Atom)
  | right (x : Item n Key Atom)
  | fst
  | snd
  | first (i : Nat) (tail : Work n Key Atom)
  | rest (i : Nat) (x : Item n Key Atom)
  | field (i : Nat)
  | variant (i : Nat)
  | emit (key : Key)
  | resume (stack : List (Segment n Key Atom))
  | abort

inductive Wall (n : Nat) (Key Atom : Type) where
  | seam
  | boundary (b : Boundary n Key)
  | handle (key : Key) (ret arm : Term n Key Atom) (env : List (Work n Key Atom))

inductive Segment (n : Nat) (Key Atom : Type) where
  | block (frames : List (Plain n Key Atom)) (wall : Wall n Key Atom)
end

abbrev Stack (n : Nat) (Key Atom : Type) := List (Segment n Key Atom)
abbrev Edge (n : Nat) (Key Atom : Type) := Plain n Key Atom ⊕ Wall n Key Atom

def fill (x : Job n Key Atom) : Option (Frame n Key Atom) → Job n Key Atom
  | none => x
  | some f => .chain x f

mutual
def Item.read : Item n Key Atom → Object n Key Atom
  | .leaf x => .leaf x
  | .pair x y => .pair x.read y.read
  | .emptyRecord => .emptyRecord
  | .record i x t => .record i x.read t.read
  | .variant i x => .variant i x.read
  | .closure body env => .closure body (env.map Work.read)
  | .resume k => .resume (k.flatMap Segment.read)
  | .external x => .external x
  | .abort => .abort

def Work.read : Work n Key Atom → Job n Key Atom
  | .value x => .value x.read
  | .ask m d k => .ask m d.read (k.flatMap Segment.read)
  | .eval e env => .eval e (env.map Work.read)
  | .code p env => .code p (env.map Work.read)
  | .fix e env => .fix e (env.map Work.read)
  | .frame x f => .chain x.read f.read
  | .seal x w => fill x.read w.read
  | .stuck => .stuck
  | .abort x => .abort x

def Plain.read : Plain n Key Atom → Frame n Key Atom
  | .group p env => .group p (env.map Work.read)
  | .apply x => .apply x.read
  | .letE e env => .letE e (env.map Work.read)
  | .branch yes no => .branch yes.read no.read
  | .left y => .left y.read
  | .right x => .right x.read
  | .fst => .fst
  | .snd => .snd
  | .first i x => .first i x.read
  | .rest i x => .rest i x.read
  | .field i => .field i
  | .variant i => .variant i
  | .emit k => .emit k
  | .resume k => .resume (k.flatMap Segment.read)
  | .abort => .abort

def Wall.read : Wall n Key Atom → Option (Frame n Key Atom)
  | .seam => none
  | .boundary b => some (.boundary b)
  | .handle k r a env => some (.handle k r a (env.map Work.read))

def Segment.read : Segment n Key Atom → List (Frame n Key Atom)
  | .block ps h => h.read.toList ++ (ps.map Plain.read).reverse
end

def push (frame : Plain n Key Atom) : Stack n Key Atom → Stack n Key Atom
  | [] => [.block [frame] .seam]
  | .block ps wall :: rest => .block (frame :: ps) wall :: rest

def add (outer : Stack n Key Atom) : Edge n Key Atom → Stack n Key Atom
  | .inl f => push f outer
  | .inr w => .block [] w :: outer

def pack (edges : List (Edge n Key Atom)) := (edges.foldl add []).reverse

def enclose (body : Work n Key Atom) : Edge n Key Atom → Work n Key Atom
  | .inl f => .frame body f
  | .inr w => .seal body w

mutual
def encode : Object n Key Atom → Item n Key Atom
  | .leaf a => .leaf a
  | .pair x y => .pair (encode x) (encode y)
  | .emptyRecord => .emptyRecord
  | .record i x t => .record i (encode x) (encode t)
  | .variant i x => .variant i (encode x)
  | .closure body env => .closure body (env.map load)
  | .resume k => .resume (pack (k.map splitFrame))
  | .external x => .external x
  | .abort => .abort

def load : Job n Key Atom → Work n Key Atom
  | .value x => .value (encode x)
  | .ask m d k => .ask m (encode d) (pack (k.map splitFrame))
  | .eval e env => .eval e (env.map load)
  | .code p env => .code p (env.map load)
  | .fix e env => .fix e (env.map load)
  | .chain x f => enclose (load x) (splitFrame f)
  | .stuck => .stuck
  | .abort x => .abort x

def splitFrame : Frame n Key Atom → Edge n Key Atom
  | .group p env => .inl (.group p (env.map load))
  | .apply x => .inl (.apply (load x))
  | .letE e env => .inl (.letE e (env.map load))
  | .branch yes no => .inl (.branch (load yes) (load no))
  | .left y => .inl (.left (load y))
  | .right x => .inl (.right (encode x))
  | .fst => .inl .fst
  | .snd => .inl .snd
  | .first i t => .inl (.first i (load t))
  | .rest i x => .inl (.rest i (encode x))
  | .field i => .inl (.field i)
  | .variant i => .inl (.variant i)
  | .emit k => .inl (.emit k)
  | .boundary b => .inr (.boundary b)
  | .handle k r a env => .inr (.handle k r a (env.map load))
  | .resume k => .inl (.resume (pack (k.map splitFrame)))
  | .abort => .inl .abort
end

def edge : Edge n Key Atom → Option (Frame n Key Atom)
  | .inl f => some f.read
  | .inr w => w.read

def saved (k : Stack n Key Atom) : List (Frame n Key Atom) := k.flatMap Segment.read

def active (stack : Stack n Key Atom) := saved stack.reverse

theorem active_cons (g : Segment n Key Atom) (s : Stack n Key Atom) :
    active (g :: s) = active s ++ g.read := by
  simp [active, saved]

theorem active_push (f : Plain n Key Atom) (s : Stack n Key Atom) :
    active (push f s) = active s ++ [f.read] := by
  cases s with
  | nil => simp [push, active, saved, Segment.read, Wall.read]
  | cons g gs =>
    obtain ⟨ps,w⟩ := g
    simp [push, active_cons, Segment.read, List.append_assoc]

theorem active_add (e : Edge n Key Atom) (s : Stack n Key Atom) :
    active (add s e) = active s ++ (edge e).toList := by
  cases e with
  | inl f => exact active_push _ _
  | inr w => simp [add, active_cons, Segment.read, edge]

theorem pack_exact (es : List (Edge n Key Atom)) :
    saved (pack es) = es.filterMap edge := by
  have general (s : Stack n Key Atom) :
      active (es.foldl add s) = active s ++ es.filterMap edge := by
    induction es generalizing s with
    | nil => simp
    | cons e es ih =>
      rw [List.foldl_cons, ih, active_add]
      cases h : edge e <;> simp [h]
  exact general []

theorem read_enclose (x : Work n Key Atom) (e : Edge n Key Atom) :
    (enclose x e).read = fill x.read (edge e) := by
  cases e <;> simp [enclose, edge, Work.read, fill]

theorem saved_eq (s : Stack n Key Atom) : saved s = s.flatMap Segment.read := rfl

mutual
theorem read_encode (v : Object n Key Atom) : (encode v).read = v := by
  cases v <;> simp only [encode, Item.read, read_encode, read_jobs, read_stack, ← saved_eq]

theorem read_load (x : Job n Key Atom) : (load x).read = x := by
  cases x <;> simp only [load, Work.read, read_enclose, read_load, read_edge, read_encode,
    read_jobs, read_stack, ← saved_eq, fill]

theorem read_edge (f : Frame n Key Atom) : edge (splitFrame f) = some f := by
  cases f <;> simp only [splitFrame, edge, Plain.read, Wall.read, read_load, read_encode,
    read_jobs, read_stack, ← saved_eq]

theorem read_jobs (env : List (Job n Key Atom)) : (env.map load).map Work.read = env := by
  cases env with
  | nil => rfl
  | cons x xs => rw [List.map_cons, List.map_cons, read_load, read_jobs]

theorem read_stack (ks : List (Frame n Key Atom)) :
    saved (pack (ks.map splitFrame)) = ks := by
  cases ks with
  | nil => rfl
  | cons f fs =>
    rw [pack_exact, List.map_cons, List.filterMap_cons, read_edge, ← pack_exact, read_stack]
end

end Yulang.UnifiedInference.ArrowPackets.Windows
