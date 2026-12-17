import Yulang.ArrowByteProgram
import Yulang.WindowArrowImageRuns

/-!
# Runtime data with code addresses

The stack, closures, saved handlers and recursive environments all contain
addresses. The two conversions in this file establish the relation to the
tree-based interpreter. Translation of an outside input happens once at
the interface. A transition never translates or reads back an object.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode

open OperationalTyping (Boundary)
open Directed (Occurrence)
open Image (Word)
open Byte (Addr PC compile build read_compile read_build)

variable {n : Nat} {Key : Type}

mutual
inductive Item (n : Nat) (Key : Type) where
  | leaf (a : Word)
  | pair (x y : Item n Key)
  | emptyRecord
  | record (i : Nat) (x tail : Item n Key)
  | variant (i : Nat) (x : Item n Key)
  | closure (body : Addr n Key Word) (env : List (Work n Key))
  | resume (stack : List (Segment n Key))
  | external (handle : Word)
  | abort

inductive Work (n : Nat) (Key : Type) where
  | value (v : Item n Key)
  | ask (m : Occurrence n Key) (d : Item n Key) (stack : List (Segment n Key))
  | eval (e : Addr n Key Word) (env : List (Work n Key))
  | code (program : PC n Key Word) (env : List (Work n Key))
  | fix (rhs : Addr n Key Word) (env : List (Work n Key))
  | frame (x : Work n Key) (plain : Plain n Key)
  | seal (x : Work n Key) (wall : Wall n Key)
  | stuck
  | abort (diagnostic : Word)

inductive Plain (n : Nat) (Key : Type) where
  | group (tail : PC n Key Word) (env : List (Work n Key))
  | apply (x : Work n Key)
  | letE (body : Addr n Key Word) (env : List (Work n Key))
  | branch (yes no : Work n Key)
  | left (y : Work n Key)
  | right (x : Item n Key)
  | fst
  | snd
  | first (i : Nat) (tail : Work n Key)
  | rest (i : Nat) (x : Item n Key)
  | field (i : Nat)
  | variant (i : Nat)
  | emit (key : Key)
  | resume (stack : List (Segment n Key))
  | abort

inductive Wall (n : Nat) (Key : Type) where
  | seam
  | boundary (b : Boundary n Key)
  | handle (key : Key) (ret arm : Addr n Key Word) (env : List (Work n Key))

inductive Segment (n : Nat) (Key : Type) where
  | block (frames : List (Plain n Key)) (wall : Wall n Key)
end

abbrev Stack (n : Nat) (Key : Type) := List (Segment n Key)

structure State (n : Nat) (Key : Type) where
  focus : Work n Key
  stack : Stack n Key

inductive Pulse (n : Nat) (Key : Type) where
  | done (x : Item n Key)
  | request (m : Occurrence n Key) (d : Item n Key) (k : Stack n Key)
  | step (s : State n Key)
  | error
  | abort (diagnostic : Word)

abbrev Feed (n : Nat) (Key : Type) := Action (Item n Key) (Work n Key)

mutual
def Item.tree : Item n Key → Windows.Item n Key Word
  | .leaf x => .leaf x
  | .pair x y => .pair x.tree y.tree
  | .emptyRecord => .emptyRecord
  | .record i x t => .record i x.tree t.tree
  | .variant i x => .variant i x.tree
  | .closure body env => .closure body.read (env.map Work.tree)
  | .resume k => .resume (k.map Segment.tree)
  | .external x => .external x
  | .abort => .abort

def Work.tree : Work n Key → Windows.Work n Key Word
  | .value x => .value x.tree
  | .ask m d k => .ask m d.tree (k.map Segment.tree)
  | .eval e env => .eval e.read (env.map Work.tree)
  | .code p env => .code p.read (env.map Work.tree)
  | .fix e env => .fix e.read (env.map Work.tree)
  | .frame x f => .frame x.tree f.tree
  | .seal x w => .seal x.tree w.tree
  | .stuck => .stuck
  | .abort x => .abort x

def Plain.tree : Plain n Key → Windows.Plain n Key Word
  | .group p env => .group p.read (env.map Work.tree)
  | .apply x => .apply x.tree
  | .letE e env => .letE e.read (env.map Work.tree)
  | .branch yes no => .branch yes.tree no.tree
  | .left y => .left y.tree
  | .right x => .right x.tree
  | .fst => .fst
  | .snd => .snd
  | .first i x => .first i x.tree
  | .rest i x => .rest i x.tree
  | .field i => .field i
  | .variant i => .variant i
  | .emit k => .emit k
  | .resume k => .resume (k.map Segment.tree)
  | .abort => .abort

def Wall.tree : Wall n Key → Windows.Wall n Key Word
  | .seam => .seam
  | .boundary b => .boundary b
  | .handle k r a env => .handle k r.read a.read (env.map Work.tree)

def Segment.tree : Segment n Key → Windows.Segment n Key Word
  | .block ps h => .block (ps.map Plain.tree) h.tree
end

def State.tree (s : State n Key) : Windows.State n Key Word :=
  ⟨s.focus.tree, s.stack.map Segment.tree⟩

def Pulse.tree : Pulse n Key → Windows.Pulse n Key Word
  | .done x => .done x.tree
  | .request m x k => .request m x.tree (k.map Segment.tree)
  | .step s => .step s.tree
  | .error => .error
  | .abort x => .abort x

def intent : Feed n Key → Windows.Feed n Key Word
  | .answer v => .answer v.tree
  | .callResult x => .callResult x.tree
  | .callPayload x => .callPayload x.tree
  | .callResume x => .callResume x.tree

mutual
def putItem : Windows.Item n Key Word → Item n Key
  | .leaf x => .leaf x
  | .pair x y => .pair (putItem x) (putItem y)
  | .emptyRecord => .emptyRecord
  | .record i x t => .record i (putItem x) (putItem t)
  | .variant i x => .variant i (putItem x)
  | .closure body env => .closure (compile body) (env.map putWork)
  | .resume k => .resume (k.map putSegment)
  | .external x => .external x
  | .abort => .abort

def putWork : Windows.Work n Key Word → Work n Key
  | .value x => .value (putItem x)
  | .ask m d k => .ask m (putItem d) (k.map putSegment)
  | .eval e env => .eval (compile e) (env.map putWork)
  | .code p env => .code (build p) (env.map putWork)
  | .fix e env => .fix (compile e) (env.map putWork)
  | .frame x f => .frame (putWork x) (putPlain f)
  | .seal x w => .seal (putWork x) (putWall w)
  | .stuck => .stuck
  | .abort x => .abort x

def putPlain : Windows.Plain n Key Word → Plain n Key
  | .group p env => .group (build p) (env.map putWork)
  | .apply x => .apply (putWork x)
  | .letE e env => .letE (compile e) (env.map putWork)
  | .branch yes no => .branch (putWork yes) (putWork no)
  | .left y => .left (putWork y)
  | .right x => .right (putItem x)
  | .fst => .fst
  | .snd => .snd
  | .first i x => .first i (putWork x)
  | .rest i x => .rest i (putItem x)
  | .field i => .field i
  | .variant i => .variant i
  | .emit k => .emit k
  | .resume k => .resume (k.map putSegment)
  | .abort => .abort

def putWall : Windows.Wall n Key Word → Wall n Key
  | .seam => .seam
  | .boundary b => .boundary b
  | .handle k r a env => .handle k (compile r) (compile a) (env.map putWork)

def putSegment : Windows.Segment n Key Word → Segment n Key
  | .block ps h => .block (ps.map putPlain) (putWall h)
end

def putState (s : Windows.State n Key Word) : State n Key :=
  ⟨putWork s.focus, s.stack.map putSegment⟩

def send : Windows.Feed n Key Word → Feed n Key
  | .answer v => .answer (putItem v)
  | .callResult x => .callResult (putWork x)
  | .callPayload x => .callPayload (putWork x)
  | .callResume x => .callResume (putWork x)

mutual
theorem putItem_eq (v : Windows.Item n Key Word) : (putItem v).tree = v := by
  cases v <;> simp only [putItem, Item.tree, putItem_eq, putEnv_eq, putStack_eq, read_compile]

theorem putWork_eq (x : Windows.Work n Key Word) : (putWork x).tree = x := by
  cases x <;> simp only [putWork, Work.tree, putWork_eq, putItem_eq, putPlain_eq, putWall_eq,
    putEnv_eq, putStack_eq, read_compile, read_build]

theorem putPlain_eq (p : Windows.Plain n Key Word) : (putPlain p).tree = p := by
  cases p <;> simp only [putPlain, Plain.tree, putWork_eq, putItem_eq, putEnv_eq, putStack_eq,
    read_compile, read_build]

theorem putWall_eq (h : Windows.Wall n Key Word) : (putWall h).tree = h := by
  cases h <;> simp only [putWall, Wall.tree, putEnv_eq, read_compile]

theorem putSegment_eq (s : Windows.Segment n Key Word) : (putSegment s).tree = s := by
  cases s <;> simp only [putSegment, Segment.tree, putPlains_eq, putWall_eq]

theorem putEnv_eq (env : List (Windows.Work n Key Word)) :
    (env.map putWork).map Work.tree = env := by
  cases env with
  | nil => rfl
  | cons x xs => rw [List.map_cons, List.map_cons, putWork_eq, putEnv_eq]

theorem putStack_eq (k : Windows.Stack n Key Word) :
    (k.map putSegment).map Segment.tree = k := by
  cases k with
  | nil => rfl
  | cons x xs => rw [List.map_cons, List.map_cons, putSegment_eq, putStack_eq]

theorem putPlains_eq (ps : List (Windows.Plain n Key Word)) :
    (ps.map putPlain).map Plain.tree = ps := by
  cases ps with
  | nil => rfl
  | cons x xs => rw [List.map_cons, List.map_cons, putPlain_eq, putPlains_eq]
end

theorem putState_eq (s : Windows.State n Key Word) : (putState s).tree = s := by
  rw [putState, State.tree, putWork_eq, putStack_eq]

theorem intent_send (f : Windows.Feed n Key Word) : intent (send f) = f := by
  cases f <;> simp [send,intent,putWork_eq,putItem_eq]

def handles (ids : List Nat) : List (Work n Key) :=
  ids.map fun i => .value (.external (Image.address i))

theorem tree_handles (ids : List Nat) :
    (handles (n := n) (Key := Key) ids).map Work.tree = Image.handles ids := by
  simp [handles,Image.handles,Function.comp_def,Work.tree,Item.tree]

/-- Persistent function table. The interpreter consults `globals`
directly when entering a recursive callee. -/
structure Runtime (n : Nat) (Key : Type) where
  lib : Array (PC n Key Word)
  globals : List (Work n Key)
  installed : globals = handles (List.range lib.size)

def Runtime.tree (R : Runtime n Key) : Image.Runtime n Key :=
  ⟨R.lib.map PC.read, R.globals.map Work.tree, by simp [Image.slots,R.installed,tree_handles]⟩

def assemble (R : Image.Runtime n Key) : Runtime n Key :=
  ⟨R.lib.map build, handles (Image.slots R.lib), by simp [Image.slots]⟩

theorem assemble_eq (R : Image.Runtime n Key) : (assemble R).tree = R := by
  have eq : (R.lib.map build).map PC.read = R.lib := by
    simp [Array.map_map,Function.comp_def,read_build]
  simp only [assemble, Runtime.tree, eq, tree_handles, ← R.installed]

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode
