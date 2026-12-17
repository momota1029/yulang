import Yulang.WindowByteRunProof

/-!
# Representability of arbitrary external packets

Building an external value compiles its code and pushes its saved
frames in restore order. This conversion is used only at the boundary.
The machine can exchange already represented values directly.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical

open Image (Word)
open Byte (compile build read_compile read_build)

variable {n : Nat} {Key : Type}

def pack (fs : List (Cell n Key)) : Saved n Key :=
  (fs.foldl push Storage.Stack.empty).parts

theorem pushed (fs : List (Cell n Key)) (s : Stack n Key) :
    (fs.foldl push s).cells = s.cells ++ fs := by
  induction fs generalizing s with
  | nil => simp
  | cons f fs ih => simp [ih,push_eq]

theorem pack_eq (fs : List (Cell n Key)) : Storage.saved (pack fs) = fs := by
  change (fs.foldl push Storage.Stack.empty).cells = _
  rw [pushed,Storage.Stack.empty_eq,List.nil_append]

theorem pushed_valid (fs : List (Cell n Key)) (s : Stack n Key)
    (a : ∀ f ∈ fs, Cell.Valid f) (b : StackValid s) :
    StackValid (fs.foldl push s) := by
  induction fs generalizing s with
  | nil => exact b
  | cons f fs ih =>
    exact ih _ (fun g m => a g (List.mem_cons_of_mem _ m)) (b.push (a _ (by simp)))

theorem pack_valid (fs : List (Cell n Key)) (a : ∀ f ∈ fs, Cell.Valid f) :
    SavedValid (pack fs) :=
  ⟨(pushed_valid fs .empty a .empty).1,by rwa [pack_eq]⟩

mutual
def putItem : Object n Key Word → Item n Key
  | .leaf x => .leaf x
  | .pair x y => .pair (putItem x) (putItem y)
  | .emptyRecord => .emptyRecord
  | .record i x t => .record i (putItem x) (putItem t)
  | .variant i x => .variant i (putItem x)
  | .closure body env => .closure (compile body) (env.map putWork)
  | .resume k => .resume (pack (k.map putCell))
  | .external x => .external x
  | .abort => .abort

def putWork : Job n Key Word → Work n Key
  | .value x => .value (putItem x)
  | .ask m d k => .ask m (putItem d) (pack (k.map putCell))
  | .eval e env => .eval (compile e) (env.map putWork)
  | .code p env => .code (build p) (env.map putWork)
  | .fix e env => .fix (compile e) (env.map putWork)
  | .chain x f => .frame (putWork x) (putCell f)
  | .stuck => .stuck
  | .abort x => .abort x

def putCell : Frame n Key Word → Cell n Key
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
  | .resume k => .resume (pack (k.map putCell))
  | .abort => .abort

  | .boundary b => .boundary b
  | .handle k r a env => .handle k (compile r) (compile a) (env.map putWork)

end

mutual
theorem putItem_eq (v : Object n Key Word) : (putItem v).read = v := by
  cases v <;> simp only [putItem,Item.read,putItem_eq,putEnv_eq,
    saved_eq,pack_eq,putStack_eq,read_compile]

theorem putWork_eq (x : Job n Key Word) : (putWork x).read = x := by
  cases x <;> simp only [putWork,Work.read,putWork_eq,putItem_eq,putCell_eq,
    putEnv_eq,saved_eq,pack_eq,putStack_eq,read_compile,read_build]

theorem putCell_eq (f : Frame n Key Word) : (putCell f).read = f := by
  cases f <;> simp only [putCell,Cell.read,putWork_eq,putItem_eq,putEnv_eq,
    saved_eq,pack_eq,putStack_eq,read_compile,read_build]

theorem putEnv_eq (env : List (Job n Key Word)) :
    (env.map putWork).map Work.read = env := by
  cases env with
  | nil => rfl
  | cons x xs => rw [List.map_cons,List.map_cons,putWork_eq,putEnv_eq]

theorem putStack_eq (k : List (Frame n Key Word)) :
    (k.map putCell).map Cell.read = k := by
  cases k with
  | nil => rfl
  | cons f fs => rw [List.map_cons,List.map_cons,putCell_eq,putStack_eq]
end

mutual
theorem putItem_valid (v : Object n Key Word) : (putItem v).Valid := by
  cases v <;> simp only [putItem] <;> constructor
  all_goals first
    | apply putItem_valid
    | apply putEnv_valid
    | exact pack_valid _ (putStack_valid _)

theorem putWork_valid (x : Job n Key Word) : (putWork x).Valid := by
  cases x <;> simp only [putWork] <;> constructor
  all_goals first
    | apply putItem_valid
    | apply putWork_valid
    | apply putCell_valid
    | apply putEnv_valid
    | exact pack_valid _ (putStack_valid _)

theorem putCell_valid (f : Frame n Key Word) : (putCell f).Valid := by
  cases f <;> simp only [putCell] <;> constructor
  all_goals first
    | apply putItem_valid
    | apply putWork_valid
    | apply putEnv_valid
    | exact pack_valid _ (putStack_valid _)

theorem putEnv_valid (env : List (Job n Key Word)) : EnvValid (env.map putWork) := by
  cases env with
  | nil => simp [EnvValid]
  | cons x xs => exact EnvValid.cons (putWork_valid x) (putEnv_valid xs)

theorem putStack_valid (k : List (Frame n Key Word)) :
    ∀ f ∈ k.map putCell, Cell.Valid f := by
  cases k with
  | nil => simp
  | cons f fs =>
    intro g mem
    rw [List.map_cons] at mem
    rcases List.mem_cons.mp mem with rfl | h
    · exact putCell_valid f
    · exact putStack_valid fs g h
end

def send : Windows.Input n Key Word → Feed n Key
  | .answer v => .answer (putItem v)
  | .callResult x => .callResult (putWork x)
  | .callPayload x => .callPayload (putWork x)
  | .callResume x => .callResume (putWork x)

theorem decode_send (i : Windows.Input n Key Word) : decode (send i) = i := by
  cases i <;> simp [send,decode,putItem_eq,putWork_eq]

theorem send_valid (i : Windows.Input n Key Word) : FeedValid (send i) := by
  cases i <;> simp [send,FeedValid,putItem_valid,putWork_valid]

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical
