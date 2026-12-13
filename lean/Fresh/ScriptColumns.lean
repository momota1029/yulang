import Fresh.ScriptList

/-! §3.2 and §5.8. A list of fixed-width tuples stores one persistent
    buffer per field. A single walk through the computation constructs
    the whole product, including the empty case of a rejected branch. -/
namespace Fresh.ScriptList.Columns
open Effect Effect.Logic
variable {α : Type} {w n : Nat}

abbrev Row (w : Nat) (α : Type) := Fin w → α

structure Table (w : Nat) (α : Type) where
  size : Nat
  cells : Fin w → Buffer α
  aligned : ∀ f, (read (cells f)).length = size

def pack (xs : List (Row w α)) : Table w α where
  size := xs.length
  cells f := ⟨.leaf (xs.map (· f)), trivial⟩
  aligned f := by simp [read,Chunk.flatten_exact,Chunk.items]

def append (l r : Table w α) : Table w α where
  size := l.size + r.size
  cells f := merge (l.cells f) (r.cells f)
  aligned f := by rw [read_merge,List.length_append,l.aligned,r.aligned]

def rows (t : Table w α) : List (Row w α) :=
  List.ofFn fun i : Fin t.size => fun f =>
    (read (t.cells f))[i.val]'(by rw [t.aligned]; exact i.isLt)

theorem field (t : Table w α) (f : Fin w) :
    (rows t).map (· f) = read (t.cells f) := by
  apply List.ext_getElem
  · simp [rows,t.aligned]
  · intro i a b
    simp [rows]

theorem unpack (xs : List (Row w α)) : rows (pack xs) = xs := by
  apply List.ext_getElem
  · simp [rows,pack]
  · intro i a b
    funext f
    have eq : (rows (pack xs)).map (· f) = xs.map (· f) := by
      rw [field]
      simp [pack,read,Chunk.flatten_exact,Chunk.items]
    have item := congrArg (fun ys => ys[i]?) eq
    simpa only [List.getElem?_map,List.getElem?_eq_getElem a,List.getElem?_eq_getElem b,
      Option.map_some, Option.some.injEq] using item

theorem combine (l r : Table w α) : rows (append l r) = rows l ++ rows r := by
  apply List.ext_getElem
  · simp [rows,append]
  · intro i a b
    funext f
    have eq : (rows (append l r)).map (· f) = (rows l ++ rows r).map (· f) := by
      rw [List.map_append, field,field,field]
      exact read_merge (l.cells f) (r.cells f)
    have item := congrArg (fun xs => xs[i]?) eq
    simpa only [List.getElem?_map,List.getElem?_eq_getElem a,List.getElem?_eq_getElem b,
      Option.map_some, Option.some.injEq] using item

/-- All fields have the same bounds check. Lookup touches at most
    the height of the corresponding chunk tree, even on a miss. -/
theorem lookup (t : Table w α) (i : Nat) (f : Fin w) :
    ((t.cells f).val.seek i).2 = (rows t)[i]?.map (· f) ∧
    ((t.cells f).val.seek i).1 ≤ (t.cells f).val.height := by
  rw [← List.getElem?_map, field]
  exact Chunk.seek_exact _ (t.cells f).property i

def gather (s : Search n) : Trace n (Row w α) → Trace n (Table w α)
  | .ret v => .ret (pack [v])
  | .ask o x k =>
    if o = s.pick then
      (gather s (k 0)).bind fun l => (gather s (k 1)).bind fun r => .ret (append l r)
    else if o = s.reject then .ret (pack [])
    else .ask o x fun i => gather s (k i)

theorem all_paths (s : Search n) (t : Trace n (Row w α)) :
    (gather s t).bind (fun b => .ret (rows b)) = Logic.collect s t := by
  induction t with
  | ret v => simp [gather,Logic.collect,Trace.bind,unpack]
  | ask o x k ih =>
    rw [gather,Logic.collect]
    split
    · rw [Logic.append,← ih 0,← ih 1]
      simp only [Trace.assoc,Trace.bind,combine]
    split
    · simp [Trace.bind,unpack]
    · simp only [Trace.bind,ih]

end Fresh.ScriptList.Columns
