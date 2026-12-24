import Std

/-! §8.5. One layer of the checked recursive JSON representation.
Slots denote children, not keys into an object dictionary. -/
namespace Yulang.StandardText

inductive Layer (V : Type) where
  | null
  | boolean (b : Bool)
  | number (raw : String)
  | string (s : String)
  | array (children : List V)
  | object (entries : List (String × V))

variable {A B : Type}

def children (f : A → B) : Layer A → Layer B
  | .null => .null
  | .boolean b => .boolean b
  | .number raw => .number raw
  | .string s => .string s
  | .array xs => .array (xs.map f)
  | .object pairs => .object (pairs.map fun (k, x) => (k, f x))

theorem restore (save : A → B) (read : B → A) (law : ∀ a, read (save a) = a) (v : Layer A) :
    children read (children save v) = v := by
  cases v with
  | array xs =>
    simp [children, List.map_map, show read ∘ save = id from funext law]
  | object pairs =>
    have h : (fun p : String × A => (p.1, read (save p.2))) = id := by
      funext p
      simp [law]
    simp [children, List.map_map, Function.comp_def, h]
  | _ => rfl

def keys : Layer A → List String
  | .object entries => entries.map Prod.fst
  | _ => []

theorem repeated_keys (save : A → B) (entries : List (String × A)) :
    keys (children save (.object entries)) = entries.map Prod.fst := by
  simp [children, keys, List.map_map, Function.comp_def]

theorem literal (save : A → B) (raw : String) :
    children save (.number raw) = .number raw := rfl

/-- The engine supplies a prefix and each non-overlapping match with
the gap after it. Both the gap and the matched text may be empty. -/
structure Scan where
  first : String
  rest : List (String × String)

def split (s : Scan) := s.first :: s.rest.map Prod.snd

def matchesOf (s : Scan) := s.rest.map Prod.fst

theorem split_size (s : Scan) :
    (split s).length = (matchesOf s).length + 1 := by
  simp [split, matchesOf]

def replace (replacement : String) (s : Scan) : String :=
  s.first ++ String.join (s.rest.map fun pair => replacement ++ pair.2)

theorem replace_step (pre matched gap replacement : String)
    (rest : List (String × String)) :
    replace replacement ⟨pre, (matched, gap) :: rest⟩ =
      pre ++ replacement ++ replace replacement ⟨gap, rest⟩ := by
  simp [replace, String.append_assoc]

def encodeCapture : Option String → String × Bool
  | none => ("", false)
  | some text => (text, true)

def readCapture (slot : String × Bool) : Option String :=
  if slot.2 then some slot.1 else none

theorem capture_order (xs : List (Option String)) :
    (xs.map encodeCapture).map readCapture = xs := by
  have law : readCapture ∘ encodeCapture = id := by
    funext x
    cases x <;> rfl
  simp [List.map_map, law]

end Yulang.StandardText
