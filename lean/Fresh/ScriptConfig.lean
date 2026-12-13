import Std

/-! Yulang2 lib/std/text/config.yu. The reference keeps each section's
    entries in order and looks up the first match in reverse. A flat
    immutable list of triples supports the same query by a forward walk. -/
namespace Fresh.ScriptConfig

abbrev Text := List Char

inductive Line where
  | ignore
  | header (name : Text)
  | entry (key value : Text)

-- Unicode White_Space, as for char_is_whitespace in the old VM.
def space (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || (8192 ≤ n && n ≤ 8202) ||
    [32, 133, 160, 5760, 8232, 8233, 8239, 8287, 12288].contains n

def trim (s : Text) := ((s.dropWhile space).reverse.dropWhile space).reverse

def classify (raw : Text) : Line :=
  let s := trim raw
  if s.isEmpty || s.head? == some '#' then .ignore
  else if s.head? == some '[' && s.getLast? == some ']' then
    .header (trim s.tail.dropLast)
  else
    let key := s.takeWhile (· != '=')
    match s.drop key.length with
    | _ :: value => .entry (trim key) (trim value)
    | [] => .ignore

abbrev Grouped := Text × (Text → List (Text × Text))
abbrev Flat := Text × List (Text × Text × Text)

def group (g : Grouped) : Line → Grouped
  | .ignore => g
  | .header name => (name, g.2)
  | .entry k v => (g.1, fun s => if g.1 = s then g.2 s ++ [(k,v)] else g.2 s)

def push (f : Flat) : Line → Flat
  | .ignore => f
  | .header name => (name, f.2)
  | .entry k v => (f.1, f.2 ++ [(f.1,k,v)])

def lookup (g : Grouped) (s k : Text) :=
  ((g.2 s).reverse.find? (fun p => decide (p.1 = k))).map Prod.snd

def scan (f : Flat) (s k : Text) : Option Text :=
  f.2.foldl (fun old p => if p.1 = s ∧ p.2.1 = k then some p.2.2 else old) none

def Rel (g : Grouped) (f : Flat) : Prop :=
  g.1 = f.1 ∧ ∀ s k, lookup g s k = scan f s k

theorem step {g : Grouped} {f : Flat} (h : Rel g f) (line : Line) :
    Rel (group g line) (push f line) := by
  obtain ⟨current, all⟩ := h
  cases line with
  | ignore => exact ⟨current, all⟩
  | header _ => exact ⟨rfl, all⟩
  | entry key value =>
    refine ⟨current, fun s k => ?_⟩
    have prev := all s k
    unfold lookup scan at prev
    by_cases hs : f.1 = s
    · by_cases hk : key = k <;>
        simp [lookup, scan, group, push, current, hs, hk, prev]
    · simp [lookup, scan, group, push, current, hs, prev]

theorem walk (lines : List Line) {g : Grouped} {f : Flat} (h : Rel g f) :
    Rel (lines.foldl group g) (lines.foldl push f) := by
  induction lines generalizing g f with
  | nil => exact h
  | cons l _ ih => exact ih (step h l)

def parse (source : Text) := (source.splitOn '\n').map classify

def reference (source s k : Text) :=
  lookup ((parse source).foldl group ([], fun _ => [])) s k

def run (source s k : Text) :=
  scan ((parse source).foldl push ([], [])) s k

theorem exact (source s k : Text) : run source s k = reference source s k :=
  ((walk (parse source) (g := ([], fun _ => [])) (f := ([], []))
    ⟨rfl, fun _ _ => rfl⟩).2 s k).symm

#guard run ['a', '=', '1', '\n', 'a', '=', '2'] [] ['a'] == some ['2']
#guard run ['=', '\n'] [] [] == some []
end Fresh.ScriptConfig
