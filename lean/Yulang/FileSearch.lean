import Std

/-! File modules (§2.3). A path is lexical, whereas identity for
cycle detection is canonical. Distinct paths to one physical file can
still make a declaration ambiguous. A directory entry mod.yu contributes
only one search directory. -/
namespace Yulang.FileSearch

structure Path where
  dir : List String
  stem : String
  deriving DecidableEq, Repr

def forms (dir : List String) (name : String) : List Path :=
  [⟨dir, name⟩, ⟨dir ++ [name], "mod"⟩]

def candidates (parent : Path) (name : String) : List Path :=
  forms parent.dir name ++
  if parent.stem = "mod" then [] else forms (parent.dir ++ [parent.stem]) name

theorem bounded (parent : Path) (name : String) :
    (candidates parent name).length ≤ 4 := by
  unfold candidates
  split <;> simp [forms]

/-- Exactly one available lexical path. -/
def choose (xs : List Path) : Option Path :=
  match xs with
  | [] => none
  | x :: more => if ∀ y ∈ more, y = x then some x else none

theorem choose_exact (xs : List Path) (x : Path) :
    choose xs = some x ↔ x ∈ xs ∧ ∀ y ∈ xs, y = x := by
  cases xs with
  | nil => simp [choose]
  | cons a rest =>
    simp only [choose]
    constructor
    · split
      · rename_i allEq
        intro eq
        cases Option.some.inj eq
        exact ⟨.head _, fun y h => (List.mem_cons.mp h).elim id (allEq y)⟩
      · simp
    · rintro ⟨_,single⟩
      have eq := single a (.head _)
      subst a
      have allEq : ∀ y ∈ rest, y = x := fun y h => single y (.tail _ h)
      simpa using allEq

structure File (A : Type) where
  identity : Nat
  child : String → Option Bool
  body : A

abbrev Disk (A : Type) := Path → Option (File A)

variable {A : Type} (disk : Disk A)

def select (parent : Path) (name : String) :=
  choose ((candidates parent name).filter fun p => (disk p).isSome)

def Unique (parent : Path) (name : String) (path : Path) : Prop :=
  path ∈ candidates parent name ∧ (disk path).isSome ∧
    ∀ p ∈ candidates parent name, (disk p).isSome → p = path

theorem select_exact (parent : Path) (name : String) (path : Path) :
    select disk parent name = some path ↔ Unique disk parent name path := by
  simp [select, choose_exact, Unique, and_assoc]

/-- Test uniqueness before testing cycles. Once the first child has
been entered, only public module segments are accessible. -/
def follow (seen : List Nat) (localAccess : Bool) (parent : Path) (file : File A) :
    List String → Option (File A)
  | [] => some file
  | name :: more => do
    let pub ← file.child name
    guard (localAccess || pub)
    let path ← select disk parent name
    let next ← disk path
    guard (next.identity ∉ file.identity :: seen)
    follow (file.identity :: seen) false path next more

def Route (seen : List Nat) (localAccess : Bool) (parent : Path) (file : File A)
    (dest : File A) : List String → Prop
  | [] => file = dest
  | name :: more =>
    ∃ pub, file.child name = some pub ∧ (localAccess || pub) = true ∧
    ∃ path, Unique disk parent name path ∧
    ∃ next, disk path = some next ∧ next.identity ∉ file.identity :: seen ∧
      Route (file.identity :: seen) false path next dest more

theorem follow_exact (seen : List Nat) (localAccess : Bool) (parent : Path)
    (file dest : File A) (names : List String) :
    follow disk seen localAccess parent file names = some dest ↔
      Route disk seen localAccess parent file dest names := by
  induction names generalizing seen localAccess parent file with
  | nil => simp [follow, Route]
  | cons name more ih =>
    simp only [follow, Route, bind, Option.bind_eq_some_iff, select_exact, ih]
    simp [guard, and_assoc]

end Yulang.FileSearch
