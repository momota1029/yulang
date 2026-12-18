/-! Specialization of a closed dictionary member. The enclosing lookup
has already selected a unique method and fixed its input and output.
Only names with a known string type are assigned argument slots. -/
namespace Yulang.DirectDictionary

inductive Body (Name : Type) where
  | arg (name : Name)
  | lit (s : String)
  | append (left right : Body Name)
  | other

inductive Code (Slot : Type) where
  | read (slot : Slot)
  | text (s : String)
  | append (left right : Code Slot)

variable {Name Slot α : Type} (resolve : Name → Option Slot)

def build : Body Name → Option (Code Slot)
  | .arg x => Code.read <$> resolve x
  | .lit s => some (.text s)
  | .append a b => return .append (← build a) (← build b)
  | .other => none

variable (input : Slot → α) (literal : String → α) (join : α → α → α)

def run : Code Slot → α
  | .read i => input i
  | .text s => literal s
  | .append a b => join (run a) (run b)

def interpret : Body Name → Option α
  | .arg x => input <$> resolve x
  | .lit s => some (literal s)
  | .append a b => return join (← interpret a) (← interpret b)
  | .other => none

/-- No associativity, commutativity or identity of join is required.
The same code can be used with different arguments at each site. -/
theorem exact (body : Body Name) :
    (build resolve body).map (run input literal join) =
      interpret resolve input literal join body := by
  induction body with
  | arg x => cases h : resolve x <;> simp [build, interpret, h, run]
  | lit s => rfl
  | other => rfl
  | append a b ha hb =>
    simp only [build, interpret, ← ha, ← hb]
    cases build resolve a <;> cases build resolve b <;> rfl

end Yulang.DirectDictionary
