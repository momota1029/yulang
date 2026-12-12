import Fresh.EffectRecFinite
import Yulang.StructuralDecisions

/-! The structural payload algebra is shared with §10.16. Arrows
    compare the actual marked event lists of the Branch interpreter.
    Row labels in a pattern are separate from nominal type labels. -/
namespace Fresh.Effect.Branch.Regular.Structural

abbrev Ground (n : Nat) := Yulang.StructuralBase.Ty (Events n)
variable {n : Nat}

def rowLe (x y : Events n) := x ⊆ y
def rowCheck (x y : Events n) := x.all fun a => decide (a ∈ y)

theorem row_exact (x y : Events n) : rowCheck x y = true ↔ rowLe x y := by
  simp only [rowCheck,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun h _ m => h _ m,fun h _ m => h m⟩

abbrev Subtype := @Yulang.StructuralBase.Subtype (Events n) rowLe
def check (x y : Ground n) := Yulang.StructuralDecisions.check rowCheck x y

theorem check_exact (x y : Ground n) : check x y = true ↔ Subtype x y :=
  Yulang.StructuralDecisions.check_exact rowCheck row_exact
    (fun l r _ m => r (l m)) x y

def profile (n : Nat) : Profile (Ground n) where
  integer := .base .int
  isInt x := check x (.base .int)
  isBool x := check x (.base .bool)

/-- A structural payload is opaque to tag matching. Split the primitive
    Boolean and positive unions at the boundary, retaining the entire
    structural tree for records, pairs and arrows. -/
def payload : Ground n → Form (Ground n)
  | .bottom => .zero
  | .union l r => .plus (payload l) (payload r)
  | .base .bool => .plus (.bit true) (.bit false)
  | a => .atom a

def scalar : Symbol (Ground n) → Ground n
  | .atom a => a
  | .bit _ => .base .bool
  | .edge _ _ => .top

theorem payload_exact (s : Env (Ground n)) (a b : Ground n) :
    (∀ x, (payload a).read s x → Subtype (scalar (symbol x)) b) ↔ Subtype a b := by
  induction a with
  | bottom => exact ⟨fun _ => .bottom _,fun _ _ h => False.elim h⟩
  | union l r u v =>
    constructor
    · exact fun h => .unionElim (u.mp fun x m => h x (.inl m)) (v.mp fun x m => h x (.inr m))
    · rintro h x (m|m)
      · exact u.mpr (.trans (.unionLeft _ _) h) x m
      · exact v.mpr (.trans (.unionRight _ _) h) x m
  | base a => cases a <;> simp [payload,Form.read,symbol,scalar]
  | _ => simp [payload,Form.read,symbol,scalar]

end Fresh.Effect.Branch.Regular.Structural
