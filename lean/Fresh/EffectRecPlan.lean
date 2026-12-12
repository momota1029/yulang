import Fresh.EffectRecSolve

/-! Feed the same plan used for finite case and catch to the graph
    solver. The integer and Boolean tests depend on the payload model. -/
namespace Fresh.Effect.Branch.Regular

structure Profile (A : Type) where
  integer : A
  isInt : A → Bool
  isBool : A → Bool

variable {N A : Type} {n : Nat}

def flat (f : Symbol A → Bool) : Demand A Nat where
  localOK _ h := f h = true
  test _ := f
  exact _ _ := Iff.rfl

theorem flat_exact (f : Symbol A → Bool) (q p) :
    (flat f).Allows q p ↔ f (symbol p) = true := by
  cases p with
  | tag => simp [Demand.Allows,flat,symbol]
  | _ => rfl

namespace Profile
variable (v : Profile A)

def numeric : Symbol A → Bool
  | .atom a => v.isInt a
  | _ => false

def boolean : Symbol A → Bool
  | .atom a => v.isBool a
  | .bit _ => true
  | _ => false

def observe : Open.Test → Query A
  | .impossible => ⟨.atom v.integer,flat (fun _ => false),0⟩
  | .closed d => ⟨lower v.integer d,flat (fun _ => false),0⟩
  | .integer d => ⟨lower v.integer d,flat v.numeric,0⟩
  | .boolean d => ⟨lower v.integer d,flat v.boolean,0⟩

def Meets (s : Env A) : Open.Test → Prop
  | .impossible => False
  | .closed d => ∀ p, ¬ (lower v.integer d).read s p
  | .integer d => ∀ p, (lower v.integer d).read s p → v.numeric (symbol p) = true
  | .boolean d => ∀ p, (lower v.integer d).read s p → v.boolean (symbol p) = true

theorem observes (s : Env A) (t) : (v.observe t).Holds s ↔ v.Meets s t := by
  cases t <;> simp [Query.Holds,observe,flat_exact,Meets,Form.read]

def Fits (p : Open.Plan n) (s : Env A) := ∀ t ∈ p.tests, v.Meets s t
def out (p : Open.Plan n) := lower v.integer p.out.vals
def queries (p : Open.Plan n) (extra : List (Query A)) := p.tests.map v.observe ++ extra
def Typing (cs : Bounds A) (p : Open.Plan n) (extra : List (Query A)) (s : Env A) :=
  Satisfies cs s ∧ v.Fits p s ∧ ∀ q ∈ extra, q.Holds s

theorem valid (cs : Bounds A) (p : Open.Plan n) (extra s) :
    Valid cs (v.queries p extra) s ↔ v.Typing cs p extra s := by
  simp only [Valid,Typing,queries,Fits,List.forall_mem_append,List.forall_mem_map,observes]

variable [DecidableEq A]

def analyze (cs : Bounds A) (p : Open.Plan n) (extra : List (Query A) := []) :=
  infer cs (v.queries p extra) (v.out p)

theorem analyze_exact (cs : Bounds A) (p : Open.Plan n) (extra) :
    (∃ g, v.analyze cs p extra = some g) ↔ ∃ s, v.Typing cs p extra s := by
  simp only [analyze,infer_exact,valid]

theorem rejects (cs : Bounds A) (p : Open.Plan n) (extra) :
    v.analyze cs p extra = none ↔ ¬ ∃ s, v.Typing cs p extra s := by
  simp only [analyze,rejection,valid]

theorem result {cs} {p : Open.Plan n} {extra g} (ok : v.analyze cs p extra = some g) (x) :
    accepts g (v.out p) x = true ↔ ∀ s, v.Typing cs p extra s → (v.out p).read s x := by
  simp only [principal ok,valid]

theorem requires {cs} {p : Open.Plan n} {extra g} (ok : v.analyze cs p extra = some g)
    (m : Demand A Nat) (q) :
    m.check g (v.out p) q = true ↔ ∃ s, v.Typing cs p extra s ∧
      ∀ x, (v.out p).read s x → m.Allows q x := by
  simp only [later ok,valid,Query.Holds]

end Profile
end Fresh.Effect.Branch.Regular
