import Yulang.QualifiedExecution

/-! §4.6. Open the private run field at the row of a fresh escape.
The first callback invocation supplies the read result. A normal
fallthrough aborts, whereas an exhausted recursive unfolding is a cut. -/
namespace Yulang.UnifiedInference.QualifiedExecution.ReferenceRead

open DictionaryParameters Directed OperationalTyping
open FieldInference (Layout shapes)
open InfiniteOperationalCorrespondence (CoreComp CoreType)
open InfiniteRowHygiene (emptyRow joinRow)
open PartialEvaluation (Meets Member Result Trace done thenDo)
open OperationPackets (Fits Interface Protocol)
open RecursiveRows (SetRow)

variable {n : Nat} {Key Atom α : Type}

def escape (k : Key) : SetRow n Key := fun m => m = raw k

def field (t : CoreType n Key) (row callback : SetRow n Key) : CoreType n Key :=
  .arrow (.arrow t emptyRow t callback) emptyRow (.base .unit) (joinRow row callback)

def probe (k : Key) (arg : Trace n Key Atom Atom) : Trace n Key Atom Atom :=
  thenDo arg fun x => .request (raw k) x (fun _ => done x)

theorem probe_valid (σ : Interface n Key Atom) (k : Key) :
    Member σ (.arrow (σ.input k) emptyRow (σ.input k) (escape k))
      (.arrow .atom .atom) (probe k) := by
  intro arg ok
  obtain ⟨_ | x, rfl⟩ := Meets.pure ok
  · trivial
  · exact ⟨rfl, PartialEvaluation.atom_iff.mp ok, fun _ _ => ok⟩

variable [DecidableEq Key]

/-- Outer none is the existing cut. Some none is a fatal read.
No resume is called after the private return. -/
def first (k : Key) : Trace n Key Atom Atom → Trace n Key Atom (Option Atom)
  | .pure v => .pure (v.map fun _ => none)
  | .request mark v resume =>
    if mark = raw k then done (some v)
    else .request mark v (fun x => first k (resume x))

def Read (σ : Interface n Key Atom) (t : CoreType n Key)
    (row : SetRow n Key) (r : Trace n Key Atom (Option Atom)) :=
  Meets σ row (fun value => ∀ x, value = some x → Fits t (σ.describe x)) r

theorem first_valid (σ : Interface n Key Atom) (row : SetRow n Key) (k : Key)
    (x : Trace n Key Atom Atom)
    (ok : Meets σ (joinRow row (escape k)) (Member σ (.base .unit) .atom) x) :
    Read σ (σ.input k) row (first k x) := by
  induction x with
  | pure v =>
    cases v with
    | none => trivial
    | some v => exact fun _ h => by cases h
  | request mark v resume ih =>
    rw [first]
    split
    · rename_i eq
      subst mark
      exact fun _ h => by cases h; exact ok.2.1
    · rename_i ne
      exact ⟨ok.1.resolve_right ne, ok.2.1, fun x hx => ih x (ok.2.2 x hx)⟩

abbrev shape := Shape.arrow (.arrow .atom .atom) .atom

/-- Check every possible return of the expression that constructs run,
including returns reached after resuming ambient operations. -/
def Checked (σ : Interface n Key Atom) (k : Key) (row : SetRow n Key)
    (outer : SetRow n Key) : Nat → Result n Key Atom shape → Prop
  | 0, _ => True
  | _+1, .pure none => True
  | _+1, .pure (some f) => Read σ (σ.input k) row (first k (f (done (probe k))))
  | d+1, .request mark payload resume =>
    outer mark ∧ Fits (σ.input mark.key) (σ.describe payload) ∧
      ∀ answer, Fits (σ.output mark.key) (σ.describe answer) →
        Checked σ k row outer d (resume answer)

theorem check (σ : Interface n Key Atom) (k : Key) (row outer : SetRow n Key)
    (depth : Nat) (r : Result n Key Atom shape)
    (ok : RecursiveExecution.Prefix σ (field (σ.input k) row (escape k), outer) depth r) :
    Checked σ k row outer depth r := by
  induction depth generalizing r with
  | zero => trivial
  | succ d ih =>
    cases r with
    | pure f =>
      cases f with
      | none => trivial
      | some f => exact first_valid σ row k _ (ok (done (probe k)) (probe_valid σ k))
    | request mark payload resume =>
      exact ⟨ok.1, ok.2.1, fun v hv => ih _ (ok.2.2 v hv)⟩

omit [DecidableEq Key] in
private theorem cast_prefix (σ : Interface n Key Atom) (c : CoreComp n Key) (d : Nat)
    {s : Shape} (h : s = shape) (r : Result n Key Atom s)
    (ok : RecursiveExecution.Prefix σ c d r) :
    RecursiveExecution.Prefix σ c d (h ▸ r : Result n Key Atom shape) := by
  cases h
  exact ok

variable (δ : Decls n Key Atom) (p : Protocol Key Atom α) (Γ : List Layout)
  (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α)) (src : Source n Key Atom)

theorem sound (out : Artifact δ Γ α) (σ : Assignment n Key α) (k : Key)
    (row outer : SetRow n Key) (env : Env (Result n Key Atom) (shapes Γ)) (depth : Nat)
    (valid : ValidDecls δ) (ok : infer δ p Γ ctx src = some out)
    (layout : out.client.layout.shape = shape)
    (typed : Instance δ (scheme δ Γ out) σ
      (field ((p.eval σ.outer).input k) row (escape k), outer))
    (inputs : EnvRel δ p Γ ctx σ env) :
    SafePrefix δ p Γ out σ (field ((p.eval σ.outer).input k) row (escape k), outer) env depth ∧
    ∀ fuel, ∃ r, run δ Γ out σ env fuel = some r ∧
      Checked (p.eval σ.outer) k row outer depth (layout ▸ r) := by
  have safe := (QualifiedExecution.sound δ p Γ ctx src out σ _ env depth valid ok typed inputs).1
  refine ⟨safe, fun fuel => ?_⟩
  obtain ⟨r, eq, bound⟩ := safe fuel
  refine ⟨r, eq, check _ _ _ _ _ _ ?_⟩
  exact cast_prefix _ _ depth layout r bound

end Yulang.UnifiedInference.QualifiedExecution.ReferenceRead
