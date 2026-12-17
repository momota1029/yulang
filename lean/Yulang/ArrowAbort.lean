import Yulang.ArrowAssurance

/-!
§8.1. The diagnostic is a string in the host's leaf representation.
The strict builtin is a value supplied through a regular, capturable
slot. Its signature and its implementation are fixed here. Neither a
proof about a hypothetical external function nor an effect declaration
is required from a caller.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Abort

open OperationPackets (Protocol Interface)
open InfiniteOperationalCorrespondence (CoreType)
open InfiniteRowHygiene (emptyRow)
open RecursiveRows (SetRow)
open Inference (CompTerm)
open DictionaryParameters (Decls Assignment)
open QualifiedJudgment (Bindings Agrees)

variable {n : Nat} {Key Atom α : Type}

def arrow (n : Nat) (Key : Type) : CoreType n Key :=
  .arrow (.base .str) emptyRow .bottom emptyRow

def signature (α : Type) : CompTerm α :=
  .pure (CompTerm.arrow (.pure (.base .str)) (.pure .bottom))

variable [DecidableEq Key] {M : Machine n Key Atom} {api : Interface n Key Atom}
    {k : Nat} {x y : Job n Key Atom} {msg : Atom}

/-- The diagnostic cannot be forged by submitting an unrelated atom,
including in a malformed machine state. -/
theorem string {x : Job n Key Atom} (head : next M x = .abort msg) : M.tag msg = .str := by
  cases x with
  | code p _ => cases p <;> contradiction
  | abort a =>
    rw [next] at head
    split at head
    · cases head; assumption
    · contradiction
  | chain x f =>
    rw [next] at head
    cases e : next M x <;> rw [e,push] at head <;> try contradiction
    cases head
    exact string e
  | _ => contradiction

theorem final (head : next M x = .abort msg) (path : Walk M api x y) : y = x := by
  induction path with
  | refl => rfl
  | step _ h ih => rw [ih,head] at h; contradiction
  | answer _ h _ ih => rw [ih,head] at h; contradiction

/-- The argument's entire row is retained, including its weights.
No occurrence is added by the builtin itself. -/
theorem evaluate {row : SetRow n Key} (arg : Safe M api k (.base .str,row) x) :
    Safe M api k (.bottom,row) (call M .abort x) := by
  rw [call]
  refine arg.bind (fr := .abort) (fun _ _ _ => rfl) (fun _ h => h) ?_
  intro i _ v ok
  rw [Member,valid] at ok
  obtain ⟨a,rfl,str⟩ := ok
  rw [accept]
  cases i with
  | zero => exact zero
  | succ => exact (aborted (msg := a) (by simp [next,str])).mpr str

theorem builtin : Has M api (arrow n Key) .abort := by
  intro k
  rw [Member,arrow,valid]
  exact ⟨trivial,fun _ _ _ safe => evaluate safe⟩

/-- Slot zero of the outer scope denotes the builtin. Body and capture
indices are resolved in that scope. No free indices are rewritten. -/
def provide (src : Assurance.Source n Key Atom α) : Assurance.Source n Key Atom α :=
  { src with outer := .inl (RecursiveEffects.Scheme.mono (signature α)) :: src.outer }

variable {δ : Decls n Key Atom} {τ : Assignment n Key α} {p : Protocol Key Atom α}
    {src : Assurance.Source n Key Atom α} {env : Link.Jobs n Key Atom} {bs : Bindings n Key}

omit [DecidableEq Key] in
theorem extend (agree : Agrees δ τ p τ.nominal (Assurance.query src).ctx bs) :
    Agrees δ τ p τ.nominal (Assurance.query (provide src)).ctx
      (.mono (RecursiveExecution.pureType (arrow n Key)) :: bs) := by
  unfold Agrees at *
  exact agree.mono (signature (Nat ⊕ α))

theorem supplied
    (outer : Link.Outer δ τ M p τ.nominal (Assurance.query src).ctx env) :
    Link.Outer δ τ M p τ.nominal (Assurance.query (provide src)).ctx (.value .abort :: env) := by
  obtain ⟨bs,agree,inputs⟩ := outer
  exact ⟨_,extend agree,fun k => (inputs k).add (builtin k)⟩

/-- Exact static correspondence after installation, at every original
binding interpretation. The extra slot is supplied on both sides. -/
theorem compile_iff (cut : Nat) (before after : List (Session.Client n Key Atom α))
    {c : InfiniteOperationalCorrespondence.CoreComp n Key}
    (valid : DictionaryParameters.ValidDecls δ)
    (agree : Agrees δ τ p τ.nominal (Assurance.query src).ctx bs) :
    Assurance.Admits δ τ (Assurance.compile δ M p (provide src) cut before after) c ↔
      Assurance.Typing δ M (provide src) τ (p.eval τ.outer)
        (.mono (RecursiveExecution.pureType (arrow n Key)) :: bs) c :=
  Assurance.compile_iff cut before after valid (extend agree)

/-- The caller supplies only its own outer scope. Capturing the builtin in
a helper or dictionary does not require a new assumption. -/
theorem sound {cut : Nat} {left right : List (Session.Call n Key Atom α)}
    {published : QualifiedExecution.Scheme n Key α}
    {c : InfiniteOperationalCorrespondence.CoreComp n Key}
    (valid : DictionaryParameters.ValidDecls δ)
    (ok : Assurance.compile δ M p (provide src) cut (left.map Session.Call.query)
      (right.map Session.Call.query) = some published)
    (typed : QualifiedExecution.Instance δ published τ c)
    (outer : Link.Outer δ τ M p τ.nominal (Assurance.query src).ctx env) :
    Assurance.Guarantee δ M p (provide src) left right published τ c (.value .abort :: env) :=
  Assurance.sound valid ok typed (supplied outer)

/-- Strict source application. The function at outer index i is
already a value. Bind the computed argument before using its pure
variable so the row of the argument stays in the caller. -/
def applyAt (i : Nat) (arg : Term n Key Atom) : Term n Key Atom :=
  .letE arg (.app (.var (i+1)) (.var 0))

omit [DecidableEq Key] in
theorem typing {i : Nat} {row : SetRow n Key} {arg : Term n Key Atom}
    (slot : bs[i]? = some (.mono (RecursiveExecution.pureType (arrow n Key))))
    (value : OperationPackets.Typing api bs (arg.erase M.tag) (.base .str,row)) :
    OperationPackets.Typing api bs ((applyAt i arg).erase M.tag) (.bottom,row) := by
  simp only [applyAt, Term.erase]
  refine .letComputed (b := RecursiveExecution.pureType .bottom) value ?_ ?_
  · refine .app (a := RecursiveExecution.pureType (.base .str))
      (b := RecursiveExecution.pureType .bottom) (ef := emptyRow) ?_ ?_ ?_
    · exact .var slot (.mono ⟨.refl _,fun _ h => h⟩)
    · exact .var rfl (.mono ⟨.refl _,fun _ h => h⟩)
    · exact ⟨.refl _,fun _ h => Or.elim h id id⟩
  · exact ⟨.refl _,fun _ h => Or.elim h id False.elim⟩

/-- Every inferred argument instance with a string result supplies
an instance at never with the very same row. No purity requirement
is put on the computation of the message. -/
theorem inferred {ρ : α → InfiniteOperationalCorrespondence.CoreComp n Key}
    {ctx : RecursiveEffects.SchemeEnv Key (Fin n) α}
    {i : Nat} {row : SetRow n Key} {arg : Term n Key Atom}
    (related : OperationPackets.Related (p.eval ρ) ρ ctx bs)
    (slot : bs[i]? = some (.mono (RecursiveExecution.pureType (arrow n Key))))
    (value : Instance (infer M p ctx arg) ρ (.base .str,row)) :
    Instance (infer M p ctx (applyAt i arg)) ρ (.bottom,row) :=
  (infer_iff M p ctx _ ρ related _).mpr
    (typing slot ((infer_iff M p ctx _ ρ related _).mp value))

end Yulang.UnifiedInference.ArrowPackets.Abort
