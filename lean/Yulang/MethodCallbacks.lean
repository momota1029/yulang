import Yulang.MethodArguments

/-! A linked unary method consumes a closure. The receiver and callback
are both produced by a qualified source program. Only a call inside the
method crosses the boundary of the callback. -/
namespace Yulang.UnifiedInference.QualifiedExecution.MethodCallbacks

open DictionaryParameters
open PartialEvaluation (Result Good Val done thenDo)
open InfiniteOperationalCorrespondence (CoreType CoreComp)
open InfiniteRowHygiene (emptyRow joinRow Included residualRow)
open OperationalTyping (Shape Boundary Env)
open RecursiveRows (SetRow algebra)
open RecursiveExecution (pureType Prefix)

variable {n : Nat} {Key Atom α : Type} {a b z x y : Shape}

theorem cast_good {σ : OperationPackets.Interface n Key Atom} {c : CoreComp n Key}
    {t : Result n Key Atom a} (h : a = b) (ok : Good σ c t) :
    Good σ c (s := b) (h ▸ t) := by
  cases h
  exact ok

private theorem of_prefix {σ : OperationPackets.Interface n Key Atom}
    {c : CoreComp n Key} {t : Result n Key Atom a}
    (safe : ∀ depth, Prefix σ c depth t) : Good σ c t := by
  induction t with
  | pure o => cases o <;> exact safe 1
  | request mark payload k ih =>
    exact ⟨(safe 1).1, (safe 1).2.1, fun v hv =>
      ih v (fun d => (safe (d+1)).2.2 v hv)⟩

variable [DecidableEq Key]

/-- The graph checks that no request remains outside the supported
operations. This is an upper bound even for infinite rows, and a
protected request with a matching key does not count as visible. -/
theorem residual_iff (keys : List Key) (row : SetRow n Key) :
    Included (residualRow keys row) emptyRow ↔ Included row (Directed.Capturable keys) := by
  constructor
  · intro h mark present
    by_cases hit : Directed.Capturable keys mark
    · exact hit
    · exact False.elim (h mark ⟨present, hit⟩)
  · exact fun h mark rest => rest.2 (h mark rest.1)

def admits (keys : List Key) (row : Directed.Row n Key) : Bool :=
  row.all fun m => decide (Directed.Capturable keys m)

theorem admits_iff (keys : List Key) (row : Directed.Row n Key) :
    admits keys row = true ↔ Included (residualRow keys (RecursiveRows.ofList row)) emptyRow := by
  rw [residual_iff]
  change _ ↔ ∀ m ∈ row, Directed.Capturable keys m
  simp [admits, List.all_eq_true]

theorem fits_arrow (keys : List Key) (row : SetRow n Key)
    (u v input output : CoreType n Key)
    (contra : StructuralBase.Subtype Included input u)
    (co : StructuralBase.Subtype Included v output)
    (empty : Included (residualRow keys row) emptyRow) :
    StructuralBase.Subtype Included (.arrow u emptyRow v row)
      (.arrow input emptyRow output (Directed.Capturable keys)) :=
  .arrow contra (fun _ => id) co ((residual_iff keys row).mp empty)

/-- A finite check discharges the subtype premise of sound_subtype.
The actual requests cross the signed boundary before the check. -/
theorem checked_arrow (keys : List Key) (bd : Boundary n Key)
    (row : Directed.Row n Key) (u v input output : CoreType n Key)
    (contra : StructuralBase.Subtype Included input u)
    (co : StructuralBase.Subtype Included v output)
    (ok : admits keys (bd.row row) = true) :
    StructuralBase.Subtype Included
      (.arrow u emptyRow v (RowInference.Boundary.row (algebra n Key) bd (RecursiveRows.ofList row)))
      (.arrow input emptyRow output (Directed.Capturable keys)) := by
  have eq : RowInference.Boundary.row (algebra n Key) bd (RecursiveRows.ofList row) =
      RecursiveRows.ofList (bd.row row) := by
    funext mark
    apply propext
    change _ ↔ mark ∈ row.map bd.transform
    rw [List.mem_map]
    cases bd <;> rfl
  rw [eq]
  exact fits_arrow keys _ _ _ _ _ contra co ((admits_iff _ _).mp ok)

def apply (bd : Boundary n Key)
    (method : Result n Key Atom (.arrow a (.arrow (.arrow x y) z)))
    (args : Result n Key Atom (.pair a (.arrow x y))) : Result n Key Atom z :=
  thenDo args fun v =>
    thenDo (thenDo method fun f => f (done v.1)) fun partialFn =>
      partialFn (done (fun arg => (v.2 arg).mapRequests bd.transform))

theorem run_good (δ : Decls n Key Atom) (p : OperationPackets.Protocol Key Atom α)
    (Γ : List FieldInference.Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
    (src : Source n Key Atom) (out : Artifact δ Γ α) (σ : Assignment n Key α)
    (env : Env (Result n Key Atom) (FieldInference.shapes Γ))
    (c : CoreComp n Key) (valid : ValidDecls δ) (ok : infer δ p Γ ctx src = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) (k : Nat) :
    ∃ t, run δ Γ out σ env k = some t ∧ Good (p.eval σ.outer) c t := by
  have safe := fun d => (QualifiedExecution.sound δ p Γ ctx src out σ c env d valid ok typed inputs).1 k
  obtain ⟨t, found, _⟩ := safe 0
  have h : Good (p.eval σ.outer) c t := by
    apply of_prefix
    intro d
    obtain ⟨t', eq, good⟩ := safe d
    rw [found] at eq
    cases Option.some.inj eq
    exact good
  exact ⟨t, found, h⟩

theorem sound_subtype (δ : Decls n Key Atom) (p : OperationPackets.Protocol Key Atom α)
    (Γ : List FieldInference.Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
    (src : Source n Key Atom) (out : Artifact δ Γ α) (σ : Assignment n Key α)
    (env : Env (Result n Key Atom) (FieldInference.shapes Γ))
    (g : Roles.Goal) (r : Roles.Term) (u v : CoreType n Key)
    (immediate latent : SetRow n Key) (bd : Boundary n Key)
    (valid : ValidDecls δ) (ok : infer δ p Γ ctx src = some out)
    (typed : Instance δ (scheme δ Γ out) σ
      (.pair (δ.meaning r) (.arrow u emptyRow v latent), immediate))
    (inputs : EnvRel δ p Γ ctx σ env)
    (reach : Reachable δ σ src.requires g) (receiver : g.args = [r])
    (t : CoreType n Key) (argument : δ.arguments g.role = [t])
    (sub : StructuralBase.Subtype Included
      (.arrow u emptyRow v (RowInference.Boundary.row (algebra n Key) bd latent)) t)
    (layout : (layoutOf δ g.role).shape = .arrow a (.arrow (.arrow x y) z))
    (pair : out.client.layout.shape = .pair a (.arrow x y)) (depth k : Nat) :
    ∃ f t, instantiate δ σ out.requires out.methods k g = some f ∧
      run δ Γ out σ env k = some t ∧
      Prefix (p.eval σ.outer) (δ.meaning (σ.output g), joinRow immediate (σ.row g)) depth
        (apply bd (layout ▸ f) (pair ▸ t) : Result n Key Atom z) := by
  let c : CoreComp n Key := (.pair (δ.meaning r) (.arrow u emptyRow v latent), immediate)
  obtain ⟨t, found, h⟩ := run_good δ p Γ ctx src out σ env c valid ok typed inputs k
  obtain ⟨f, linked, call⟩ := MethodArguments.linked_application δ p Γ ctx src out σ c valid ok
    typed g reach r _ receiver argument a (.arrow x y) z layout k
  refine ⟨f,t,linked,found,RecursiveExecution.prefix_of_valid _ _ _ ?_⟩
  have casted : Good (p.eval σ.outer) c (s := .pair a (.arrow x y)) (pair ▸ t) :=
    cast_good pair h
  apply PartialEvaluation.Meets.bind casted
  intro args checked
  apply (call (done args.1) checked.1).2
  exact PartialEvaluation.member_mono sub (.arrow x y) _ (fun arg harg =>
    (checked.2 arg harg).shift bd)

theorem sound (δ : Decls n Key Atom) (p : OperationPackets.Protocol Key Atom α)
    (Γ : List FieldInference.Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
    (src : Source n Key Atom) (out : Artifact δ Γ α) (σ : Assignment n Key α)
    (env : Env (Result n Key Atom) (FieldInference.shapes Γ))
    (g : Roles.Goal) (r : Roles.Term) (u v : CoreType n Key)
    (immediate latent : SetRow n Key) (bd : Boundary n Key)
    (valid : ValidDecls δ) (ok : infer δ p Γ ctx src = some out)
    (typed : Instance δ (scheme δ Γ out) σ
      (.pair (δ.meaning r) (.arrow u emptyRow v latent), immediate))
    (inputs : EnvRel δ p Γ ctx σ env)
    (reach : Reachable δ σ src.requires g) (receiver : g.args = [r])
    (argument : δ.arguments g.role =
      [.arrow u emptyRow v (RowInference.Boundary.row (algebra n Key) bd latent)])
    (layout : (layoutOf δ g.role).shape = .arrow a (.arrow (.arrow x y) z))
    (pair : out.client.layout.shape = .pair a (.arrow x y)) (depth k : Nat) :
    ∃ f t, instantiate δ σ out.requires out.methods k g = some f ∧
      run δ Γ out σ env k = some t ∧
      Prefix (p.eval σ.outer) (δ.meaning (σ.output g), joinRow immediate (σ.row g)) depth
        (apply bd (layout ▸ f) (pair ▸ t) : Result n Key Atom z) :=
  sound_subtype δ p Γ ctx src out σ env g r u v immediate latent bd valid ok typed inputs
    reach receiver _ argument (.refl _) layout pair depth k

end Yulang.UnifiedInference.QualifiedExecution.MethodCallbacks
