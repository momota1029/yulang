import Yulang.MemberAssembly
import Yulang.MethodArguments

/-! §6. The same value produced by the linker supports every projection
of a multi-method dictionary. Use the actual field instruction sequence
and the partial evaluator at the client's unfolding depth. -/
namespace Yulang.UnifiedInference.QualifiedExecution.Members

open DictionaryParameters
open FieldInference (Layout Slot slot)
open OperationalTyping (Expr Env Shape)
open InfiniteOperationalCorrespondence (CoreType CoreComp)
open OperationPackets (Interface Protocol)
open RecursiveExecution (pureType)
open PartialEvaluation (Result Good Meets thenDo)

variable {n : Nat} {Key Atom α : Type}

private theorem projection [DecidableEq Key] {names : List Nat} {l out : Layout}
    {name : Nat} (path : Slot names l name out) (api : Interface n Key Atom)
    {Γ : List Shape} (env : Env (Result n Key Atom) Γ)
    (term : Expr n Key Atom Γ l.shape)
    {t u : CoreType n Key} (comp : path.component t = some u)
    (valid : Good api (pureType t) (PartialEvaluation.run env term)) :
    Good api (pureType u) (PartialEvaluation.run env (path.emit term)) := by
  induction path generalizing t with
  | last =>
    cases Option.some.inj comp
    exact valid
  | first =>
    cases t with
    | pair a b =>
      cases Option.some.inj comp
      change Good api (pureType u) (s := _) (thenDo (PartialEvaluation.run env term)
        (fun v => PartialEvaluation.done v.1))
      obtain ⟨opt, eq⟩ := Meets.pure valid
      rw [eq] at valid ⊢
      cases opt with
      | none => trivial
      | some v => exact valid.1
    | _ => contradiction
  | next _ path ih =>
    cases t with
    | pair a b =>
      apply ih (.snd term) (t := b) comp
      change Good api (pureType b) (s := _) (thenDo (PartialEvaluation.run env term)
        (fun v => PartialEvaluation.done v.2))
      obtain ⟨opt, eq⟩ := Meets.pure valid
      rw [eq] at valid ⊢
      cases opt with
      | none => trivial
      | some v => exact valid.2
    | _ => contradiction

variable (δ : Decls n Key Atom) (p : Protocol Key Atom α) (Γ : List Layout)
  (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α)) (src : Source n Key Atom)
  (out : Artifact δ Γ α) (σ : Assignment n Key α) (c : CoreComp n Key)

def fields (b : Bundle n Key) : Layout :=
  Bundle.pack Signature.layout .pair b.first (b.second :: b.rest)

def read [DecidableEq Key] (b : Bundle n Key)
    (v : Result n Key Atom (fields b).shape) {s : Signature n Key}
    (path : Slot b.labels (fields b) s.label s.layout) : Result n Key Atom s.layout.shape :=
  let args : Env (Result n Key Atom) [(fields b).shape] := Env.cons v Env.nil
  PartialEvaluation.run args (path.emit (.var .here))

def castLayout {a b : Shape} (eq : a = b) (v : Result n Key Atom a) :
    Result n Key Atom b := eq ▸ v

private theorem cast_valid {a b : Shape} {v : Result n Key Atom a}
    (api : Interface n Key Atom) (eq : a = b) (h : Good api c v) :
    Good api c (castLayout eq v) := by
  cases eq
  exact h

variable [DecidableEq Key]

/-- Includes impls not used by the client. Every declared name has one
body, no other names are admitted, and reordering the source leaves the
program fed into recursive inference unchanged. -/
theorem declarations (ok : infer δ p Γ ctx src = some out)
    (i : Roles.Impl) (member : i ∈ δ.library.cores)
    (b : Bundle n Key) (multi : δ.bundle i.role = some b) :
    b.labels.Nodup ∧ ((δ.members i).map Prod.fst).Nodup ∧
    (∀ name, name ∈ b.labels ↔ name ∈ (δ.members i).map Prod.fst) ∧
    ∃ program code, out.methods i = some ⟨[], Env.nil, code⟩ ∧
      (∃ term, program = .finish (.last (.record b.owner term)) ∧
        ∀ s ∈ b.methods, ∃ path : Slot b.labels (fields b) s.label s.layout,
          slot s.label b.labels (fields b) = some ⟨s.layout,path⟩ ∧
          ∀ t, Bundle.original path term = some t ↔ (s.label,t) ∈ δ.members i) ∧
      (∀ entries, (δ.members i).Perm entries → b.assemble δ.core entries = some program) ∧
      RecursiveExecution.infer δ.core (liftProtocol p) (extend δ i.constraints [])
        (context i.constraints []) program = some code := by
  unfold infer at ok
  obtain ⟨cat, prep, next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨client, _, eq⟩ := Option.bind_eq_some_iff.mp next
  cases Option.some.inj eq
  obtain ⟨program, code, lookup, decl, checked, _⟩ := prepared δ p prep i member
  simp only [bodyOf, multi] at decl
  obtain ⟨_, names, unique, exactNames⟩ := Bundle.exact_names decl
  exact ⟨names, unique, exactNames, program, code, lookup, Bundle.source_at decl,
    fun _ perm => Bundle.reorder decl perm, checked⟩

/-- A single linked dictionary supports all its members, including
methods not projected in the client. Their argument types and fixed
rows can differ. The selected associated output and projected row are
shared. Neither the dictionary value nor its safety is an input. -/
theorem linked_members (valid : ValidDecls δ) (ok : infer δ p Γ ctx src = some out)
    (typed : Instance δ (scheme δ Γ out) σ c)
    (g : Roles.Goal) (reach : Reachable δ σ src.requires g)
    (b : Bundle n Key) (multi : δ.bundle g.role = some b) (k : Nat) :
    ∃ (v : Result n Key Atom (layoutOf δ g.role).shape)
        (eq : (layoutOf δ g.role).shape = (fields b).shape),
      instantiate δ σ out.requires out.methods k g = some v ∧
      ∀ s ∈ b.methods, ∃ path : Slot b.labels (fields b) s.label s.layout,
        slot s.label b.labels (fields b) = some ⟨s.layout,path⟩ ∧
        Good (p.eval σ.outer)
          (pureType (s.typeOf δ.meaning g (σ.output g) (σ.row g)))
          (read b (castLayout eq v) (s := s) path) := by
  have declaration := declarations δ p Γ ctx src out ok
  unfold infer at ok
  obtain ⟨cat, prep, next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨client, _, eq⟩ := Option.bind_eq_some_iff.mp next
  cases Option.some.inj eq
  have unique : b.labels.Nodup := by
    obtain ⟨i, mem, hit, _⟩ := typed.1 g reach
    have present : i.impl ∈ (scope δ σ).cores := List.mem_map.mpr ⟨i,mem,rfl⟩
    exact (declaration _ (available δ σ present) b
      (by rw [hit.1, multi])).1
  obtain ⟨v, found, good⟩ := (linked δ σ p prep valid typed.1 k g reach).1
  have shape : (layoutOf δ g.role).shape = (fields b).shape := by
    rw [layoutOf, multi]
    rfl
  refine ⟨v, shape, found, ?_⟩
  intro s inside
  let ty := Signature.typeOf δ.meaning g (σ.output g) (σ.row g)
  obtain ⟨path, chosen, project, _⟩ := Bundle.locate ty b.first (b.second :: b.rest) s unique inside
  refine ⟨path, chosen, ?_⟩
  have pair := cast_valid (pureType (methodType δ σ g)) (p.eval σ.outer) shape good
  simp only [methodType, multi] at pair
  let args : Env (Result n Key Atom) [(fields b).shape] :=
    Env.cons (castLayout shape v) Env.nil
  exact projection path _ args (.var .here) project pair

theorem sound (env : Env (Result n Key Atom) (FieldInference.shapes Γ))
    (depth : Nat) (valid : ValidDecls δ) (ok : infer δ p Γ ctx src = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) :
    SafePrefix δ p Γ out σ c env depth ∧
    ∀ g, Reachable δ σ src.requires g → ∀ b, δ.bundle g.role = some b → ∀ k,
      ∃ (v : Result n Key Atom (layoutOf δ g.role).shape)
        (eq : (layoutOf δ g.role).shape = (fields b).shape),
        instantiate δ σ out.requires out.methods k g = some v ∧
        ∀ s ∈ b.methods, ∃ path : Slot b.labels (fields b) s.label s.layout,
          slot s.label b.labels (fields b) = some ⟨s.layout,path⟩ ∧
          Good (p.eval σ.outer)
            (pureType (s.typeOf δ.meaning g (σ.output g) (σ.row g)))
            (read b (castLayout eq v) (s := s) path) :=
  ⟨(QualifiedExecution.sound δ p Γ ctx src out σ c env depth valid ok typed inputs).1,
   linked_members δ p Γ ctx src out σ c valid ok typed⟩

end Yulang.UnifiedInference.QualifiedExecution.Members
