import Yulang.QualifiedExecution

/-! §4.6, unified inference §7. The field declaration binds a finite
telescope of fresh computation slots. The value and signed-row components
of a slot vary independently. Unused components are immaterial. All
owner parameters and captures stay in the outer environment. -/
namespace Yulang.UnifiedInference.QualifiedExecution.RankedFields

open DictionaryParameters
open FieldInference (Layout shapes)
open OperationalTyping (Shape Env)
open RecursiveExecution (Ctx pureType expose)
open PartialEvaluation (Val Result Good Member Meets done thenDo)
open InfiniteOperationalCorrespondence (CoreType CoreComp Model rowView)
open Inference (Comp CompTerm RowTerm)
open RecursiveEffects (Formula)
open RecursiveRows (SetRow)
open InfiniteRowHygiene (joinRow Included)

variable {n : Nat} {Key Atom α β : Type}

inductive Field : Type → Type 1 where
  | arrow {α : Type} : CompTerm α → CompTerm α → Field α
  | bind {α : Type} : Field (Option α) → Field α

abbrev valuation (ρ : α → Comp (Model n Key)) (x : Comp (Model n Key)) :=
  Inference.extend (m := Model n Key) ρ x

/-- Exactly the value types named by the declaration, without weakening. -/
def Declared : {α : Type} → Field α → (α → Comp (Model n Key)) → (Model n Key).Ty → Prop
  | _, .arrow a b, ρ, t => t = (CompTerm.arrow a b).eval (Model n Key) ρ
  | _, .bind body, ρ, t => ∃ x, Declared body (valuation ρ x) t

theorem inhabited (field : Field α) (ρ : α → Comp (Model n Key)) :
    ∃ t, Declared field ρ t := by
  induction field with
  | arrow => exact ⟨_, rfl⟩
  | bind _ ih =>
    obtain ⟨t,h⟩ := ih (valuation ρ (pureType .bottom))
    exact ⟨t, _, h⟩

/-- Existential opening on each occurrence, including through an alias. -/
def useAt : {α β : Type} → Field α → (α → β) → CompTerm β → Formula Key (Fin n) β
  | _, _, .arrow a b, f, target =>
    .compLe (.pure ((CompTerm.arrow a b).rename f)) target
  | _, _, .bind body, f, target =>
    .existsSlot (useAt body (Option.map f) (target.rename some))

theorem use_exact (field : Field α) (f : α → β) (target : CompTerm β)
    (ρ : β → Comp (Model n Key)) :
    (useAt field f target).Holds (Model n Key) (rowView n Key) ρ ↔
      ∃ t, Declared field (ρ ∘ f) t ∧
        Comp.le (Model n Key) (pureType t) (target.eval (Model n Key) ρ) := by
  induction field generalizing β with
  | arrow =>
    rw [useAt]
    erw [Formula.holds_compLe,CompTerm.eval_pure,Inference.TyTerm.eval_rename]
    simp only [Declared, exists_eq_left]; rfl
  | bind _ ih =>
    rw [useAt]
    erw [Formula.Holds]
    simp only [ih,Declared,CompTerm.eval_rename,Inference.extend_comp_some]
    have swap (x : Comp (Model n Key)) : valuation ρ x ∘ Option.map f = valuation (ρ ∘ f) x := by
      funext k
      cases k <;> rfl
    simp only [valuation] at swap
    simp only [swap]
    grind

def fixed (field : Field α) : RecursiveEffects.Scheme Key (Fin n) α :=
  useAt field some (.var none)

theorem fixed_exact (field : Field α) (ρ : α → Comp (Model n Key)) (c : Comp (Model n Key)) :
    UnifiedInference.Instance (fixed field) ρ c ↔
      ∃ t, Declared field ρ t ∧ Comp.le (Model n Key) (pureType t) c := by
  unfold UnifiedInference.Instance
  exact use_exact field some (.var none) (valuation ρ c)

/-- Construction generates universal constraints independently of the
number of actual projections, even if the client never uses the field. -/
inductive Check (n : Nat) (Key : Type) : Type → Type 1 where
  | body {α : Type} : Formula Key (Fin n) α → Check n Key α
  | all {α : Type} : Check n Key (Option α) → Check n Key α

def Check.Holds : {α : Type} → Check n Key α → (α → Comp (Model n Key)) → Prop
  | _, .body p, ρ => p.Holds (Model n Key) (rowView n Key) ρ
  | _, .all p, ρ => ∀ x, p.Holds (valuation ρ x)

variable [DecidableEq Key]

def construct : {α β : Type} → Field α → (α → β) → RowTerm β →
    RecursiveEffects.Scheme Key (Fin n) β → Check n Key β
  | _, _, .arrow a b, f, row, s =>
    .body (specialize s ⟨(CompTerm.arrow a b).rename f, row⟩)
  | _, _, .bind body, f, row, s =>
    .all (construct body (Option.map f) (row.rename some) (s.rename (Option.map some)))

theorem construct_exact (field : Field α) (f : α → β) (row : RowTerm β)
    (s : RecursiveEffects.Scheme Key (Fin n) β) (ρ : β → Comp (Model n Key)) :
    (construct field f row s).Holds ρ ↔
      ∀ t, Declared field (ρ ∘ f) t →
        UnifiedInference.Instance s ρ (t,row.eval (Model n Key) ρ) := by
  induction field generalizing β with
  | arrow =>
    erw [construct,Check.Holds,specialize_exact]
    simp only [CompTerm.eval]
    erw [Inference.TyTerm.eval_rename]
    simp only [Declared]
    exact ⟨fun h _ e => e.symm ▸ h, fun h => h _ rfl⟩
  | bind _ ih =>
    rw [construct,Check.Holds]
    have swap {γ τ : Type} (f : γ → τ) (ρ : τ → Comp (Model n Key)) (x : Comp (Model n Key)) :
        valuation ρ x ∘ Option.map f = valuation (ρ ∘ f) x := by
      funext k
      cases k <;> rfl
    simp only [valuation] at swap
    simp only [ih,Declared,RowTerm.eval_rename,valuation,Inference.extend_comp_some,swap,
      UnifiedInference.Instance,Formula.holds_rename]
    grind

theorem project_exact (field : Field α) (ρ : α → Comp (Model n Key)) (c : CoreComp n Key) :
    UnifiedInference.Instance (expose (fixed field)) ρ c ↔
      ∃ t, Declared field ρ t ∧ Comp.le (Model n Key) (pureType t) c := by
  erw [RecursiveExecution.expose_exact]
  constructor
  · rintro ⟨x,h,le⟩
    obtain ⟨t,d,l⟩ := (fixed_exact ..).mp h
    exact ⟨t,d, StructuralBase.Subtype.trans l.1 le.1, le.2⟩
  · rintro ⟨t,d,le⟩
    exact ⟨pureType t,(fixed_exact ..).mpr ⟨t,d,.refl _,fun _ h => h⟩,le⟩

def layouts (l : Layout) (Γ : List Layout) : Nat → List Layout
  | 0 => Γ
  | m+1 => l :: layouts l Γ m

def contextFor (field : Field α) (ctx : Ctx n Key α) : Nat → Ctx n Key α
  | 0 => ctx
  | m+1 => expose (fixed field) :: contextFor field ctx m

def repeatField (l : Layout) (Γ : List Layout) (v : Val n Key Atom l.shape)
    (env : Env (Result n Key Atom) (shapes Γ)) :
    (m : Nat) → Env (Result n Key Atom) (shapes (layouts l Γ m))
  | 0 => env
  | m+1 => Env.cons (s := l.shape) (done v) (repeatField l Γ v env m)

theorem aliases_valid {api : OperationPackets.Interface n Key Atom}
    {ρ : α → Comp (Model n Key)} {ctx : Ctx n Key α}
    (l : Layout) (Γ : List Layout) (field : Field α)
    (v : Val n Key Atom l.shape) {env : Env (Result n Key Atom) (shapes Γ)}
    (inputs : RecursiveExecution.EnvRel api ctx ρ env)
    (all : ∀ t, Declared field ρ t → Member api t l.shape v) (m : Nat) :
    RecursiveExecution.EnvRel api (contextFor field ctx m) ρ (repeatField l Γ v env m) := by
  induction m with
  | zero => exact inputs
  | succ m ih =>
    apply RecursiveExecution.extend_group ih _ v
    · intro x h
      obtain ⟨t,d,le⟩ := (fixed_exact ..).mp h
      exact PartialEvaluation.member_mono le.1 l.shape v (all t d)
    · obtain ⟨t,d⟩ := inhabited field ρ
      exact ⟨pureType t,(fixed_exact ..).mpr ⟨t,d,.refl _,fun _ h => h⟩⟩

structure Plan (δ : Decls n Key Atom) (Γ : List Layout) (α : Type) where
  builder : Artifact δ Γ α
  field : Field (Nat ⊕ α)
  aliases : Nat
  user : Artifact δ (layouts builder.client.layout Γ (aliases+1)) α

structure Requirements (n : Nat) (Key α : Type) where
  construction : Check n Key (Option (Slots α))
  producer : Scheme n Key α
  consumer : Scheme n Key α

variable (δ : Decls n Key Atom) (p : OperationPackets.Protocol Key Atom α) (Γ : List Layout)
  (ctx : Ctx n Key (Nat ⊕ α)) (field : Field (Nat ⊕ α)) (aliases : Nat)
  (rhs client : Source n Key Atom)

def infer : Option (Plan δ Γ α) := do
  let b ← QualifiedExecution.infer δ p Γ ctx rhs
  let u ← QualifiedExecution.infer δ p (layouts b.client.layout Γ (aliases+1))
    (contextFor field ctx (aliases+1)) client
  return ⟨b,field,aliases,u⟩

variable (out : Plan δ Γ α) (σ : Assignment n Key α) (c : CoreComp n Key)
  (env : Env (Result n Key Atom) (shapes Γ))

def scheme : Requirements n Key α :=
  let s := QualifiedExecution.scheme δ Γ out.builder
  ⟨construct out.field (some ∘ Sum.inr) (.var none) (s.result.rename (Option.map some)),
    s, QualifiedExecution.scheme δ _ out.user⟩

def Instance (s : Requirements n Key α) (σ : Assignment n Key α) (c : CoreComp n Key) :=
  ∃ immediate : SetRow n Key, ∃ answer : CoreComp n Key,
    (∀ g, Reachable δ σ s.producer.requires g → Clause δ σ s.producer.methods g) ∧
    s.construction.Holds (valuation (assign δ σ σ.nominal) (.bottom, immediate)) ∧
    QualifiedExecution.Instance δ s.consumer σ answer ∧
    Comp.le (Model n Key) (answer.1,joinRow immediate answer.2) c

theorem construction_exact (immediate : SetRow n Key) :
    (scheme δ Γ out).construction.Holds (valuation (assign δ σ σ.nominal) (.bottom, immediate)) ↔
      ∀ t, Declared out.field (assign δ σ σ.nominal ∘ Sum.inr) t →
        UnifiedInference.Instance out.builder.client.scheme (assign δ σ σ.nominal) (t,immediate) := by
  unfold scheme
  rw [construct_exact]
  change (∀ t, Declared out.field (assign δ σ σ.nominal ∘ Sum.inr) t →
    UnifiedInference.Instance (out.builder.client.scheme.rename (Option.map some))
      (valuation (assign δ σ σ.nominal) (.bottom, immediate)) (t,immediate)) ↔ _
  apply forall_congr'
  intro t
  apply imp_congr_right
  intro _
  unfold UnifiedInference.Instance
  erw [Formula.holds_rename]
  have swap (ρ : Slots α → Comp (Model n Key)) (x y : Comp (Model n Key)) :
      valuation (valuation ρ x) y ∘ Option.map some = valuation ρ y := by
    funext k
    cases k <;> rfl
  exact iff_of_eq (congrArg (fun v => Formula.Holds (Model n Key) (rowView n Key) v
    out.builder.client.scheme) (swap _ _ _))

/-- Link the client before the field value becomes available. A failure
to supply dictionaries remains an outer failure even at fuel zero. -/
def supplyFn (cache : Cache δ) (θ : Roles.Subst) :
    (qs : List Roles.Goal) → Option (Env (Result n Key Atom) (shapes Γ) →
      Env (Result n Key Atom) (shapes (extend δ qs Γ)))
  | [] => some id
  | q :: rest => do
    let head ← cache (q.subst θ)
    let tail ← supplyFn cache θ rest
    return fun xs => Env.cons head (tail xs)

omit [DecidableEq Key] in
private theorem supplied (cache : Cache δ) (θ : Roles.Subst) (qs : List Roles.Goal)
    (ready : ∀ q ∈ qs, Ready δ σ p cache (q.subst θ)) :
    ∃ f, supplyFn δ Γ cache θ qs = some f ∧ ∀ xs, supply δ cache θ xs qs = some (f xs) := by
  induction qs with
  | nil => exact ⟨id,rfl,fun _ => rfl⟩
  | cons q rest ih =>
    obtain ⟨v,head,_⟩ := ready q (by simp)
    obtain ⟨f,hit,h⟩ := ih (fun r hr => ready r (.tail _ hr))
    refine ⟨fun xs => Env.cons v (f xs), ?_, ?_⟩
    · simp [supplyFn,head,hit]
      rfl
    · intro xs
      simp [supply,head,h]
      rfl

def link (a : Artifact δ Γ α) (σ : Assignment n Key α) (k : Nat) :
    Option (Env (Result n Key Atom) (shapes Γ) → Result n Key Atom a.client.layout.shape) :=
  (supplyFn δ Γ (instantiate δ σ a.requires a.methods k) σ.nominal a.requires).map
    fun f xs => RecursiveExecution.run k (f xs) a.client.code

theorem link_valid (a : Artifact δ Γ α) (k : Nat)
    (valid : ValidDecls δ) (ok : QualifiedExecution.infer δ p Γ ctx rhs = some a)
    (typed : QualifiedExecution.Instance δ (QualifiedExecution.scheme δ Γ a) σ c) :
    ∃ f, link δ Γ a σ k = some f ∧
      (∀ xs, QualifiedExecution.run δ Γ a σ xs k = some (f xs)) ∧
      (∀ xs, EnvRel δ p Γ ctx σ xs → Good (p.eval σ.outer) c (f xs)) := by
  unfold QualifiedExecution.infer at ok
  obtain ⟨cat, prepared, next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨code, checked, eq⟩ := Option.bind_eq_some_iff.mp next
  cases Option.some.inj eq
  obtain ⟨clauses, solution⟩ := typed
  have all := linked δ σ p prepared valid clauses
  let cache := instantiate δ σ rhs.requires cat k
  have ready : ∀ q ∈ rhs.requires, Ready δ σ p cache (q.subst σ.nominal) :=
    fun q h => (all k _ (.root q h)).1
  obtain ⟨f, hit, eq⟩ := supplied δ p Γ σ cache σ.nominal rhs.requires ready
  unfold cache at hit eq
  refine ⟨fun xs => RecursiveExecution.run k (f xs) code.code, ?_, ?_, ?_⟩
  · simp only [link,hit]
    rfl
  · intro xs
    simp only [QualifiedExecution.run,eq xs]
    rfl
  · intro xs inputs
    obtain ⟨actual, found, related⟩ := supply_valid (Γ := Γ) (ctx := ctx) (env := xs)
      δ σ p cache σ.nominal inputs rhs.requires ready
    have same := Option.some.inj (found.symm.trans (eq xs))
    subst actual
    have good := RecursiveExecution.valid _ _ _ _ _ _ _ _ _ k checked solution related
    rw [protocol_eq] at good
    exact good

omit [DecidableEq Key] in
/-- At every reachable return, the *same* closure works at all instances,
including after a request has been resumed any number of times. -/
theorem meets_all {api : OperationPackets.Interface n Key Atom} {s : Shape}
    {ρ : α → Comp (Model n Key)} {immediate : SetRow n Key} (decl : Field α)
    {trace : Result n Key Atom s}
    (all : ∀ t, Declared decl ρ t → Good api (t,immediate) trace) :
    Meets api immediate (fun v => ∀ t, Declared decl ρ t → Member api t s v) trace := by
  induction trace with
  | pure o => cases o with
    | none => trivial
    | some v => exact fun t d => all t d
  | request mark payload k ih =>
    obtain ⟨t,d⟩ := inhabited decl ρ
    exact ⟨(all t d).1, (all t d).2.1, fun x h => ih x (fun u hu => (all u hu).2.2 x h)⟩

def run (k : Nat) : Option (Result n Key Atom out.user.client.layout.shape) := do
  let x ← QualifiedExecution.run δ Γ out.builder σ env k
  let f ← link δ _ out.user σ k
  return thenDo x (fun v => f (repeatField out.builder.client.layout Γ v env (out.aliases+1)))

def SafePrefix (depth : Nat) :=
  ∀ k, ∃ x, run δ Γ out σ env k = some x ∧ RecursiveExecution.Prefix (p.eval σ.outer) c depth x

theorem sound (depth : Nat) (valid : ValidDecls δ)
    (ok : infer δ p Γ ctx field aliases rhs client = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) :
    SafePrefix δ p Γ out σ c env depth := by
  obtain ⟨immediate,answer,clauses,check,consumer,le⟩ := typed
  have all := (construction_exact δ Γ out σ immediate).mp check
  unfold infer at ok
  obtain ⟨b,built,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨u,checked,eq⟩ := Option.bind_eq_some_iff.mp next
  cases Option.some.inj eq
  intro k
  have each (t) (d : Declared field (assign δ σ σ.nominal ∘ Sum.inr) t) :=
    link_valid δ p Γ ctx rhs σ (t,immediate) b k valid built ⟨clauses, all t d⟩
  obtain ⟨t,d⟩ := inhabited field (assign δ σ σ.nominal ∘ Sum.inr)
  obtain ⟨builder,_,first,_⟩ := each t d
  have good : ∀ t, Declared field (assign δ σ σ.nominal ∘ Sum.inr) t →
      Good (p.eval σ.outer) (t,immediate) (builder env) := by
    intro a da
    obtain ⟨g,_,second,ok⟩ := each a da
    rw [Option.some.inj ((first env).symm.trans (second env))]
    exact ok env inputs
  obtain ⟨f,linked,_,use⟩ := link_valid δ p _ _ client σ answer u k valid checked consumer
  let body := fun v => f (repeatField b.client.layout Γ v env (aliases+1))
  refine ⟨thenDo (builder env) body, ?_, RecursiveExecution.prefix_of_valid c depth _
    (PartialEvaluation.weaken le ?_)⟩
  · simp only [run,first env,linked]
    rfl
  · apply (meets_all field good).bind
    intro v hv
    exact use _ (aliases_valid b.client.layout Γ field v inputs hv (aliases+1))

end Yulang.UnifiedInference.QualifiedExecution.RankedFields
