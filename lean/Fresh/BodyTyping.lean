import Fresh.BodySource
import Fresh.RecBlock

/-!
A type judgment on Deferred.Body uses declaration IDs and the selected
owner. No de Bruijn indices, lowered term, or solver occur in this judgment.
-/
namespace Fresh.BodySource
open Deferred Fresh.Union

abbrev Lookup := Nat → Option Ty

def Applies (fn : Option Ty) (arg result : Ty) :=
  ∃ f, fn = some f ∧ ∀ d, accepts result d = true → accepts f (.call arg d) = true

def Yields (d : Registry) (group : Group) (lookup : Lookup) (x : Input) : Body → Ty → Prop
  | .value e, t => (∃ o, Flow.evaluate Fin.elim0 (.leaf x) e = .nominal o (.leaf x)) ∧ Below x.ty t
  | .call i, t => Applies (lookup i) x.ty t
  | .select i k, t => ∃ o m u, Pick d group i k o m ∧
      Applies (lookup i) x.ty u ∧ Applies (lookup m) u t
  | .branch a b, t => Yields d group lookup x a t ∧ Yields d group lookup x b t

/-- Position 0 is the parameter. A missing declaration is just past
    the end of the environment and cannot acquire a type. -/
def index (ids : List Nat) (j : Nat) := ids.idxOf j + 1

def call (ids : List Nat) (j : Nat) := Raw.app (.var (index ids j)) (.var 0)

/-- The branch test was already checked in Deferred.Body. Its bool
    marker here carries no additional constraints. -/
def lower (d : Registry) (facts : List Fact) (ids : List Nat) : Body → Option Raw
  | .value e => (constructor e).map fun _ => .var 0
  | .call i => some (call ids i)
  | .select i k => do
    let (_,m) ← (choose d (headsAt facts i) k).toOption
    return .app (.var (index ids m)) (call ids i)
  | .branch a b => do return .branch (.lit .bool) (← lower d facts ids a) (← lower d facts ids b)

private abbrev Derive := Derives (fun _ => True)

private theorem var_iff (Γ : Env) (i t) :
    Derive Γ (.var i) t ↔ ∃ v, Γ[i]? = some v ∧ Below v t := by
  constructor
  · intro h
    generalize hEq : Raw.var i = e at h
    induction h <;> try contradiction
    case var mem => cases hEq; exact ⟨_,mem,.refl _⟩
    case widen le ih =>
      obtain ⟨v,mem,sub⟩ := ih hEq
      exact ⟨v,mem,fun d hd => sub d (le d hd)⟩
  · rintro ⟨v,h,le⟩
    exact .widen (.var h) le

private theorem invoke_iff (Γ : Env) (i a t) :
    Derive Γ (.app (.var i) a) t ↔ ∃ u, Derive Γ a u ∧ Applies Γ[i]? u t := by
  constructor
  · intro h
    generalize eq : Raw.app (.var i) a = e at h
    induction h <;> try contradiction
    case app hf ha sub _ _ =>
      cases eq
      obtain ⟨f,hf,le⟩ := (var_iff _ _ _).mp hf
      exact ⟨_,ha,f,hf,fun d hd => le _ (sub d hd)⟩
    case widen le ih =>
      obtain ⟨u,ha,f,hf,sub⟩ := ih eq
      exact ⟨u,ha,f,hf,fun d hd => sub d (le d hd)⟩
  · rintro ⟨u,ha,f,hf,sub⟩
    exact .app (.var hf) ha sub

private theorem call_iff (Γ : Env) (x : Input) (ids i t) :
    Derive (x.ty :: Γ) (call ids i) t ↔ Applies (x.ty :: Γ)[index ids i]? x.ty t := by
  rw [call,invoke_iff]
  constructor
  · rintro ⟨u,h,f,hf,sub⟩
    have le : Below x.ty u := by simpa using (var_iff _ _ _).mp h
    exact ⟨f,hf,fun d hd => call_mono le f d (sub d hd)⟩
  · intro h
    exact ⟨_,.var rfl,h⟩

private theorem branch_iff (Γ : Env) (a b t) :
    Derive Γ (.branch (.lit .bool) a b) t ↔ Derive Γ a t ∧ Derive Γ b t := by
  constructor
  · intro h
    generalize eq : Raw.branch (.lit .bool) a b = e at h
    induction h <;> try contradiction
    case branch ha hb _ _ _ =>
      cases eq
      exact ⟨.widen ha (fun _ h => (Bool.and_eq_true_iff.mp (by simpa only [accepts] using h)).1),
        .widen hb (fun _ h => (Bool.and_eq_true_iff.mp (by simpa only [accepts] using h)).2)⟩
    case widen le ih =>
      obtain ⟨ha,hb⟩ := ih eq
      exact ⟨.widen ha le,.widen hb le⟩
  · rintro ⟨ha,hb⟩
    exact .widen (.branch .lit (by simp [accepts]) ha hb) (fun d h => by simp [accepts,h])

private theorem unique {d rs i k o j x m}
    (a : Chosen d rs i k o j) (b : Chosen d rs i k x m) : m = j := by
  have eq := a.2.2.1 x b.1 m b.2.1.1
  subst x
  exact a.2.1.2 m b.2.1.1

/-- One translation works for every later substitution. Only the names
    actually referenced by this body have to be represented in Γ. -/
theorem lower_exact {d group facts b} (ok : Settled d (constraints group) facts b) (ids) :
    ∃ raw, lower d facts ids b = some raw ∧
      ∀ (Γ : Env) (lookup : Lookup) (x : Input) (t : Ty),
        (∀ j, Ref d group b j → (x.ty :: Γ)[index ids j]? = lookup j) →
        (Derive (x.ty :: Γ) raw t ↔ Yields d group lookup x b t) := by
  induction b with
  | value e =>
    obtain ⟨o,h⟩ := ok
    refine ⟨.var 0, by simp [lower,(constructor_exact e o).mpr h],?_⟩
    intro Γ lookup x t _
    have eval := h x
    simp [var_iff,Yields,eval]
  | call i =>
    refine ⟨call ids i,rfl,?_⟩
    intro Γ lookup x t slots
    rw [call_iff,slots i rfl]
    rfl
  | select i k =>
    obtain ⟨o,m,selected,chosen⟩ := ok
    have pick := (pick_exact _ _ _ _ _ _).mp chosen
    refine ⟨.app (.var (index ids m)) (call ids i),by simp [lower,selected,Except.toOption],?_⟩
    intro Γ lookup x t slots
    simp only [invoke_iff,call_iff,slots m (.inr ⟨o,pick⟩),slots i (.inl rfl),Yields]
    constructor
    · rintro ⟨u,h,f⟩
      exact ⟨o,m,u,pick,h,f⟩
    · rintro ⟨y,j,u,c,h,f⟩
      have eq := unique chosen ((pick_exact _ _ _ _ _ _).mpr c)
      subst j
      exact ⟨u,h,f⟩
  | branch a b ia ib =>
    obtain ⟨ra,ea,ha⟩ := ia ok.1
    obtain ⟨rb,eb,hb⟩ := ib ok.2
    refine ⟨.branch (.lit .bool) ra rb,by simp [lower,ea,eb],?_⟩
    intro Γ lookup x t slots
    rw [branch_iff,ha Γ lookup x t (fun j h => slots j (.inl h)),
      hb Γ lookup x t (fun j h => slots j (.inr h))]
    rfl

theorem lower_fixed {d rs f g b} (left : Settled d rs f b) (right : Settled d rs g b) (ids) :
    lower d f ids b = lower d g ids b := by
  induction b with
  | value | call => rfl
  | select i k =>
    obtain ⟨o,m,a,ha⟩ := left
    obtain ⟨x,j,b,hb⟩ := right
    simp [lower,a,b,Except.toOption,unique ha hb]
  | branch _ _ ia ib =>
    rw [lower,lower,ia left.1 right.1,ib left.2 right.2]

end Fresh.BodySource
