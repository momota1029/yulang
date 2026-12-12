import Fresh.EffectPayload

/-! Relate open type transformers to their set-theoretic interpretation.
    The relation on functions quantifies over all related inputs. -/
namespace Fresh.Effect.Payload
open Interval
open Named (Term Value eval)
variable (v : Center.Declarations) (ρ : Substitution)

def Holds (cs : Option Center.System) := ∃ xs, cs = some xs ∧ Center.Satisfies v xs ρ

def possibilities (ts : List Term) (x : Value) :=
  ∃ t ∈ ts, Center.Le v x (eval ρ t)

def Same : (a : Shape) → Types symbolic a → Types (ground v ρ) a → Prop
  | .atom, ts, p => ∀ x, possibilities v ρ ts x ↔ p x
  | .pair a b, x, y => Same a x.1 y.1 ∧ Same b x.2 y.2
  | .plain a b, f, g => ∀ x y, Same a x y →
      (Holds v ρ (f x).1 ↔ (g y).1) ∧ Same b (f x).2 (g y).2
  | .handler a b, f, g => ∀ x y, ((Holds v ρ x.1 ↔ y.1) ∧ Same a x.2 y.2) →
      (Holds v ρ (f x).1 ↔ (g y).1) ∧ Same b (f x).2 (g y).2

variable {v ρ} {a b : Shape} {Γ : List Shape} {n : Nat}

def Agrees (x : Result symbolic a) (y : Result (ground v ρ) a) :=
  (Holds v ρ x.1 ↔ y.1) ∧ Same v ρ a x.2 y.2

def Match (δ : Context symbolic Γ) (η : Context (ground v ρ) Γ) :=
  ∀ a i, Agrees (δ a i) (η a i)

theorem Match.put {δ : Context symbolic Γ} {η : Context (ground v ρ) Γ} (env : Match δ η)
    {x : Result symbolic a} {y : Result (ground v ρ) a} (eq : Agrees x y) :
    Match (δ.put x) (η.put y) := by
  intro _ i
  cases i with
  | here => exact eq
  | next j => exact env _ j

theorem both_exact (v ρ) (l r : Option Center.System) :
    Holds v ρ (symbolic.both l r) ↔ Holds v ρ l ∧ Holds v ρ r := by
  cases l <;> cases r <;> simp [Holds,symbolic,Center.Satisfies,or_imp,forall_and]

theorem same_one (v ρ t) :
    Same v ρ .atom (symbolic.one t) ((ground v ρ).one t) := by
  simp [Same,ground,symbolic,possibilities]

theorem Agrees.pure {x : Types symbolic a} {y : Types (ground v ρ) a}
    (eq : Same v ρ a x y) : Agrees (pureT x) (pureT y) :=
  ⟨iff_true_intro ⟨[],rfl,by simp [Center.Satisfies]⟩,eq⟩

theorem Agrees.seq {x : Result symbolic a} {y : Result (ground v ρ) a}
    {f : Types symbolic a → Result symbolic b}
    {g : Types (ground v ρ) a → Result (ground v ρ) b}
    (eq : Agrees x y) (step : Agrees (f x.2) (g y.2)) :
    Agrees (seqT x f) (seqT y g) :=
  ⟨(both_exact ..).trans (and_congr eq.1 step.1),step.2⟩

private theorem possible_append (x y : List Term) (t) :
    possibilities v ρ (x ++ y) t ↔ possibilities v ρ x t ∨ possibilities v ρ y t := by
  simp only [possibilities,List.mem_append,or_and_right,exists_or]

theorem same_union (a : Shape) {x y : Types symbolic a} {l r : Types (ground v ρ) a}
    (hx : Same v ρ a x l) (hy : Same v ρ a y r) :
    Same v ρ a (unionT symbolic a x y) (unionT (ground v ρ) a l r) := by
  induction a with
  | atom =>
    intro t
    exact (possible_append x y t).trans (or_congr (hx t) (hy t))
  | pair _ _ first second => exact ⟨first hx.1 hy.1,second hx.2 hy.2⟩
  | plain _ _ _ ih | handler _ _ _ ih =>
    intro i j h
    have f := hx i j h
    have g := hy i j h
    exact ⟨(both_exact ..).trans (and_congr f.1 g.1),ih f.2 g.2⟩

theorem Agrees.both {x y : Result symbolic a} {l r : Result (ground v ρ) a}
    (hx : Agrees x l) (hy : Agrees y r) : Agrees (bothT x y) (bothT l r) :=
  ⟨(both_exact ..).trans (and_congr hx.1 hy.1),same_union a hx.2 hy.2⟩

theorem require_exact {xs : Types symbolic .atom} {p : Types (ground v ρ) .atom}
    (same : Same v ρ .atom xs p) (t) :
    Holds v ρ (symbolic.require xs t) ↔ (ground v ρ).require p t := by
  change List Term at xs
  simp only [Holds,symbolic,ground,Option.some.injEq,exists_eq_left',Center.Satisfies,
    List.forall_mem_map,Center.Meaning]
  constructor
  · intro all x m
    obtain ⟨y,mem,le⟩ := (same x).mpr m
    exact Center.trans le (all _ mem)
  · intro h x m
    exact h _ ((same _).mp ⟨x,m,Center.refl _ _⟩)

theorem request_exact (w : World n) (p : Place n) (k : Request)
    {x : Types symbolic .atom} {y : Types (ground v ρ) .atom} (eq : Same v ρ .atom x y) :
    Agrees (request symbolic w p k x) (request (ground v ρ) w p k y) := by
  unfold request
  split
  · split
    · exact ⟨require_exact eq _,same_one _ _ _⟩
    · exact ⟨iff_of_false (by simp [Holds,symbolic]) id,same_one _ _ _⟩
  · split
    · split
      · exact ⟨require_exact eq _,same_one _ _ _⟩
      · exact ⟨iff_of_false (by simp [Holds,symbolic]) id,same_one _ _ _⟩
    · split
      · exact .pure eq
      · exact .pure (same_one _ _ _)

theorem caught_exact (w : World n) (p : Place n) (k : Key)
    {x y : Result symbolic a} {l r : Result (ground v ρ) a} (hx : Agrees x l) (hy : Agrees y r) :
    Agrees (caught w p k x y) (caught w p k l r) := by
  unfold caught
  split
  · exact hx.both hy
  · exact ⟨iff_of_false (by simp [Holds,symbolic]) id,hx.2⟩

theorem Match.arm {δ : Context symbolic Γ} {η : Context (ground v ρ) Γ} (env : Match δ η)
    {x : Result symbolic a} {y : Result (ground v ρ) a} (eq : Agrees x y) :
    Match (armCtx δ x) (armCtx η y) :=
  (env.put (.pure (a := .plain .atom a) (fun _ _ _ => eq))).put (.pure (same_one _ _ _))

end Fresh.Effect.Payload
