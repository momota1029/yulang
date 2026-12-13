import Fresh.UnionReturnRun

/-! Structured instructions for strict nominal values. Scalar chunks
    contain the existing stack code, including compiled handler payloads.
    Neither the catalog nor any constraint graph is needed to execute. -/
namespace Fresh.Interval.UnionFlow.Returns

inductive Block where
  | scalar (e : Code)
  | read (x : Place)
  | bind (x : Place) (a b : Block)
  | make (owner tag : Nat) (arg : Code)
  | branch (c : Code) (a b : Block)
  | jump (i : Nat) (arg : Code)
  | cases (owner : Nat) (arms : Array Nat) (arg : Block)
  | abort (msg : Code)
  deriving Repr

def lower : Term → Block
  | .scalar e => .scalar (emit e .ret)
  | .read x => .read x
  | .bind a b => .bind a.place (lower a) (lower b)
  | .make _ o tag none => .make o tag (.push (.bit false) .ret)
  | .make _ o tag (some e) => .make o tag (emit e .ret)
  | .branch _ c a b => .branch (emit c .ret) (lower a) (lower b)
  | .jump _ i a => .jump i (emit a .ret)
  | .cases _ o fs a _ => .cases o fs (lower a)
  | .absurd _ a => lower a
  | .abort _ e => .abort (emit e .ret)

def chunk (f : Exec) (s : Memory) (e : Code) := exec (scalarsOf f) (projectStore s) e []

def execute (f : Exec) (s : Memory) : Block → Result
  | .scalar e => next (chunk f s e) fun v => .ok (.scalar v)
  | .read x => .ok (s x)
  | .bind x a b => (execute f s a).bind fun v => execute f (store s x v) b
  | .make o t e => next (chunk f s e) fun v => .ok (.tagged o t v)
  | .branch c a b => next (chunk f s c) (test (fun _ => execute f s a) (fun _ => execute f s b))
  | .jump i e => next (chunk f s e) (f i)
  | .cases o fs a => (execute f s a).bind (dispatch f o fs)
  | .abort e => next (chunk f s e) die

theorem chunk_eq (f s e) : chunk f s (emit e .ret) = expr f s e := by
  rw [chunk,emitted]
  exact UnionFlow.bind_ok _

theorem lowered (f s e) : execute f s (lower e) = evaluate f s e := by
  induction e generalizing s with
  | make _ _ _ a => cases a <;> simp only [lower,execute,chunk_eq,evaluate] <;> rfl
  | _ => simp only [lower,execute,chunk_eq,evaluate, *]

/-- Omitting unavailable instances can only introduce a stuck state.
    The separate typing proof rules out this state on every admitted call. -/
def Refines {α : Type} (bad x y : α) := x = bad ∨ x = y

theorem refl {α : Type} {x bad : α} : Refines bad x x := .inr rfl

theorem scalar_step {x y : Outcome} {f g : Value → Outcome} (h : Refines .stuck x y)
    (step : ∀ v, Refines .stuck (f v) (g v)) :
    Refines .stuck (x.bind f) (y.bind g) := by
  rcases h with rfl | rfl
  · exact .inl rfl
  cases x <;> first | exact step _ | exact refl

theorem scalar_mono {f g : Exec} (h : ∀ i v, Refines .stuck (f i v) (g i v)) (s e) :
    Refines .stuck (eval (scalarsOf f) s e) (eval (scalarsOf g) s e) := by
  induction e generalizing s with
  | lit | action | read => exact refl
  | cover _ _ _ ih => exact ih s
  | ascribe _ _ _ ih | index _ _ _ ih | display _ _ ih | abort _ _ ih => exact scalar_step (ih s) fun _ => refl
  | call _ i _ ih =>
    apply scalar_step (ih s)
    intro v
    unfold scalarsOf
    rcases h i v with eq|eq <;> rw [eq]
    · exact .inl rfl
    · exact refl
  | bind _ _ _ ia ib => exact scalar_step (ia s) fun _ => ib _
  | binary _ _ _ _ ia ib => exact scalar_step (ia s) fun _ => scalar_step (ib s) fun _ => refl
  | branch _ _ _ _ ic ia ib =>
    apply scalar_step (ic s)
    intro v
    cases v with
    | bit b => cases b
               · exact ib s
               · exact ia s
    | _ => exact refl

theorem next_step {x y : Outcome} {f g : Value → Result} (h : Refines .stuck x y)
    (step : ∀ v, Refines .stuck (f v) (g v)) :
    Refines .stuck (next x f) (next y g) := by
  rcases h with rfl | rfl
  · exact .inl rfl
  cases x <;> first | exact step _ | exact refl

theorem bind_step {x y : Result} {f g : Datum → Result} (h : Refines .stuck x y)
    (step : ∀ v, Refines .stuck (f v) (g v)) :
    Refines .stuck (x.bind f) (y.bind g) := by
  rcases h with rfl | rfl
  · exact .inl rfl
  cases x <;> first | exact step _ | exact refl

theorem mono {f g : Exec} (h : ∀ i v, Refines .stuck (f i v) (g i v)) (s e) :
    Refines .stuck (evaluate f s e) (evaluate g s e) := by
  have step (s e) : Refines .stuck (expr f s e) (expr g s e) := scalar_mono h _ _
  induction e generalizing s with
  | scalar e | abort _ e => exact next_step (step s e) fun _ => refl
  | read => exact refl
  | make _ _ _ a =>
    cases a with
    | none => exact refl
    | some e => exact next_step (step s e) fun _ => refl
  | jump _ i e => exact next_step (step s e) (h i)
  | bind _ _ ia ib => exact bind_step (ia s) fun _ => ib _
  | absurd _ _ ih => exact ih s
  | cases _ o fs _ _ ih =>
    apply bind_step (ih s)
    intro v
    cases v with
    | scalar => exact refl
    | tagged l t w =>
      by_cases eq : l = o <;> cases m : fs[t]? <;>
        simp only [dispatch,eq,↓reduceIte,m] <;> first | exact refl | exact h _ _
  | branch _ c _ _ ia ib =>
    apply next_step (step s c)
    intro v
    cases v with
    | bit b => cases b
               · exact ib s
               · exact ia s
    | _ => exact refl

end Fresh.Interval.UnionFlow.Returns
