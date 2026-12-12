import Fresh.EffectArgsRefine

/-! The state can include a trace. These lemmas concern returning
    argument computations, before any curried application is executed. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Eval
variable {A S : Type}

abbrev Expr (S A : Type) := S → A × S

def seq : List (Expr S A) → Expr S (List A)
  | [], s => ([],s)
  | e :: es, s =>
    let (v,t) := e s
    let (vs,u) := seq es t
    (v :: vs,u)

def args : List (Arg (Expr S A)) → Expr S (List (Arg A))
  | [], s => ([],s)
  | a :: xs, s =>
    let (v,t) := a.value s
    let (vs,u) := args xs t
    (a.map (fun _ => v) :: vs,u)

theorem order (xs : List (Arg (Expr S A))) (s) :
    ((args xs s).1.map Arg.value,(args xs s).2) = seq (xs.map Arg.value) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    simp only [args,List.map_cons,seq,← ih (a.value s).2]
    cases a <;> rfl

def arrange (unit : A) (head kind) (xs : List (Arg (Expr S A))) (s : S) :=
  let (vs,t) := args xs s
  (pack unit head kind (.c vs),t)

theorem state (unit : A) (head kind) (xs : List (Arg (Expr S A))) (s) :
    (arrange unit head kind xs s).2 = (seq (xs.map Arg.value) s).2 := by
  rw [← order]
  rfl

theorem named (unit : A) (head kind) (xs : List (Arg (Expr S A))) (s)
    (h : names (args xs s).1 ≠ []) :
    arrange unit head kind xs s =
      (some ⟨some (names (args xs s).1),positions (args xs s).1⟩,
       (seq (xs.map Arg.value) s).2) := by
  rw [← order]
  have ok (ys : List (Arg A)) (e : names ys ≠ []) :
      pack unit head kind (.c ys) = some ⟨some (names ys),positions ys⟩ := by
    cases ys with
    | nil => contradiction
    | cons => exact named_first _ _ _ e
  exact congrArg (·, (args xs s).2) (ok _ h)

def field (x : Nat) (e : Expr S A) : Expr S (Row A) := fun s =>
  let (v,t) := e s
  (single x v,t)

def merge : List (Expr S (Row A)) → Expr S (Row A)
  | [], s => (empty,s)
  | e :: es, s =>
    let (r,t) := e s
    let (rs,u) := merge es t
    (overlay r rs,u)

theorem strict (xs : List (Expr S (Row A))) (s) :
    merge xs s = ((seq xs s).1.foldr overlay empty,(seq xs s).2) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [merge,seq,ih,List.foldr_cons]

theorem hidden (x : Nat) (a b : Expr S A) (s) :
    ((merge [field x a,field x b] s).1 x,(merge [field x a,field x b] s).2) =
      (some (a s).1,(b (a s).2).2) := by
  simp [merge,field,overlay,single]

end Fresh.Effect.Branch.Regular.Nested.Args.Eval
