import Fresh.ScriptSiblingEvidence

/-! §6.3. Associated rows are outputs. Resolve by the unnamed inputs,
    then check row equations on every node of the evidence, including
    children whose methods the specialized program never calls. -/
namespace Fresh.Effect.ScriptRows.Prerequisites.RowEq
open Fresh.Interval
open Where (Goal Registry Dictionary)
open Named (Value)

abbrev Equation := Entry × Entry
abbrev Constraints := Nat → List Equation

def Same (xs ys : List Key) := ∀ k, k ∈ xs ↔ k ∈ ys

def same (xs ys : List Key) : Bool :=
  xs.all (fun k => decide (k ∈ ys)) && ys.all (fun k => decide (k ∈ xs))

theorem same_exact {xs ys : List Key} : same xs ys = true ↔ Same xs ys := by
  simp only [same, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨a,b⟩ k => ⟨a k,b k⟩,fun h => ⟨fun k => (h k).mp,fun k => (h k).mpr⟩⟩

theorem offers {xs ys : List Key} (h : Same xs ys) {n : Nat} :
    MethodBody.offers (n := n) xs = MethodBody.offers ys := by
  unfold Same at h
  funext o
  simp only [MethodBody.offers,h]

def Source (s : Slots) (ds : List Dictionary) : Entry → List Key → Prop
  | .fixed xs, ys => xs = ys
  | .child j k, ys => ∃ d, ds[j]? = some d ∧ Reads s d k ys

def Holds (s : Slots) (ds : List Dictionary) (eq : Equation) :=
  ∃ xs ys, Source s ds eq.1 xs ∧ Source s ds eq.2 ys ∧ Same xs ys

inductive Coherent (s : Slots) (cs : Constraints) : Dictionary → Prop where
  | node {i ys ds} : (∀ e ∈ cs i, Holds s ds e) →
      (∀ d ∈ ds, Coherent s cs d) → Coherent s cs (.node i ys ds)

def read (s : Slots) (fuel : Nat) (ds : List Dictionary) : Entry → Option (List Key)
  | .fixed xs => some xs
  | .child j k => ds[j]?.bind fun d => project s fuel d k

def test (s : Slots) (fuel : Nat) (ds : List Dictionary) (eq : Equation) : Bool :=
  match read s fuel ds eq.1, read s fuel ds eq.2 with
  | some xs, some ys => same xs ys
  | _, _ => false

def check (s : Slots) (cs : Constraints) : Nat → Dictionary → Bool
  | 0, _ => false
  | fuel+1, .node i _ ds =>
      (cs i).all (test s fuel ds) && ds.all (check s cs fuel)

variable {r : Registry} {s : Slots} {cs : Constraints} {g : Goal} {d : Dictionary}
  {i fuel v k : Nat} {ys : Where.Bindings} {ds : List Dictionary} {ops : List Key}

theorem read_exact (ok : r.Valid) (parent : r.Derives g (.node i ys ds))
    (enough : g.mass < fuel + 1) {entry : Entry} :
    read s fuel ds entry = some ops ↔ Source s ds entry ops := by
  cases entry with
  | fixed => simp [read,Source]
  | child j k =>
    simp only [read,Option.bind_eq_some_iff,Source]
    apply exists_congr
    intro a
    have subAt (h : ds[j]? = some a) :
        project s fuel a k = some ops ↔ Reads s a k ops := by
      obtain ⟨b,lt,sub⟩ := descend ok parent h
      exact project_exact ok sub (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ enough))
    exact ⟨fun ⟨p,q⟩ => ⟨p,(subAt p).mp q⟩,fun ⟨p,q⟩ => ⟨p,(subAt p).mpr q⟩⟩

theorem test_exact (ok : r.Valid) (parent : r.Derives g (.node i ys ds))
    (enough : g.mass < fuel + 1) {eq : Equation} :
    test s fuel ds eq = true ↔ Holds s ds eq := by
  simp only [Holds, ← read_exact ok parent enough, ← same_exact]
  unfold test
  cases read s fuel ds eq.1 <;> cases read s fuel ds eq.2 <;> simp

theorem check_exact (ok : r.Valid) (der : r.Derives g d) (enough : g.mass < fuel) :
    check s cs fuel d = true ↔ Coherent s cs d := by
  induction fuel generalizing g d with
  | zero => contradiction
  | succ fuel ih =>
    cases d with
    | node i ys ds =>
      have child : ∀ a ∈ ds, check s cs fuel a = true ↔ Coherent s cs a := by
        intro a ha
        obtain ⟨j,atJ⟩ := List.mem_iff_getElem?.mp ha
        obtain ⟨b,lt,sub⟩ := descend ok der atJ
        exact ih sub (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ enough))
      simp only [check, Bool.and_eq_true, List.all_eq_true, test_exact ok der enough]
      constructor
      · exact fun ⟨h,all⟩ => .node h fun a m => (child a m).mp (all a m)
      · rintro ⟨h,all⟩
        exact ⟨h,fun a m => (child a m).mpr (all a m)⟩

def query (r : Registry) (s : Slots) (cs : Constraints) (g : Goal) (v k : Nat) :
    Option (Value × List Key) := do
  let e ← r.resolve g
  if check s cs (g.mass+1) e then
    return (← e.answer v, ← project s (g.mass+1) e k)
  else none

theorem query_exact {x : Value} :
    query r s cs g v k = some (x,ops) ↔
    r.Valid ∧ ∃ e, r.Derives g e ∧ Coherent s cs e ∧ e.answer v = some x ∧ Reads s e k ops := by
  unfold query
  simp only [bind,Option.bind_eq_some_iff, Registry.resolve_exact]
  constructor
  · rintro ⟨e,⟨ok,der⟩,h⟩
    split at h
    · rename_i yes
      simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨y,val,z,row,rfl,rfl⟩ := h
      exact ⟨ok,e,der,(check_exact ok der (Nat.lt_succ_self _)).mp yes,
        val,(project_exact ok der (Nat.lt_succ_self _)).mp row⟩
    · contradiction
  · rintro ⟨ok,e,der,valid,val,row⟩
    refine ⟨e,⟨ok,der⟩,?_⟩
    rw [ite_eq_left ((check_exact ok der (Nat.lt_succ_self _)).mpr valid)]
    simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq]
    exact ⟨_,val,_,(project_exact ok der (Nat.lt_succ_self _)).mpr row,rfl,rfl⟩

/-- A shared row equation preserves every observable operation. Its
    substitution does not include the permission at any use site. -/
theorem substitute {a b : Entry} (ok : r.Valid)
    (parent : r.Derives g (.node i ys ds)) (valid : Coherent s cs (.node i ys ds))
    (eq : (a,b) ∈ cs i) {xs zs : List Key}
    (left : Source s ds a xs) (right : Source s ds b zs) {n : Nat} :
    MethodBody.offers (n := n) xs = MethodBody.offers zs := by
  cases valid with
  | node localEq _ =>
    have h := (test_exact ok parent (Nat.lt_succ_self _)).mpr (localEq _ eq)
    rw [test,(read_exact ok parent (Nat.lt_succ_self _)).mpr left,
      (read_exact ok parent (Nat.lt_succ_self _)).mpr right] at h
    exact offers (same_exact.mp h)

/-- Representing an equality class by one occurrence preserves
    every comparison, including rejection of a missing output. -/
theorem redirect (s : Slots) (fuel : Nat) (ds : List Dictionary)
    (x y z : Entry) (h : test s fuel ds (x,y) = true) :
    test s fuel ds (x,z) = test s fuel ds (y,z) := by
  unfold test at h ⊢
  cases a : read s fuel ds x <;> cases b : read s fuel ds y <;>
    simp only [a,b] at h <;> try contradiction
  rename_i xs ys
  have eq := same_exact.mp h
  cases read s fuel ds z with
  | none => rfl
  | some zs =>
    change same xs zs = same ys zs
    apply Bool.eq_iff_iff.mpr
    rw [same_exact,same_exact]
    unfold Same at *
    simp only [eq]

/-- The shallow handler theorem now admits method contracts only
    for evidence that satisfies the associated row equations. -/
theorem handle {n v : Nat} {x : Value} {A B C : Type}
    {sig : MethodRecursion.Signatures n A B} {code : MethodRecursion.Bodies n A B}
    (found : query r s cs g v k = some (x,ops)) (checked : MethodRecursion.Checked sig code)
    (member : Dictionary → Nat) (arg : A) (depth : Nat)
    (Q : C → Prop) (typed : B → Value → Prop)
    (admitted : ∀ e, r.Derives g e → Coherent s cs e → e.answer v = some x → Reads s e k ops →
      (sig (member e)).input arg ∧
      (∀ z, (sig (member e)).result z → typed z x) ∧
      (∀ o, (sig (member e)).row o → MethodBody.offers ops o))
    (target : Mark n) (pat : Pattern) (values arms : Row n)
    (value : Option B → Trace n C) (arm : Nat → (Nat → Trace n (Option B)) → Trace n C)
    (ret : ∀ z, (∀ y, z = some y → typed y x) → (value z).Fits values Q)
    (op : ∀ a cont, pat.matchesPayload a = true →
      (∀ b, Trace.Fits (MethodBody.offers ops) (fun z => ∀ y, z = some y → typed y x) (cont b)) →
      (arm a cont).Fits arms Q) :
    ∃ e, r.resolve g = some e ∧ Coherent s cs e ∧
      ((MethodRecursion.run code depth (member e) arg).handle target pat.matchesPayload value arm).Fits
        (join (residual (MethodBody.offers ops) target pat) (join values arms)) Q := by
  obtain ⟨ok,e,der,valid,xans,eops⟩ := query_exact.mp found
  have orig := Prerequisites.query_exact.mpr ⟨ok,e,der,xans,eops⟩
  have unique : ∀ a, r.Derives g a → Coherent s cs a := by
    intro a other
    rwa [Registry.unique ok other der]
  obtain ⟨a,res,fit⟩ := Prerequisites.handle orig checked member arg depth Q typed
    (fun a h => admitted a h (unique a h)) target pat values arms value arm ret op
  exact ⟨a,res,unique a ((r.resolve_exact _ _).mp res).2,fit⟩

end Fresh.Effect.ScriptRows.Prerequisites.RowEq
