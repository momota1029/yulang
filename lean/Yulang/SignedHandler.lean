import Yulang.CompanionInference

/-! §5.2–5.5 and §10.3. A handler can compare an incoming occurrence
in its original coordinates against the inverse image of the visible
point. The boundary list is outermost first. No coordinate of the
incoming occurrence is assumed to be fresh or zero. -/
namespace Yulang.UnifiedInference.SignedHandler

open Directed OperationalTyping InfiniteOperationalCorrespondence
open InfiniteRowHygiene (image residualRow)
open RecursiveRows (SetRow)
open RecursiveEffects (SchemeEnv)
open OperationalCorrespondence (erase)

variable {n : Nat} {Key Atom α A B P R : Type} {Γ : List Shape} {s : Shape}

abbrev Path (n : Nat) (Key : Type) := List (Boundary n Key)

def cross : Path n Key → Occurrence n Key → Occurrence n Key
  | [], o => o
  | b :: bs, o => b.transform (cross bs o)

def back : Path n Key → Occurrence n Key → Occurrence n Key
  | [], o => o
  | .protect i p :: bs, o => back bs (release i p o)
  | .release i p :: bs, o => back bs (protect i p o)

theorem back_cross (bs : Path n Key) (o : Occurrence n Key) : back bs (cross bs o) = o := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [cross, back, Boundary.transform, ih]

theorem cross_back (bs : Path n Key) (o : Occurrence n Key) : cross bs (back bs o) = o := by
  induction bs generalizing o with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [cross, back, Boundary.transform, ih]

@[simp] theorem cross_key (bs : Path n Key) (o : Occurrence n Key) :
    (cross bs o).key = o.key := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> exact ih

theorem cross_weights (bs : Path n Key) (o : Occurrence n Key) (i : Fin n) :
    (cross bs o).weights i = o.weights i + (cross bs (raw o.key)).weights i := by
  induction bs with
  | nil => exact (Int.add_zero _).symm
  | cons b bs ih =>
    cases b <;> simp only [cross, Boundary.transform, protect, release, shift, cross_key, ih, raw]
      <;> split <;> omega

def target (bs : Path n Key) (k : Key) := back bs (raw k)

theorem capture_iff (bs : Path n Key) (k : Key) (o : Occurrence n Key) :
    Capturable [k] (cross bs o) ↔ o = target bs k := by
  constructor
  · rintro ⟨key, weights⟩
    have eq : cross bs o = raw k := Occurrence.ext (List.mem_singleton.mp key) weights
    exact (back_cross bs o).symm.trans (congrArg (back bs) eq)
  · rintro rfl
    rw [target, cross_back]
    exact ⟨List.mem_singleton_self _, fun _ => rfl⟩

theorem balance_iff (bs : Path n Key) (k : Key) (o : Occurrence n Key) :
    o = target bs k ↔ o.key = k ∧
      ∀ i, o.weights i + (cross bs (raw o.key)).weights i = 0 := by
  rw [← capture_iff]
  simp only [Capturable, List.mem_singleton, cross_key, cross_weights bs o]

/-- The one point excluded in source coordinates. This is independent
of any finiteness, nonnegativity or satisfiability condition on the row. -/
theorem residual_exact (bs : Path n Key) (k : Key) (r : SetRow n Key) :
    residualRow [k] (image (cross bs) r) =
      image (cross bs) (fun o => r o ∧ o ≠ target bs k) := by
  funext x
  apply propext
  constructor
  · rintro ⟨⟨o, member, rfl⟩, pass⟩
    exact ⟨o, ⟨member, mt (capture_iff bs k o).mpr pass⟩, rfl⟩
  · rintro ⟨o, ⟨member, pass⟩, rfl⟩
    exact ⟨⟨o, member, rfl⟩, mt (capture_iff bs k o).mp pass⟩

variable [DecidableEq Key]

/-- Forwarding keeps the handler. The continuation passed to a
matching arm crosses the same boundaries without reinstalling it. -/
def dispatch (bs : Path n Key) (k : Key)
    (ret : A → Computation n Key P R B)
    (arm : P → (R → Computation n Key P R A) → Computation n Key P R B) :
    Computation n Key P R A → Computation n Key P R B
  | .pure v => ret v
  | .request o p next =>
    if o = target bs k then
      arm p (fun x => Computation.mapRequests (cross bs) (next x))
    else .request (cross bs o) p (fun x => dispatch bs k ret arm (next x))

theorem dispatch_exact (bs : Path n Key) (k : Key)
    (ret : A → Computation n Key P R B)
    (arm : P → (R → Computation n Key P R A) → Computation n Key P R B)
    (t : Computation n Key P R A) :
    dispatch bs k ret arm t =
      Computation.shallowHandle [k] ret (fun _ => arm)
        (Computation.mapRequests (cross bs) t) := by
  induction t with
  | pure => rfl
  | request o p next ih =>
    simp only [dispatch, Computation.mapRequests, Computation.shallowHandle, capture_iff, ih]

abbrev Pending (n : Nat) (Key Atom : Type) (s : Shape) :=
  Path n Key × Tree n Key Atom s

def finish (p : Pending n Key Atom s) : Tree n Key Atom s :=
  Computation.mapRequests (cross p.1) p.2

omit [DecidableEq Key] in
private theorem done (t : Tree n Key Atom s) : finish ([], t) = t :=
  Computation.mapRequests_id _

omit [DecidableEq Key] in
private theorem step (b : Boundary n Key) (p : Pending n Key Atom s) :
    finish (b :: p.1, p.2) = Computation.mapRequests b.transform (finish p) := by
  unfold finish
  rw [Computation.mapRequests_comp]
  rfl

/-- Evaluate with a pending path, including in closure bodies and
both arms. No annotation or witness for the path is an input. -/
def prepare {Γ : List Shape} {s : Shape} (env : Env (Tree n Key Atom) Γ) : Expr n Key Atom Γ s → Pending n Key Atom s
  | .var i => ([], env i)
  | .lit v => ([], .pure v)
  | .lam _ e => ([], .pure (fun arg => finish (prepare (Env.cons arg env) e)))
  | .app f x => ([], (finish (prepare env f)).bind fun fn => fn (finish (prepare env x)))
  | .pair x y => ([], (finish (prepare env x)).bind fun a =>
      (finish (prepare env y)).bind fun b => .pure (a,b))
  | .fst e => ([], (finish (prepare env e)).bind fun v => .pure v.1)
  | .snd e => ([], (finish (prepare env e)).bind fun v => .pure v.2)
  | .letE x y => ([], (finish (prepare env x)).bind fun a =>
      finish (prepare (Env.cons (.pure a) env) y))
  | .request k x => ([], (finish (prepare env x)).bind fun a =>
      .request (raw k) a (fun v => .pure v))
  | .boundary b e =>
      let p := prepare env e
      (b :: p.1, p.2)
  | .handler k _ action returned operated =>
      let p := prepare env action
      ([], dispatch p.1 k
        (fun v => finish (prepare (Env.cons (.pure v) env) returned))
        (fun payload resume =>
          finish (prepare (Env.cons (s := .atom) (.pure payload)
            (Env.cons (s := .arrow .atom _) (.pure (fun arg => arg.bind resume)) env))
            operated)) p.2)
  | .widen _ e => prepare env e

def run (env : Env (Tree n Key Atom) Γ) (e : Expr n Key Atom Γ s) := finish (prepare env e)

theorem run_eq_eval (env : Env (Tree n Key Atom) Γ) (e : Expr n Key Atom Γ s) :
    run env e = eval env e := by
  unfold run
  induction e <;> simp only [prepare, done, step, eval, *]
  rename_i action returned operated iha ihr iho
  rw [dispatch_exact]
  exact congrArg (Computation.shallowHandle _ _ _) (iha env)

section Static
open Inference (Comp)
open InfiniteRowHygiene (image_comp image_identity image_inverse Included)
open RecursiveRows (algebra)

variable (bindings : List (CoreBinding n Key))

def wrap : Path n Key → Expr n Key Atom Γ s → Expr n Key Atom Γ s
  | [], e => e
  | b :: bs, e => .boundary b (wrap bs e)

def transport (bs : Path n Key) (c : CoreComp n Key) : CoreComp n Key :=
  (c.1, image (cross bs) c.2)

omit [DecidableEq Key] in
private theorem wrap_typed (bs : Path n Key) (e : Expr n Key Atom Γ s)
    (c : CoreComp n Key) (h : CoreTyping bindings (erase e) c) :
    CoreTyping bindings (erase (wrap bs e)) (transport bs c) := by
  induction bs with
  | nil =>
    change CoreTyping bindings (erase e) (c.1, image id c.2)
    rw [image_identity]
    exact h
  | cons b bs ih =>
    refine .boundary (boundary := b) (input := transport bs c) ih ?_ ?_
    · exact .refl _
    cases b <;> rintro o ⟨_, ⟨src, member, rfl⟩, rfl⟩ <;> exact ⟨src, member, rfl⟩

omit [DecidableEq Key] in
private theorem unwrap_typed (bs : Path n Key) (e : Expr n Key Atom Γ s)
    (out : CoreComp n Key) (h : CoreTyping bindings (erase (wrap bs e)) out) :
    ∃ c, CoreTyping bindings (erase e) c ∧
      Comp.le (Model n Key) (transport bs c) out := by
  induction bs generalizing out with
  | nil =>
    refine ⟨out, h, .refl _, ?_⟩
    rintro _ ⟨o, member, rfl⟩
    exact member
  | cons b bs ih =>
    cases h with
    | boundary inner sub inc =>
      obtain ⟨c, typed, val, row⟩ := ih _ inner
      refine ⟨c, typed, StructuralBase.Subtype.trans val sub, ?_⟩
      rintro _ ⟨o, member, rfl⟩
      apply inc
      cases b <;> exact ⟨cross bs o, row _ ⟨o, member, rfl⟩, rfl⟩

/-- Widening is available at a boundary. For a path of length zero no
additional widening rule is inserted at the action. -/
def Before (bs : Path n Key) (e : Expr n Key Atom Γ s) (c : CoreComp n Key) : Prop :=
  match bs with
  | [] => CoreTyping bindings (erase e) c
  | _ :: _ => ∃ src, CoreTyping bindings (erase e) src ∧ Comp.le (Model n Key) src c

omit [DecidableEq Key] in
theorem before_exact (bs : Path n Key) (e : Expr n Key Atom Γ s) (c : CoreComp n Key) :
    CoreTyping bindings (erase (wrap bs e)) (transport bs c) ↔ Before bindings bs e c := by
  cases bs with
  | nil =>
    change CoreTyping bindings (erase e) (c.1, image id c.2) ↔ CoreTyping bindings (erase e) c
    rw [image_identity]
    exact Iff.rfl
  | cons b bs =>
    constructor
    · intro h
      obtain ⟨src, typed, val, row⟩ := unwrap_typed bindings (b :: bs) e _ h
      refine ⟨src, typed, val, ?_⟩
      exact (InfiniteRowHygiene.image_included_iff _ (Function.LeftInverse.injective
        (back_cross (b :: bs))) _ _).mp row
    · rintro ⟨src, typed, val, row⟩
      refine .boundary (boundary := b) (input := transport bs src) (wrap_typed bindings bs e src typed) val ?_
      cases b <;> rintro o ⟨_, ⟨src, member, rfl⟩, rfl⟩ <;> exact ⟨src, row _ member, rfl⟩

variable {a b : Shape}

def Remaining (bs : Path n Key) (k : Key) (r : SetRow n Key) : SetRow n Key :=
  image (cross bs) (fun o => r o ∧ o ≠ target bs k)

/-- Equivalence of public instances, with all constraints on the action
expressed before the path. The continuation retains the entire arrived
row, including requests that would match again after reinstallation. -/
theorem infer_handler_iff (ctx : SchemeEnv Key (Fin n) α) (ρ : α → CoreComp n Key)
    (related : RecursiveEffects.EnvRel (Model n Key) (rowView n Key) (signatures n Key)
      ρ ctx bindings)
    (bs : Path n Key) (k : Key) (ty : VTy n Key b)
    (action : Expr n Key Atom Γ a) (ret : Expr n Key Atom (a :: Γ) b)
    (arm : Expr n Key Atom (.atom :: .arrow .atom a :: Γ) b) (c : CoreComp n Key) :
    Instance (infer ctx (.last (.handler k ty (wrap bs action) ret arm))) ρ c ↔
      ∃ input returned operated : CoreComp n Key,
        Before bindings bs action input ∧
        CoreTyping (.mono (Comp.pure (Model n Key) input.1) :: bindings) (erase ret) returned ∧
        CoreTyping (.mono (Comp.pure (Model n Key) (.base .unit)) ::
          .mono (Comp.pure (Model n Key) (Comp.arrow (Model n Key)
            (Comp.pure (Model n Key) (.base .unit)) (transport bs input))) :: bindings)
          (erase arm) operated ∧
        (Model n Key).subTy (.union returned.1 operated.1) c.1 ∧
        Included (InfiniteRowHygiene.joinRow (Remaining bs k input.2)
          (InfiniteRowHygiene.joinRow returned.2 operated.2)) c.2 := by
  rw [infer_exact _ _ _ _ _ related, Block.Typing, erase]
  refine Iff.trans (RecursiveEffects.Typing.handler_iff (Model n Key) (rowView n Key)
    (signatures n Key) bindings k (erase (wrap bs action)) (erase ret) (erase arm) c) ?_
  constructor
  · rintro ⟨arrived, returned, operated, ha, hr, ho, val, row⟩
    let input : CoreComp n Key := (arrived.1, image (back bs) arrived.2)
    have eq : transport bs input = arrived := by
      change (arrived.1, image (cross bs) (image (back bs) arrived.2)) = arrived
      exact Prod.ext rfl (image_inverse (back bs) (cross bs) (cross_back bs) arrived.2)
    refine ⟨input, returned, operated, (before_exact bindings bs action input).mp ?_,
      hr, ?_, val, ?_⟩
    · rw [eq]; exact ha
    · rw [eq]; exact ho
    · unfold Remaining
      rw [← residual_exact]
      change Included (InfiniteRowHygiene.joinRow (residualRow [k] (transport bs input).2)
          (InfiniteRowHygiene.joinRow returned.2 operated.2)) c.2
      rw [eq]
      exact row
  · rintro ⟨input, returned, operated, ha, hr, ho, val, row⟩
    unfold Remaining at row
    rw [← residual_exact] at row
    exact ⟨transport bs input, returned, operated,
      (before_exact bindings bs action input).mpr ha, hr, ho, val, row⟩

end Static

theorem sound (ctx : SchemeEnv Key (Fin n) α) (block : Block n Key Atom Γ s)
    (ρ : α → CoreComp n Key) (c : CoreComp n Key)
    (env : Env (Tree n Key Atom) Γ) (depth : Nat)
    (inst : Instance (infer ctx block) ρ c) (inputs : EnvRel ctx ρ env) :
    SafePrefix c depth (run env (code block)) := by
  rw [run_eq_eval]
  exact UnifiedInference.sound ctx block ρ c env depth inst inputs

open FieldInference (Layout Program Artifact shapes)

theorem companion_sound (δ : CompanionInference.Decls n Key Atom) (Γ : List Layout)
    (ctx : SchemeEnv Key (Fin n) α) (src : Program n Key Atom)
    (out : Artifact n Key Atom Γ α) (ρ : α → CoreComp n Key) (c : CoreComp n Key)
    (env : Env (Tree n Key Atom) (shapes Γ)) (depth : Nat)
    (valid : CompanionInference.ValidDecls δ)
    (ok : CompanionInference.infer δ src Γ ctx = some out)
    (typed : Instance out.scheme ρ c) (inputs : EnvRel ctx ρ env) :
    SafePrefix c depth (run env out.code) := by
  rw [run_eq_eval]
  exact (CompanionInference.sound δ src Γ ctx out ρ c env depth valid ok typed inputs).1

end Yulang.UnifiedInference.SignedHandler
