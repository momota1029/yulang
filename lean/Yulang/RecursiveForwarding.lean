import Yulang.ProductOperations

/-! A callback can cross any number of recursive delimiters before its
original handler. Check visibility at each owner, and retain each
request and its entire typed suffix across the skipped delimiters. -/
namespace Yulang.UnifiedInference.QualifiedExecution.RecursiveForwarding

open Directed OperationalTyping
open SignedHandler (Path cross back target capture_iff)
open OperationPackets (Interface Fits)
open InfiniteOperationalCorrespondence (CoreComp)
open RecursiveExecution (Prefix)
open PartialEvaluation (Result)
open DictionaryParameters

variable {n : Nat} {Key Atom α : Type} {s : Shape}

/-- An identity return arm and an arbitrary operation arm. The path
is measured from the callback site, with its inverse on return. -/
structure Layer (n : Nat) (Key Atom : Type) (s : Shape) where
  path : Path n Key
  key : Key
  arm : Atom → (Atom → Result n Key Atom s) → Result n Key Atom s

variable [DecidableEq Key]

abbrev Stack (n : Nat) (Key Atom : Type) (s : Shape) := List (Layer n Key Atom s)

def applyLayer (l : Layer n Key Atom s) (x : Result n Key Atom s) :=
  (Computation.shallowHandle [l.key] Computation.pure (fun _ => l.arm)
    (x.mapRequests (cross l.path))).mapRequests (back l.path)

def through (ls : Stack n Key Atom s) (x : Result n Key Atom s) :=
  ls.foldl (fun t l => applyLayer l t) x

def passes (ls : Stack n Key Atom s) (m : Occurrence n Key) : Prop :=
  ∀ l ∈ ls, ¬ Capturable [l.key] (cross l.path m)

omit [DecidableEq Key] in
theorem passes_exact (ls : Stack n Key Atom s) (m : Occurrence n Key) :
    passes ls m ↔ ∀ l ∈ ls, m ≠ target l.path l.key := by
  simp only [passes, capture_iff]

theorem forwarded (ls : Stack n Key Atom s) (m : Occurrence n Key)
    (p : Atom) (k : Atom → Result n Key Atom s) (skip : passes ls m) :
    through ls (.request m p k) =
      .request m p (fun r => through ls (k r)) := by
  induction ls generalizing k with
  | nil => rfl
  | cons l ls ih =>
    have no := skip l (.head _)
    have step : applyLayer l (.request m p k) =
        .request m p (fun r => applyLayer l (k r)) := by
      simp only [applyLayer, Computation.mapRequests, Computation.shallowHandle,
        ite_eq_right no, SignedHandler.back_cross]
    change through ls (applyLayer l _) = _
    rw [step]
    exact ih _ (fun a h => skip a (.tail _ h))

theorem returned (ls : Stack n Key Atom s) (v : Option (PartialEvaluation.Val n Key Atom s)) :
    through ls (.pure v) = .pure v := by
  induction ls with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Test the original owners separately. The nearest matching operation
may still forward, e.g. on a failed guard. This only finds candidates. -/
def possible (ls : Stack n Key Atom s) (m : Occurrence n Key) : Bool :=
  ls.any fun l => decide (Capturable [l.key] (cross l.path m))

theorem possible_exact (ls : Stack n Key Atom s) (m : Occurrence n Key) :
    possible ls m = true ↔ ∃ l ∈ ls, m = target l.path l.key := by
  simp only [possible, List.any_eq_true, decide_eq_true_eq, capture_iff]

theorem bypass (inner active : Stack n Key Atom s) (m : Occurrence n Key)
    (skip : passes inner m) : possible (inner ++ active) m = possible active m := by
  have none : possible inner m = false := by
    rw [← Bool.not_eq_true, possible_exact]
    rintro ⟨l,h,eq⟩
    exact (passes_exact inner m).mp skip l h eq
  simp only [possible, List.any_append] at *
  rw [none, Bool.false_or]

/-- Observable equality uses the protocol's replies, even if there
are infinitely many. Unobservable cuts are not identified with values. -/
def Same (p : Interface n Key Atom) : Nat → Result n Key Atom s →
    Result n Key Atom s → Prop
  | 0, _, _ => True
  | _+1, .pure v, .pure w => v = w
  | d+1, .request m v k, .request m' w k' =>
      m = m' ∧ v = w ∧ ∀ r, Fits (p.output m.key) (p.describe r) → Same p d (k r) (k' r)
  | _+1, _, _ => False

def Protected (ls : Stack n Key Atom s) (c : CoreComp n Key) :=
  ∀ m, c.2 m → passes ls m

theorem unchanged (p : Interface n Key Atom) (c : CoreComp n Key)
    (ls : Stack n Key Atom s) (d : Nat) (t : Result n Key Atom s)
    (h : Prefix p c d t) (hidden : Protected ls c) :
    Same p d t (through ls t) ∧ Prefix p c d (through ls t) := by
  induction d generalizing t with
  | zero => exact ⟨trivial,trivial⟩
  | succ d ih =>
    cases t with
    | pure v =>
      rw [returned]
      exact ⟨rfl,h⟩
    | request m v k =>
      obtain ⟨inRow, fits, rest⟩ := h
      rw [forwarded _ _ _ _ (hidden m inRow)]
      exact ⟨⟨rfl,rfl,fun r f => (ih _ (rest r f)).1⟩,
        inRow, fits, fun r f => (ih _ (rest r f)).2⟩

variable (δ : Decls n Key Atom) (p : OperationPackets.Protocol Key Atom α)
  (Γ : List FieldInference.Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
  (src : Source n Key Atom) (out : Artifact δ Γ α) (σ : Assignment n Key α)
  (c : CoreComp n Key) (env : Env (Result n Key Atom) (FieldInference.shapes Γ))

theorem sound (stage : RecursiveExecution.Stage n Key Atom) (depth : Nat) (valid : ValidDecls δ)
    (ok : inferUsing δ p Γ ctx src stage = some out)
    (typed : Instance δ (scheme δ Γ out) σ c)
    (inputs : EnvRel δ p Γ ctx σ env) :
    SafePrefix δ p Γ out σ c env depth ∧
    (∀ k, ∃ t, run δ Γ out σ env k = some t ∧
      ∀ ls, Protected ls c →
        Same (p.eval σ.outer) depth t (through ls t) ∧
        Prefix (p.eval σ.outer) c depth (through ls t)) ∧
    (∀ g, Reachable δ σ src.requires g → Resolved δ σ g) ∧
    RecursiveExecution.LinkedDecls δ.core := by
  obtain ⟨safe, linked⟩ := QualifiedExecution.soundUsing δ p Γ ctx src out σ c env stage depth valid ok typed inputs
  refine ⟨safe, fun k => ?_, linked⟩
  obtain ⟨t,run_eq,good⟩ := safe k
  exact ⟨t,run_eq,fun ls => unchanged _ c ls depth t good⟩


section Support
open RecursiveRows (Problem Models Derives Environment)
open RowInference (RowExpr)
variable {Slot : Type}

/-- A back edge can pass through a handler with matching entry/exit
boundaries. The arm's own effects are ordinary independent rules. -/
def backEdge (slot : Slot) (scope : Fin n) (allow : Permission Key) (handled : List Key) :
    RecursiveRows.Rule n Key Slot :=
  ⟨slot, .release scope allow (.residual handled (.protect scope allow (.var slot)))⟩

omit [DecidableEq Key] in
theorem backEdge_models (slot : Slot) (scope : Fin n) (allow : Permission Key)
    (handled : List Key) (rows : Environment n Key Slot) (m : Occurrence n Key)
    (h : (backEdge slot scope allow handled).lower.eval (RecursiveRows.algebra n Key) rows m) :
    rows slot m := by
  obtain ⟨_, ⟨⟨v,base,rfl⟩,_⟩,rfl⟩ := h
  rw [release_protect]
  exact base

omit [DecidableEq Key] in
/-- Remove provisional self references only at their own join.
Any constraints contributed by other operations, arms and callers stay. -/
theorem support (problem : Problem n Key Slot) (slot : Slot) (scope : Fin n)
    (allow : Permission Key) (handled : List Key) :
    Derives (backEdge slot scope allow handled :: problem) = Derives problem := by
  let enlarged := backEdge slot scope allow handled :: problem
  have models (rows : Environment n Key Slot) :
      Models enlarged rows ↔ Models problem rows := by
    constructor
    · exact fun h rule mem => h rule (.tail _ mem)
    · intro h rule mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact backEdge_models slot scope allow handled rows
      · exact h rule old
  funext i m
  apply propext
  rw [RecursiveRows.derives_iff_forced, RecursiveRows.derives_iff_forced]
  exact forall_congr' fun rows => imp_congr (models rows) Iff.rfl

omit [DecidableEq Key] in
/-- The test for surviving a crossed recursive edge is on the protected
occurrence; any occurrence that survives comes back with its original weights. -/
theorem crossEdge_iff (source : Slot) (scope : Fin n) (allow : Permission Key)
    (handled : List Key) (rows : Environment n Key Slot) (m : Occurrence n Key) :
    (backEdge source scope allow handled).lower.eval (RecursiveRows.algebra n Key) rows m ↔
      rows source m ∧ ¬ Capturable handled (protect scope allow m) := by
  constructor
  · rintro ⟨_, ⟨⟨v, base, rfl⟩, survives⟩, rfl⟩
    rw [release_protect]
    exact ⟨base, survives⟩
  · rintro ⟨base, survives⟩
    exact ⟨protect scope allow m, ⟨⟨m, base, rfl⟩, survives⟩, release_protect ..⟩

omit [DecidableEq Key] in
/-- A denied key is caught here precisely when the old signed coordinate
was minus one and all other coordinates were zero. -/
theorem catches_denied (scope : Fin n) (allow : Permission Key) (handled : List Key)
    (m : Occurrence n Key) (denied : allow m.key = false) :
    Capturable handled (protect scope allow m) ↔
      m.key ∈ handled ∧ m.weights scope = -1 ∧
        ∀ j, j ≠ scope → m.weights j = 0 := by
  simp only [Capturable, protect, shift]
  constructor
  · rintro ⟨key, zero⟩
    refine ⟨key, ?_, fun j other => ?_⟩
    · have atScope := zero scope
      simp [denied] at atScope
      omega
    · simpa [other] using zero j
  · rintro ⟨key, atScope, rest⟩
    refine ⟨key, fun j => ?_⟩
    by_cases equal : j = scope
    · subst j
      simp [denied, atScope]
    · simpa [equal] using rest j

/-- Peel exactly the younger activations. The selected shallow arm gets
the original continuation wrapped by the skipped layers, not by itself.
The layers may share an operation and a static code address. -/
theorem first_capture (inner outer : Stack n Key Atom s) (hit : Layer n Key Atom s)
    (m : Occurrence n Key) (p : Atom) (k : Atom → Result n Key Atom s)
    (skip : passes inner m) (found : m = target hit.path hit.key) :
    through (inner ++ hit :: outer) (.request m p k) =
      through outer ((hit.arm p (fun r => (through inner (k r)).mapRequests (cross hit.path)))
        |>.mapRequests (back hit.path)) := by
  have yes := (capture_iff hit.path hit.key m).mpr found
  have split : ∀ t, through (inner ++ hit :: outer) t =
      through outer (applyLayer hit (through inner t)) := by
    intro t
    simp only [through, List.foldl_append, List.foldl_cons]
  rw [split, forwarded inner m p k skip]
  simp only [applyLayer, Computation.mapRequests, Computation.shallowHandle, ite_eq_left yes]

/-- In particular, crossing the same coordinate again can make a
previously negative request visible, even with an arbitrary older stack. -/
theorem negative_capture (inner outer : Stack n Key Atom s)
    (scope : Fin n) (allow : Permission Key) (m : Occurrence n Key)
    (p : Atom) (k : Atom → Result n Key Atom s)
    (arm : Atom → (Atom → Result n Key Atom s) → Result n Key Atom s)
    (skip : passes inner m) (denied : allow m.key = false)
    (negative : m.weights scope = -1) (rest : ∀ j, j ≠ scope → m.weights j = 0) :
    let l : Layer n Key Atom s := ⟨[.protect scope allow], m.key, arm⟩
    through (inner ++ l :: outer) (.request m p k) =
      through outer ((arm p (fun r => (through inner (k r)).mapRequests (cross l.path)))
        |>.mapRequests (back l.path)) := by
  apply first_capture inner outer _ m p k skip
  apply (capture_iff _ _ _).mp
  exact (catches_denied scope allow [m.key] m denied).mpr
    ⟨List.mem_singleton_self _, negative, rest⟩

omit [DecidableEq Key] in
/-- The least closed pair for one simultaneous swap is the seed pair
together with each surviving occurrence from the opposite seed. Two
crossings return only an occurrence already in that same seed. -/
theorem permutation_least
    (leftSeed rightSeed : RecursiveRows.SetRow n Key)
    (leftScope rightScope : Fin n) (leftAllow rightAllow : Permission Key)
    (leftHandled rightHandled : List Key) :
    let leftOK := fun m => ¬ Capturable leftHandled (protect leftScope leftAllow m)
    let rightOK := fun m => ¬ Capturable rightHandled (protect rightScope rightAllow m)
    let edges : Problem n Key Bool :=
      [⟨false, (backEdge true leftScope leftAllow leftHandled).lower⟩,
       ⟨true, (backEdge false rightScope rightAllow rightHandled).lower⟩]
    let least : Environment n Key Bool := fun i m =>
      if i then rightSeed m ∨ leftSeed m ∧ rightOK m
      else leftSeed m ∨ rightSeed m ∧ leftOK m
    Models edges least ∧
      (∀ m, leftSeed m → least false m) ∧ (∀ m, rightSeed m → least true m) ∧
      ∀ rows, Models edges rows →
        (∀ m, leftSeed m → rows false m) → (∀ m, rightSeed m → rows true m) →
        ∀ i m, least i m → rows i m := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro rule mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · intro m h
      change (backEdge true leftScope leftAllow leftHandled).lower.eval
        (RecursiveRows.algebra n Key) _ m at h
      rw [crossEdge_iff] at h
      rcases h with ⟨h | ⟨h, _⟩, pass⟩
      · exact Or.inr ⟨h, pass⟩
      · exact Or.inl h
    · intro m h
      change (backEdge false rightScope rightAllow rightHandled).lower.eval
        (RecursiveRows.algebra n Key) _ m at h
      rw [crossEdge_iff] at h
      rcases h with ⟨h | ⟨h, _⟩, pass⟩
      · exact Or.inr ⟨h, pass⟩
      · exact Or.inl h
  · exact fun _ seed => Or.inl seed
  · exact fun _ seed => Or.inl seed
  · intro rows closed left right i m included
    cases i
    · rcases included with seed | ⟨seed, pass⟩
      · exact left m seed
      · exact closed ⟨false, (backEdge true leftScope leftAllow leftHandled).lower⟩ (by simp) m
          ((crossEdge_iff true leftScope leftAllow leftHandled rows m).mpr ⟨right m seed, pass⟩)
    · rcases included with seed | ⟨seed, pass⟩
      · exact right m seed
      · exact closed ⟨true, (backEdge false rightScope rightAllow rightHandled).lower⟩ (by simp) m
          ((crossEdge_iff false rightScope rightAllow rightHandled rows m).mpr ⟨left m seed, pass⟩)

end Support


open ProductPackets (Signature Data protocol layouts Observe execute)

theorem products {Leaf : Type} (sig : Signature Key α) (keys : List Key)
    (tag : Leaf → Inference.Base) (db : Decls n Key (Data Leaf))
    (client : Source n Key (Data Leaf)) (art : Artifact db (layouts sig keys Γ) α)
    (values : Env (Result n Key (Data Leaf)) (FieldInference.shapes Γ)) (depth : Nat)
    (valid : ValidDecls db)
    (ok : ProductPackets.compile sig keys tag db Γ ctx client = some art)
    (typed : Instance db (scheme db (layouts sig keys Γ) art) σ c)
    (inputs : EnvRel db (protocol tag sig) Γ ctx σ values) :
    ProductPackets.Safe sig keys tag db Γ art σ c values depth ∧
    (∀ fuel, ∃ t, execute sig keys db Γ art σ values fuel = some t ∧
      ∀ ls, Protected ls c →
        Same ((protocol tag sig).eval σ.outer) depth t (through ls t) ∧
        Observe tag sig σ.outer c depth (through ls t)) ∧
    (∀ g, Reachable db σ client.requires g → Resolved db σ g) ∧
    RecursiveExecution.LinkedDecls db.core := by
  obtain ⟨safe, linked⟩ := ProductPackets.sound sig keys tag db Γ ctx client art σ c values
    depth valid ok typed inputs
  refine ⟨safe, fun fuel => ?_, linked⟩
  obtain ⟨t,eq,obs⟩ := safe fuel
  refine ⟨t,eq,fun ls pass => ?_⟩
  obtain ⟨same,checked⟩ := unchanged _ c ls depth t
    ((ProductPackets.observe_iff tag sig σ.outer c depth t).mp obs) pass
  exact ⟨same,(ProductPackets.observe_iff tag sig σ.outer c depth _).mpr checked⟩

end Yulang.UnifiedInference.QualifiedExecution.RecursiveForwarding
