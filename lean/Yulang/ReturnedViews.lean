import Yulang.StructuralBase

/-!
# Checking an arrow returned by a binding (§4.2, §5.5b)

The actual function and the written value view are resolved finite spines
of strict arguments. The caller supplies written inputs, the callee supplies
the final result, and every call keeps its actual latent row. A written
upper bound restricts only that call. The effect of creating the function
belongs to the enclosing expression and is outside the spine.

The checker takes the endpoint and finalized row tests as parameters.
The structural consequence uses subtype endpoints. The operational
consequence also admits other pure endpoint conversions. Both leave
source resolution, casts, permission inference and the VM representation
of a closure to their respective implementations.
-/
namespace Yulang.ReturnedViews

variable {A R : Type}

abbrev Spine (A R : Type) := List (A × R)

structure Arrow (A R : Type) where
  stages : Spine A R
  result : A
  deriving DecidableEq

variable (flow : A → A → Bool) (below : R → R → Bool)

def allowed (r : R) : Option R → Bool
  | none => true
  | some limit => below r limit

/-- Inputs are checked in the opposite direction to the final output. -/
inductive Stages : Spine A R → Spine A (Option R) → Spine A R → Prop where
  | done : Stages [] [] []
  | step : flow x a = true → allowed below r bound = true → Stages rest next view →
      Stages ((a,r) :: rest) ((x,bound) :: next) ((x,r) :: view)

structure Fits (source : Arrow A R) (written : Arrow A (Option R)) (exposed : Arrow A R) : Prop where
  calls : Stages flow below source.stages written.stages exposed.stages
  result : flow source.result written.result = true
  publishes : exposed.result = written.result

def connect : Spine A R → Spine A (Option R) → Option (Spine A R)
  | [], [] => some []
  | (a,r) :: rest, (x,bound) :: next =>
    if flow x a && allowed below r bound then
      (connect rest next).map ((x,r) :: ·)
    else none
  | _, _ => none

def publish (source : Arrow A R) (written : Arrow A (Option R)) : Option (Arrow A R) :=
  if flow source.result written.result then
    (connect flow below source.stages written.stages).map (fun xs => ⟨xs, written.result⟩)
  else none

variable {flow below}

theorem stage_iff {a x : A} {r : R} {bound : Option R} {rest next view} :
    Stages flow below ((a,r) :: rest) ((x,bound) :: next) view ↔
      flow x a = true ∧ allowed below r bound = true ∧
      ∃ tail, Stages flow below rest next tail ∧ view = (x,r) :: tail := by
  constructor
  · intro h
    cases h with
    | step i e more => exact ⟨i, e, _, more, rfl⟩
  · rintro ⟨i, e, tail, more, rfl⟩
    exact .step i e more

theorem connect_iff (flow : A → A → Bool) (below : R → R → Bool)
    (source written view) :
    connect flow below source written = some view ↔ Stages flow below source written view := by
  induction source generalizing written view with
  | nil =>
    cases written with
    | nil =>
      constructor
      · intro h
        have eq : [] = view := Option.some.inj h
        subst view
        exact .done
      · intro h
        cases h
        rfl
    | cons => exact ⟨by simp [connect], by intro h; cases h⟩
  | cons s rest ih =>
    rcases s with ⟨a,r⟩
    cases written with
    | nil => exact ⟨by simp [connect], by intro h; cases h⟩
    | cons w next =>
      rcases w with ⟨x,b⟩
      rw [connect, stage_iff]
      split <;> simp_all [Option.map_eq_some_iff, eq_comm (a := view)]

theorem exact (flow : A → A → Bool) (below : R → R → Bool)
    (source written exposed) :
    publish flow below source written = some exposed ↔ Fits flow below source written exposed := by
  rw [publish]
  split
  · rename_i h
    rw [Option.map_eq_some_iff]
    constructor
    · rintro ⟨_, good, rfl⟩
      exact ⟨(connect_iff ..).mp good, h, rfl⟩
    · rintro ⟨calls, _, result⟩
      exact ⟨_, (connect_iff ..).mpr calls, by cases exposed; simp_all⟩
  · rename_i h
    exact ⟨by simp, fun ok => (h ok.result).elim⟩

theorem rejected_iff (flow : A → A → Bool) (below : R → R → Bool) (source written) :
    publish flow below source written = none ↔ ¬ ∃ v, Fits flow below source written v := by
  simp only [← exact]
  cases publish flow below source written <;> simp


theorem Stages.exposed_inputs {source written view}
    (h : Stages flow below source written view) :
    view.map Prod.fst = written.map Prod.fst := by
  induction h with
  | done => rfl
  | step _ _ _ ih => simp [ih]

theorem Stages.latent_rows {source written view}
    (h : Stages flow below source written view) :
    view.map Prod.snd = source.map Prod.snd := by
  induction h with
  | done => rfl
  | step _ _ _ ih => simp [ih]

theorem Stages.residual {source written view} (h : Stages flow below source written view)
    (n : Nat) : Stages flow below (source.drop n) (written.drop n) (view.drop n) := by
  induction n generalizing source written view with
  | zero => simpa
  | succ n ih =>
    cases h with
    | done => simp only [List.drop_nil]; exact .done
    | step _ _ rest => exact ih rest

open StructuralBase

def arrows (pureRow : R) : Spine (Ty R) R → Ty R → Ty R
  | [], out => out
  | (a,r) :: rest, out => .arrow a pureRow (arrows pureRow rest out) r

theorem structural {flow : Ty R → Ty R → Bool} {leRow : R → R → Prop}
    (pureRow : R) (refl : ∀ r, leRow r r)
    (endpoints : ∀ a b, flow a b = true → Subtype leRow a b)
    {x w v} (h : Fits flow below x w v) :
    Subtype leRow (arrows pureRow x.stages x.result) (arrows pureRow v.stages v.result) := by
  have result : Subtype leRow x.result v.result := h.publishes.symm ▸ endpoints _ _ h.result
  have calls := h.calls
  generalize x.stages = xs, w.stages = ws, v.stages = vs at calls ⊢
  induction calls with
  | done => exact result
  | step i _ _ ih => exact .arrow (endpoints _ _ i) (refl _) ih (refl _)

/-! Model a pure change of view on curried strict calls. The trace of a
stage can have a different type for each latent row. None of the converters
has access to the trace. A request may stop before the last argument. -/

variable {V : A → Type} {Log : R → Type}

inductive Adapter (V : A → Type) : Spine A R → Spine A R → Type where
  | done : Adapter V [] []
  | step : (V x → V a) → Adapter V rest view →
      Adapter V ((a,r) :: rest) ((x,r) :: view)

theorem Stages.realizable {xs ys zs} (h : Stages flow below xs ys zs)
    (cast : ∀ a b, flow a b = true → V a → V b) :
    Nonempty (Adapter V xs zs) := by
  induction h with
  | done => exact ⟨.done⟩
  | step i _ _ ih =>
    obtain ⟨tail⟩ := ih
    exact ⟨.step (cast _ _ i) tail⟩

def FunctionAt (V : A → Type) (Log : R → Type) : Spine A R → A → Type
  | [], out => V out
  | (a,r) :: rest, out => V a → Log r × FunctionAt V Log rest out

inductive Request (V : A → Type) : Spine A R → Type where
  | stop : Request V xs
  | arg : V a → Request V rest → Request V ((a,r) :: rest)

def Adapter.inputs : {xs ys : Spine A R} → Adapter V xs ys → Request V ys → Request V xs
  | _, _, _, .stop => .stop
  | _, _, .step enter rest, .arg value next => .arg (enter value) (rest.inputs next)

variable {a b : A}

def Adapter.wrap (finish : V a → V b) :
    {xs ys : Spine A R} → Adapter V xs ys → FunctionAt V Log xs a → FunctionAt V Log ys b
  | _, _, .done, f => finish f
  | _, _, .step enter rest, f => fun arg =>
    let (trace, next) := f (enter arg)
    (trace, rest.wrap finish next)

def observe : {xs : Spine A R} → FunctionAt V Log xs a → Request V xs →
    List (Sigma Log) × Option (V a)
  | [], f, .stop => ([], some f)
  | _ :: _, _, .stop => ([], none)
  | (_,r) :: _, f, .arg arg next =>
    let (trace, g) := f arg
    let (later, result) := observe g next
    (⟨r, trace⟩ :: later, result)

/-- All partial calls keep their trace. The result conversion is observed
only after the final argument, including when that argument has type unit. -/
theorem observe_wrap {xs ys : Spine A R} (p : Adapter V xs ys)
    (f : FunctionAt V Log xs a) (finish : V a → V b) (request : Request V ys) :
    observe (p.wrap finish f) request =
      ((observe f (p.inputs request)).1, (observe f (p.inputs request)).2.map finish) := by
  induction p with
  | done => cases request; rfl
  | step enter rest ih =>
    cases request with
    | stop => rfl
    | arg value next =>
      let g := (f (enter value)).2
      have eq := ih g next
      exact congrArg (fun pair =>
        (⟨_, (f (enter value)).1⟩ :: pair.1, pair.2)) eq

theorem checked_call {x w v} (h : Fits flow below x w v)
    (cast : ∀ a b, flow a b = true → V a → V b)
    (Log : R → Type) :
    ∃ (p : Adapter V x.stages v.stages) (finish : V x.result → V v.result),
      ∀ (f : FunctionAt V Log x.stages x.result) (request : Request V v.stages),
        observe (p.wrap finish f) request =
          ((observe f (p.inputs request)).1, (observe f (p.inputs request)).2.map finish) := by
  obtain ⟨p⟩ := h.calls.realizable cast
  have out : flow x.result v.result = true := h.publishes.symm ▸ h.result
  exact ⟨p, cast _ _ out, fun f r => observe_wrap p f _ r⟩

namespace Replay

variable [DecidableEq A] [DecidableEq R]

def check (flow : A → A → Bool) (below : R → R → Bool)
    (source : Arrow A R) (written : Arrow A (Option R)) (observed : Option (Arrow A R)) : Bool :=
  decide (publish flow below source written = observed)

theorem sound {x w v} (h : check flow below x w (some v) = true) :
    Fits flow below x w v :=
  (exact ..).mp (of_decide_eq_true h)

theorem rejected {x w} (h : check flow below x w none = true) :
    ¬ ∃ v, Fits flow below x w v :=
  (rejected_iff ..).mp (of_decide_eq_true h)

end Replay
end Yulang.ReturnedViews
