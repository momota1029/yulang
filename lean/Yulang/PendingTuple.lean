import Yulang.FieldInference

/-!
# Numeric tuple demands at an open interface (§4.4, §6.4)

The operation is fixed at the definition. Only the tuple width is missing.
An opening substitutes the receiver and the result in the same environment
as the rest of its scheme. No guessed arity, field label or method is added.
For tuple structs the declared fields and original visibility still govern
selection, independently of the declaration's type arguments.

The demand is equivalent to a fresh full-width upper product. The other
fields may be functions with arbitrary latent rows. Nothing constrains their
values beyond the ordinary reflexive flow. This equivalence holds in every
surrounding constraint context. For the core's right-nested layouts we also
recover the exact path emitted by FieldInference and its safe prefixes.
Construction of the source graph and its correspondence to these layouts
are not assumed to follow from the replay of port numbers.
-/
namespace Yulang.UnifiedInference.PendingTuple

structure Demand (P : Type) where
  input : P
  index : Nat
  result : P

variable {P Q T : Type}

def Demand.rename (d : Demand P) (s : P → Q) : Demand Q :=
  ⟨s d.input, d.index, s d.result⟩

def Holds (le : T → T → Prop) (xs : List T) (index : Nat) (out : T) : Prop :=
  ∃ h : index < xs.length, le xs[index] out

def Accept (le : T → T → Prop) (args : P → List T) (outs : P → T)
    (d : Demand P) : Prop :=
  Holds le (args d.input) d.index (outs d.result)

theorem opened_iff (d : Demand P) (s : P → Q) (args : Q → List T)
    (outs : Q → T) (le : T → T → Prop) :
    Accept le args outs (d.rename s) ↔ Accept le (args ∘ s) (outs ∘ s) d := Iff.rfl

/-- Two fresh instantiations can require different lengths. -/
theorem independent (ds : List (Demand P)) (le : T → T → Prop) (s t : P → Q)
    (args : Q → List T) (outs : Q → T) :
    (∀ d ∈ ds.map (·.rename s) ++ ds.map (·.rename t), Accept le args outs d) ↔
      (∀ d ∈ ds, Accept le (args ∘ s) (outs ∘ s) d) ∧
      (∀ d ∈ ds, Accept le (args ∘ t) (outs ∘ t) d) := by
  rw [List.forall_mem_append]
  simp [opened_iff]

/-- Each newly allocated product position has its own witness. -/
def Product (le : T → T → Prop) (xs : List T) (index : Nat) (out : T) : Prop :=
  ∃ (h : index < xs.length) (fields : Fin xs.length → T),
    fields ⟨index,h⟩ = out ∧ ∀ i, le xs[i] (fields i)

theorem product_iff (le : T → T → Prop) (refl : ∀ t, le t t)
    (xs : List T) (index : Nat) (out : T) :
    Product le xs index out ↔ Holds le xs index out := by
  constructor
  · rintro ⟨h, fs, rfl, all⟩
    exact ⟨h,all ⟨index,h⟩⟩
  · rintro ⟨h,atIndex⟩
    let key : Fin xs.length := ⟨index,h⟩
    refine ⟨h, fun i => if i = key then out else xs[i], ite_eq_left rfl, fun i => ?_⟩
    dsimp only
    split
    · next eq => subst i; exact atIndex
    · exact refl _

theorem solutions (le : T → T → Prop) (refl : ∀ t, le t t)
    (args : Q → List T) (outs : Q → T) (s : P → Q) (ds : List (Demand P)) (rest : Prop) :
    (rest ∧ ∀ d ∈ ds.map (·.rename s), Product le (args d.input) d.index (outs d.result)) ↔
    (rest ∧ ∀ d ∈ ds, Accept le (args ∘ s) (outs ∘ s) d) := by
  simp [product_iff le refl, Accept, Demand.rename]

namespace Local

/-! §4.7. A local value prefix is checked once before its uses are
instantiated. A still-unapplied formal of that *private* check need
not acquire a width from its uses. All its positions have a common
witness, even if the same index has several distinct upper bounds.

The independence hypothesis on the surrounding constraints matters.
It is false for a captured or supplied argument and for a dictionary
that observes the hidden input type. The result slots stay fixed. -/

private def width : List (Demand P) → Nat
  | [] => 0
  | d :: ds => max (d.index + 1) (width ds)

private theorem within {ds : List (Demand P)} {d : Demand P}
    (mem : d ∈ ds) : d.index < width ds := by
  induction ds with
  | nil => contradiction
  | cons first ds ih =>
    rcases List.mem_cons.mp mem with eq | tail
    · subst d
      exact Nat.lt_of_succ_le (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih tail) (Nat.le_max_right _ _)

def Same (exposed : P → Bool) (ys xs : P → List T) :=
  ∀ p, exposed p = true → ys p = xs p

theorem close_iff (le : T → T → Prop) (bot : T) (least : ∀ t, le bot t)
    (ds : List (Demand P)) (exposed : P → Bool) (args : P → List T) (outs : P → T)
    (rest : (P → List T) → Prop)
    (independent : ∀ ys, Same exposed ys args → (rest ys ↔ rest args)) :
    (∃ ys, Same exposed ys args ∧ rest ys ∧ ∀ d ∈ ds, Accept le ys outs d) ↔
    (rest args ∧ ∀ d ∈ ds.filter (fun d => exposed d.input), Accept le args outs d) := by
  constructor
  · rintro ⟨ys, same, holds, all⟩
    refine ⟨(independent ys same).mp holds, fun d mem => ?_⟩
    obtain ⟨inside, known⟩ := List.mem_filter.mp mem
    simpa only [Accept, same d.input known] using all d inside
  · rintro ⟨holds, all⟩
    let ys := fun p => if exposed p then args p else List.replicate (width ds) bot
    have same : Same exposed ys args := fun _ known => ite_eq_left known
    refine ⟨ys, same, (independent ys same).mpr holds, fun d mem => ?_⟩
    unfold Accept
    by_cases known : exposed d.input = true
    · rw [same d.input known]
      exact all d (List.mem_filter.mpr ⟨mem,known⟩)
    · dsimp only [ys]
      rw [ite_eq_right known]
      exact ⟨by simpa using within mem, by simpa using least (outs d.result)⟩

end Local

namespace Shared

/-! §4.7. Each use has a fresh substitution and a partial map to stored
slots. All openings share one address space for those slots. A slot is
identified by its original binding and its coordinate in that binding.
This describes the substitution, not how the source identifies captures. -/

variable {K : Type}

structure Use (P K Q : Type) where
  ds : List (Demand P)
  key : P → Option K
  localPort : P → Q

def Use.openPort (u : Use P K Q) (shared : K → Q) (p : P) : Q :=
  match u.key p with
  | some k => shared k
  | none => u.localPort p

theorem same (u v : Use P K Q) (shared : K → Q) (i j : P) (k : K)
    (x : u.key i = some k) (y : v.key j = some k) :
    u.openPort shared i = v.openPort shared j := by
  simp [Use.openPort, x, y]

theorem separate (u v : Use P K Q) (shared : K → Q) (fresh : Function.Injective shared)
    (i j : P) (k l : K) (x : u.key i = some k) (y : v.key j = some l) (ne : k ≠ l) :
    u.openPort shared i ≠ v.openPort shared j := by
  simp [Use.openPort, x, y, fresh.ne ne]

def Use.opened (u : Use P K Q) (shared : K → Q) :=
  u.ds.map (·.rename (u.openPort shared))

theorem replay_iff (uses : List (Use P K Q)) (shared : K → Q)
    (le : T → T → Prop) (args : Q → List T) (outs : Q → T) :
    (∀ d ∈ uses.flatMap (·.opened shared), Accept le args outs d) ↔
    ∀ u ∈ uses, ∀ d ∈ u.ds,
      Accept le (args ∘ u.openPort shared) (outs ∘ u.openPort shared) d := by
  induction uses with
  | nil => simp
  | cons first rest ih =>
    rw [List.flatMap_cons, List.forall_mem_append, ih]
    simp [Use.opened, opened_iff]

/-- At module end known widths can be projected together. Unknown
receivers remain obligations. Re-projection does not validate a
receiver just because it is shared. -/
theorem ready_iff (ds : List (Demand Q)) (ready : Q → Bool)
    (le : T → T → Prop) (refl : ∀ t, le t t) (args : Q → List T) (outs : Q → T) :
    (∀ d ∈ ds, Accept le args outs d) ↔
      (∀ d ∈ ds.filter (fun d => ready d.input),
        Product le (args d.input) d.index (outs d.result)) ∧
      (∀ d ∈ ds.filter (fun d => !ready d.input), Accept le args outs d) := by
  constructor
  · exact fun h => ⟨fun d mem => (product_iff le refl _ _ _).mpr
      (h d (List.mem_filter.mp mem).1), fun d mem => h d (List.mem_filter.mp mem).1⟩
  · rintro ⟨solved,pending⟩ d mem
    cases r : ready d.input with
    | true => exact (product_iff le refl _ _ _).mp (solved d (List.mem_filter.mpr ⟨mem,r⟩))
    | false => exact pending d (List.mem_filter.mpr ⟨mem, by simp [r]⟩)

/-- The Rust probe supplies all slots of one weak binding, independent
of the receiver and result chosen by an opening. -/
def check (slots : List (Nat × Nat)) (i k r actualInput actualIndex actualResult : Nat) :=
  decide (slots.lookup i = some actualInput ∧ k = actualIndex ∧
    slots.lookup r = some actualResult)

theorem checked {slots : List (Nat × Nat)} {i k r x y z : Nat}
    (ok : check slots i k r x y z)
    (fallback : Nat → Nat) :
    (Demand.mk i k r).rename (fun p => (slots.lookup p).getD (fallback p)) =
      Demand.mk x y z := by
  obtain ⟨input, ordinal, output⟩ := of_decide_eq_true ok
  simp [Demand.rename, input, ordinal, output]

end Shared

namespace Allocation

/-- Rust walks the known width once. Exactly one port already exists. -/
def atIndex (first index out j : Nat) : Nat :=
  if j = index then out else if j < index then first + j else first + (j - 1)

def plan (width first index out : Nat) : Option (List Nat) :=
  if index < width then some ((List.range width).map (atIndex first index out)) else none

theorem missing_iff (width first index out : Nat) :
    plan width first index out = none ↔ width ≤ index := by
  simp [plan]

theorem fresh (width first index out : Nat) (valid : index < width) (i : Fin width) (h : i.val ≠ index) :
    first ≤ atIndex first index out i ∧ atIndex first index out i < first + (width - 1)
    := by
  unfold atIndex
  rw [ite_eq_right h]
  split <;> omega

theorem independent (first index out : Nat) (old : out < first) :
    Function.Injective (atIndex first index out) := by
  intro i j eq
  unfold atIndex at eq
  split at eq <;> split at eq <;> try split at eq
  all_goals try split at eq
  all_goals omega

def check (width first index out : Nat) (actual : Option (List Nat)) :=
  decide (out < first ∧ plan width first index out = actual)

theorem checked {width first index out : Nat} {actual : List Nat}
    (h : check width first index out (some actual)) :
    index < width ∧ actual.length = width ∧ actual[index]? = some out ∧
      ∀ i : Fin width, i.val ≠ index →
        ∃ j, actual[i.val]? = some j ∧ first ≤ j ∧ j < first + (width - 1) := by
  obtain ⟨_,eq⟩ := of_decide_eq_true h
  unfold plan at eq
  split at eq
  · next valid =>
    cases eq
    refine ⟨valid,by simp, ?_, fun i ne => ⟨_, ?_, fresh width first index out valid i ne⟩⟩
    · simp [valid, atIndex]
    · simp [i.isLt]
  · contradiction

/-- A live graph allocates consecutive fresh ports. Witnesses must leave
*every* previous port intact, including all unrelated constraints. -/
def Realize (le : T → T → Prop) (xs : List T) (before : Nat → T)
    (first : Nat) (ports : List Nat) : Prop :=
  ∃ after : Nat → T, (∀ p, p < first → after p = before p) ∧
    ∀ j : Fin xs.length, ∃ p, ports[j.val]? = some p ∧ le xs[j] (after p)

private def inverse (first index p : Nat) : Nat :=
  if p - first < index then p - first else p - first + 1

private theorem inverse_atIndex (first index out j : Nat) (ne : j ≠ index) :
    inverse first index (atIndex first index out j) = j := by
  unfold inverse atIndex
  rw [ite_eq_right ne]
  split <;> split <;> omega

theorem realizes_iff (le : T → T → Prop) (refl : ∀ t, le t t)
    (xs : List T) (before : Nat → T) (first index out : Nat) (ports : List Nat)
    (ok : check xs.length first index out (some ports)) :
    Realize le xs before first ports ↔ Holds le xs index (before out) := by
  have ⟨valid,_,selected,_⟩ := checked ok
  obtain ⟨old,eq⟩ := of_decide_eq_true ok
  constructor
  · rintro ⟨after,keep,flow⟩
    obtain ⟨p,mem,flows⟩ := flow ⟨index,valid⟩
    have : out = p := Option.some.inj (selected.symm.trans mem)
    subst p
    rw [keep _ old] at flows
    exact ⟨valid,flows⟩
  · rintro ⟨_,flows⟩
    simp only [plan, ite_eq_left valid, Option.some.injEq] at eq
    subst ports
    let after := fun p => if first ≤ p then
        xs[inverse first index p]?.getD (before p) else before p
    refine ⟨after, fun p h => ite_eq_right (Nat.not_le.mpr h), fun j => ?_⟩
    refine ⟨atIndex first index out j, by simp [j.isLt], ?_⟩
    by_cases same : j.val = index
    · subst index
      simpa [after, atIndex, Nat.not_le.mpr old] using flows
    · have lower := (fresh xs.length first index out valid j same).1
      simp only [after, ite_eq_left lower, inverse_atIndex _ _ _ _ same,
        List.getElem?_eq_getElem j.isLt, Option.getD_some]
      exact refl _

/-- The deterministic allocation, including the absent-field case, accepts
exactly the declarative solutions. This is local to one product flow. -/
theorem plan_iff (le : T → T → Prop) (refl : ∀ t, le t t)
    (xs : List T) (before : Nat → T) (first index out : Nat) (old : out < first) :
    (∃ ports, plan xs.length first index out = some ports ∧
      Realize le xs before first ports) ↔ Holds le xs index (before out) := by
  constructor
  · rintro ⟨ports, eq, flow⟩
    exact (realizes_iff le refl xs before first index out ports
      (decide_eq_true ⟨old, eq⟩)).mp flow
  · intro h
    have valid : index < xs.length := h.choose
    let ports := (List.range xs.length).map (atIndex first index out)
    have eq : plan xs.length first index out = some ports := ite_eq_left valid
    exact ⟨ports, eq, (realizes_iff le refl xs before first index out ports
      (decide_eq_true ⟨old, eq⟩)).mpr h⟩

end Allocation

open FieldInference (Layout Slot Fits slot slot_found)
open Directed OperationalTyping InfiniteOperationalCorrespondence
open RecursiveEffects (SchemeEnv)

variable {n width index : Nat} {Key Atom α : Type} {l out : Layout}

theorem found (fit : Fits (List.range width) l) :
    (slot index (List.range width) l).isSome ↔ index < width := by
  rw [slot_found _ _ _ fit, List.mem_range]

/-- After substitution a solved receiver has a known representation.
For a declaration, the source's visibility and field layout still govern
selection. Its hidden type argument vector has no structural positions. -/
inductive Concrete where
  | structural (width : Nat) (fields : Layout) (fit : Fits (List.range width) fields)
  | declared (owner : Nat) (fields : Layout)
  | other

open FieldInference (Decls PositionAccess position position_exact)

def Available (δ : Decls n Key Atom) (access : PositionAccess) (i : Nat) : Concrete → Prop
  | .structural w fields _ => (slot i (List.range w) fields).isSome
  | .declared owner fields => access.positional owner = true ∧ access.visible owner = true ∧
      ∃ names, δ.fields owner = some names ∧ names.Nodup ∧ Fits names fields ∧ i < names.length
  | .other => False

def select (δ : Decls n Key Atom) (access : PositionAccess) (i : Nat) : Concrete → Bool
  | .structural w _ _ => decide (i < w)
  | .declared owner fields => (position δ access owner fields i).isSome
  | .other => false

theorem select_exact (δ : Decls n Key Atom) (access : PositionAccess) (i : Nat) (r : Concrete) :
    select δ access i r ↔ Available δ access i r := by
  cases r with
  | structural w fields fit => exact (decide_eq_true_iff).trans (found fit).symm
  | declared owner fields => exact position_exact δ access owner fields i
  | other => simp [select, Available]

theorem allocation_iff (fit : Fits (List.range width) l) (first result : Nat)
    (old : result < first) :
    (∃ ports, Allocation.check width first index result (some ports)) ↔
      (slot index (List.range width) l).isSome := by
  rw [found fit]
  constructor
  · rintro ⟨_, checked⟩
    exact (Allocation.checked checked).1
  · intro valid
    refine ⟨(List.range width).map (Allocation.atIndex first index result), ?_⟩
    simp [Allocation.check, Allocation.plan, old, valid]

theorem selected (p : Slot (List.range width) l index out) : p.index = index := by
  have eq := p.lookup
  have lt : p.index < width := by simpa using List.getElem?_eq_some_iff.mp eq |>.choose
  rw [List.getElem?_range lt] at eq
  exact Option.some.inj eq

/-- The same element is selected after *every* resume of the receiver. -/
theorem sound [DecidableEq Key] {Γ : List Shape}
    (p : Slot (List.range width) l index out)
    (x : Expr n Key Atom Γ l.shape) (ctx : SchemeEnv Key (Fin n) α)
    (ρ : α → CoreComp n Key) (c : CoreComp n Key)
    (env : Env (Tree n Key Atom) Γ) (depth : Nat)
    (typed : Instance (infer ctx (.last (p.emit x))) ρ c) (inputs : EnvRel ctx ρ env) :
    p.index = index ∧ SafePrefix c depth
      ((eval env x).bind (fun v => .pure (p.read v))) := by
  refine ⟨selected p, ?_⟩
  rw [←p.eval_emit]
  exact UnifiedInference.sound ctx (.last (p.emit x)) ρ c env depth typed inputs

end Yulang.UnifiedInference.PendingTuple
