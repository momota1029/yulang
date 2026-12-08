import Goal.Intro
import Goal.Order

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.Apply

/-- Rename a constraint along a polarity-preserving injection. -/
def mapBound {α β : Type} (f : α → β) : Bound α → Bound β
  | .subtype x y => .subtype
      (x.subst (fun _ i => .param (f i))) (y.subst (fun _ i => .param (f i)))
  | .accepts x y => .accepts
      (x.subst (fun _ i => .param (f i))) (y.subst (fun _ i => .param (f i)))

/-- Interpret one constraint using exactly the clauses of the frozen instance
relation. Empty-table acceptance is different from all-table subtyping. -/
abbrev Holds {α : Type} (a : (p : Polarity) → α → Ty Empty p) (b : Bound α) : Prop :=
  match b with
  | .subtype x y => Subtype (x.subst a) (y.subst a)
  | .accepts x y => Accepts CastTable.empty (x.subst a) (y.subst a)

theorem subst_rename {α β : Type} (f : α → β)
    (a : (p : Polarity) → β → Ty Empty p) {p : Polarity} (t : Ty α p) :
    (t.subst (fun _ i => .param (f i))).subst a = t.subst (fun q i => a q (f i)) := by
  simpa only [Ty.subst] using
    (Intro.subst_comp (fun _ i => .param (f i)) a t)

theorem holds_mapBound {α β : Type} (f : α → β)
    (a : (p : Polarity) → β → Ty Empty p) (b : Bound α) :
    Holds a (mapBound f b) ↔ Holds (fun q i => a q (f i)) b := by
  cases b <;> simp [Holds, mapBound, subst_rename]

def leftIndex (m : Nat) {n : Nat} (i : Fin n) : Fin (n + m) := i.castAdd m
def rightIndex (n : Nat) {m : Nat} (i : Fin m) : Fin (n + m) := i.natAdd n

/-- Source application of an actual arrow producer. Freshening is disjoint for
the two children, even when both are uses of one input signature. -/
abbrev packet (fn arg : Scheme) (input : Ty (Fin fn.parameters) .demand)
    (output : Ty (Fin fn.parameters) .producer) : Scheme :=
  let left := leftIndex (n := fn.parameters) arg.parameters
  let right := rightIndex (m := arg.parameters) fn.parameters
  ⟨fn.parameters + arg.parameters,
    .accepts (arg.body.subst (fun _ i => .param (right i)))
        (input.subst (fun _ i => .param (left i))) ::
      fn.bounds.map (mapBound left) ++ arg.bounds.map (mapBound right),
    output.subst (fun _ i => .param (left i))⟩

theorem checked_packet (env : Env) (ef ea : Expr) (fn arg : Scheme)
    (input : Ty (Fin fn.parameters) .demand) (output : Ty (Fin fn.parameters) .producer)
    (fnArrow : fn.body = .arrow input output)
    (fSound : ∀ ty, fn.Instance ty → Typing env ef ty)
    (aSound : ∀ ty, arg.Instance ty → Typing env ea ty)
    (ty : MonoTy) (h : (packet fn arg input output).Instance ty) :
    Typing env (.app ef ea) ty := by
  obtain ⟨assign, compatible, constraints, rfl⟩ := h
  let left := leftIndex (n := fn.parameters) arg.parameters
  let right := rightIndex (m := arg.parameters) fn.parameters
  let L : (p : Polarity) → Fin fn.parameters → Ty Empty p := fun p i => assign p (left i)
  let R : (p : Polarity) → Fin arg.parameters → Ty Empty p := fun p i => assign p (right i)
  have allHolds (b : Bound (Fin (fn.parameters + arg.parameters)))
      (hb : b ∈ (packet fn arg input output).bounds) : Holds assign b := by
    cases b <;> exact constraints _ hb
  have readL (b : Bound (Fin fn.parameters)) (hb : b ∈ fn.bounds) : Holds L b := by
    apply (holds_mapBound left assign b).mp
    apply allHolds
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hb))
  have readR (b : Bound (Fin arg.parameters)) (hb : b ∈ arg.bounds) : Holds R b := by
    apply (holds_mapBound right assign b).mp
    apply allHolds
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem hb))
  have fTyped := fSound (fn.body.subst L)
    ⟨L, fun i => compatible (left i), fun b hb => by cases b <;> exact readL _ hb, rfl⟩
  have aTyped := aSound (arg.body.subst R)
    ⟨R, fun i => compatible (right i), fun b hb => by cases b <;> exact readR _ hb, rfl⟩
  have fit : Accepts CastTable.empty (arg.body.subst R) (input.subst L) := by
    have test := allHolds
      (.accepts (arg.body.subst (fun _ i => .param (right i)))
        (input.subst (fun _ i => .param (left i)))) (List.mem_cons_self)
    change Accepts CastTable.empty (_ : MonoTy) (_ : Demand) at test
    rw [subst_rename right assign arg.body, subst_rename left assign input] at test
    exact test
  rw [fnArrow] at fTyped
  change LocalTyping env.enums (env.locals.map Binding.signature)
    (.app ef ea) ((output.subst (fun _ i => .param (left i))).subst assign)
  rw [subst_rename left assign output]
  exact LocalTyping.app fTyped (LocalTyping.check aTyped fit)

private def joinAssignment {n m : Nat}
    (a : (p : Polarity) → Fin n → Ty Empty p)
    (b : (p : Polarity) → Fin m → Ty Empty p) :
    (p : Polarity) → Fin (n+m) → Ty Empty p :=
  fun p i =>
    if low : i.val < n then a p ⟨i.val, low⟩
    else b p ⟨i.val - n, by have all := i.isLt; omega⟩

private theorem join_left {n m : Nat}
    (a : (p : Polarity) → Fin n → Ty Empty p)
    (b : (p : Polarity) → Fin m → Ty Empty p) :
    (fun p i => joinAssignment a b p (leftIndex m i)) = a := by
  funext p i
  simp [joinAssignment, leftIndex, i.isLt]

private theorem join_right {n m : Nat}
    (a : (p : Polarity) → Fin n → Ty Empty p)
    (b : (p : Polarity) → Fin m → Ty Empty p) :
    (fun p i => joinAssignment a b p (rightIndex n i)) = b := by
  funext p i
  have notSmall : ¬n + i.val < n := by omega
  simp [joinAssignment, rightIndex, notSmall]

/-- Conversely, every pair of child instances whose actual argument fits the
actual function domain lifts to one instance of the packet. This does not
need or impose the default witness used at the executable boundary. -/
theorem combine_instances (fn arg : Scheme)
    (input : Ty (Fin fn.parameters) .demand) (output : Ty (Fin fn.parameters) .producer)
    (fnArrow : fn.body = .arrow input output)
    (dom : Demand) (codom actual : MonoTy)
    (arrowInstance : fn.Instance (.arrow dom codom))
    (argInstance : arg.Instance actual)
    (argFits : Accepts CastTable.empty actual dom) :
    (packet fn arg input output).Instance codom := by
  obtain ⟨L, lCompatible, lHolds, lOut⟩ := arrowInstance
  obtain ⟨R, rCompatible, rHolds, rOut⟩ := argInstance
  rw [fnArrow] at lOut
  change Ty.arrow (input.subst L) (output.subst L) = Ty.arrow dom codom at lOut
  injection lOut with _ inputEq outputEq
  let a := joinAssignment L R
  have leftRead := join_left L R
  have rightRead := join_right L R
  refine ⟨a, ?_, ?_, ?_⟩
  · intro i casts k q test
    by_cases low : i.val < fn.parameters
    · simp [a, joinAssignment, low] at test ⊢
      exact lCompatible ⟨i.val, low⟩ casts k q test
    · simp [a, joinAssignment, low] at test ⊢
      exact rCompatible ⟨i.val - fn.parameters, by have all : i.val < fn.parameters + arg.parameters := i.isLt; omega⟩ casts k q test
  · intro b hb
    have wanted : Holds a b := by
      rcases List.mem_cons.mp hb with first | rest
      · subst b
        change Accepts CastTable.empty (_ : MonoTy) (_ : Demand)
        rw [subst_rename (rightIndex fn.parameters) a arg.body,
          subst_rename (leftIndex arg.parameters) a input, rightRead, leftRead, rOut, inputEq]
        exact argFits
      · rcases List.mem_append.mp rest with l | r
        · obtain ⟨orig, mem, rfl⟩ := List.mem_map.mp l
          apply (holds_mapBound (leftIndex arg.parameters) a orig).mpr
          rw [leftRead]
          cases orig <;> exact lHolds _ mem
        · obtain ⟨orig, mem, rfl⟩ := List.mem_map.mp r
          apply (holds_mapBound (rightIndex fn.parameters) a orig).mpr
          rw [rightRead]
          cases orig <;> exact rHolds _ mem
    cases b <;> exact wanted
  · change (output.subst (fun _ i => .param (leftIndex arg.parameters i))).subst a = codom
    rw [subst_rename (leftIndex arg.parameters) a output, leftRead, outputEq]

/-- This fast witness checker recognizes only immediately verifiable closed
demands. Failure here is NOT a decision that the scheme is uninhabited. -/
def checkDemand (p : MonoTy) (d : Demand) : Bool :=
  match p, d with
  | .never, _ => true
  | _, .any => true
  | .int, .int | .bool, .bool | .unit, .unit => true
  | .nominal i, .nominal j => i == j
  | _, _ => false

private theorem demandAny (p : MonoTy) : Accepts CastTable.empty p .any := by
  intro k q h
  cases k <;> cases q <;> simp_all [Probe.holdsAt, Probe.step]

private theorem equalHeadInt : Accepts CastTable.empty .int .int := by
  intro k q h
  cases k <;> cases q <;> exact h

private theorem equalHeadBool : Accepts CastTable.empty .bool .bool := by
  intro k q h
  cases k <;> cases q <;> exact h

private theorem equalHeadUnit : Accepts CastTable.empty .unit .unit := by
  intro k q h
  cases k <;> cases q <;> exact h

private theorem equalHeadNominal (i : Nat) : Accepts CastTable.empty (.nominal i) (.nominal i) := by
  intro k q h
  cases k <;> cases q <;> exact h

theorem checkDemand_sound (p : MonoTy) (d : Demand)
    (checked : checkDemand p d = true) : Accepts CastTable.empty p d := by
  cases p <;> cases d <;> simp [checkDemand] at checked
  all_goals first
    | exact Order.never_accepts_all_demands _ _
    | exact demandAny _
    | exact equalHeadInt
    | exact equalHeadBool
    | exact equalHeadUnit
    | subst_vars; exact equalHeadNominal _

private def defaultView {n : Nat} : (p : Polarity) → Fin n → Ty Empty p :=
  fun _ _ => .any

private def checkDefaultBound {n : Nat} : Bound (Fin n) → Bool
  | .accepts p d => checkDemand (p.subst defaultView) (d.subst defaultView)
  | .subtype _ _ => false

theorem default_bound_sound {n : Nat} (b : Bound (Fin n))
    (ok : checkDefaultBound b = true) : Holds defaultView b := by
  cases b with
  | subtype => simp [checkDefaultBound] at ok
  | accepts p d => exact checkDemand_sound _ _ ok

/-- A constructive initial model check. The actual instance family remains
the original packet; the all-any assignment is only a witness of nonemptiness. -/
def hasDefault (scheme : Scheme) : Bool := scheme.bounds.all checkDefaultBound

theorem defaultInstance (scheme : Scheme) (ok : hasDefault scheme = true) :
    ∃ ty, scheme.Instance ty := by
  refine ⟨scheme.body.subst defaultView, defaultView, Intro.anyCompatible, ?_, rfl⟩
  intro b hb
  have h := default_bound_sound b ((List.all_eq_true.mp ok) b hb)
  cases b <;> exact h

/-- The executable application fast path returns the whole bound packet
only if its default model check succeeds. A non-arrow outer representation
or a failed default check still leaves work for the general solver. -/
def solve (fn arg : Scheme) : Option Scheme :=
  match fn.body with
  | .arrow input output =>
    let result := packet fn arg input output
    if hasDefault result then some result else none
  | _ => none

theorem solve_sound (env : Env) (ef ea : Expr) (fn arg scheme : Scheme)
    (fSound : ∀ ty, fn.Instance ty → Typing env ef ty)
    (aSound : ∀ ty, arg.Instance ty → Typing env ea ty)
    (hit : solve fn arg = some scheme) :
    (∃ ty, scheme.Instance ty) ∧
      ∀ ty, scheme.Instance ty → Typing env (.app ef ea) ty := by
  unfold solve at hit
  split at hit
  · rename_i input output hArrow
    dsimp only at hit
    split at hit
    · rename_i hDefault
      cases hit
      exact ⟨defaultInstance _ hDefault, checked_packet env ef ea fn arg _ _ hArrow fSound aSound⟩
    · contradiction
  · contradiction

end Yulang.Goal.Apply
