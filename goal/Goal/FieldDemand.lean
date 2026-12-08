import Goal.Records

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.FieldDemand

def wrap {α : Type} (label : Nat) (need : Ty α .demand) : Ty α .demand :=
  .record (.cons label need .nil)

private def Readback (enums : List EnumDecl) (ctx : List Binding) (expr : Expr) :
    {p : Polarity} → Ty Empty p → Prop
  | .producer, out =>
    match expr with
    | .field source label =>
      ∃ base : MonoTy, LocalTyping enums ctx source (.record (.cons label base .nil)) ∧
        Subtype base out
    | _ => True
  | .demand, need =>
    match expr with
    | .field source label => LocalTyping enums ctx source (wrap label need)
    | _ => True

private theorem readback {enums : List EnumDecl} {ctx : List Binding} {e : Expr}
    {p : Polarity} {ty : Ty Empty p} (h : LocalTyping enums ctx e ty) :
    Readback enums ctx e ty := by
  apply LocalTyping.rec (motive_1 := fun scope term {_} typ _ => Readback enums scope term typ)
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True) (t := h)
  all_goals try (intros; exact True.intro)
  case var => intro p; cases p <;> intros <;> exact True.intro
  case letValue => intro p; cases p <;> intros <;> exact True.intro
  case letMono => intro p; cases p <;> intros <;> exact True.intro
  case field =>
    intro p scope source label t direct _
    cases p with
    | producer => exact ⟨t,direct,Order.subtype_refl _⟩
    | demand => exact direct
  case subsume =>
    intro scope term a b prior below ih
    cases term <;> try exact True.intro
    obtain ⟨base,sourceTyped,smaller⟩ := ih
    exact ⟨base,sourceTyped,Order.subtype_trans smaller below⟩
  case check =>
    intro scope term source expected prior fits ih
    cases term <;> try exact True.intro
    case field e label =>
      obtain ⟨base,sourceTyped,below⟩ := ih
      have checked : Accepts CastTable.empty base expected := below CastTable.empty _ fits
      apply LocalTyping.check sourceTyped
      apply (RecordOrder.record_acceptance _ _ _).mpr
      intro key need found
      by_cases same : label = key
      · subst key
        simp [CastExtension.fieldAt] at found
        subst need
        exact ⟨base,by simp [CastExtension.fieldAt],checked⟩
      · simp [CastExtension.fieldAt,same] at found

/-- A field in a negative context can be compiled by pushing its demand onto
the source record. This covers both the direct negative field rule and the
path through a producer, all-cast subsumption, and an empty-cast check. -/
theorem field_demand_iff (enums : List EnumDecl) (ctx : List Binding)
    (source : Expr) (label : Nat) (need : Demand) :
    LocalTyping enums ctx (.field source label) need ↔
      LocalTyping enums ctx source (wrap label need) :=
  ⟨fun typed => readback typed, fun direct => LocalTyping.field direct⟩

def root : Expr → Expr
  | .field source _ => root source
  | other => other

def pull {α : Type} : Expr → Ty α .demand → Ty α .demand
  | .field source label, need => pull source (wrap label need)
  | _, need => need

theorem root_size (e : Expr) : sizeOf (root e) ≤ sizeOf e := by
  cases e <;> try exact Nat.le_refl _
  case field source label =>
    have smaller := root_size source
    change sizeOf (root source) ≤ sizeOf (Expr.field source label)
    simp_wf
    omega
termination_by sizeOf e

theorem pull_subst {α β : Type} (a : (p : Polarity) → α → Ty β p)
    (e : Expr) (d : Ty α .demand) :
    (pull e d).subst a = pull e (d.subst a) := by
  cases e <;> try rfl
  case field source label =>
    exact pull_subst a source (wrap label d)
termination_by structural e

theorem check_root_iff (enums : List EnumDecl) (ctx : List Binding) (e : Expr)
    (required : Demand) :
    LocalTyping enums ctx e required ↔ LocalTyping enums ctx (root e) (pull e required) := by
  cases e <;> try rfl
  case field source label =>
    exact (field_demand_iff enums ctx source label required).trans
      (check_root_iff enums ctx source (wrap label required))
termination_by structural e

theorem check_projection_of_parameter_iff (enums : List EnumDecl) (ctx : List Binding)
    (i label : Nat) (input required : Demand) (found : ctx[i]? = some (.parameter input)) :
    LocalTyping enums ctx (.field (.var i) label) required ↔
      ∀ (casts : CastTable) (depth : Nat) (probe : Probe),
        probe.holdsAt casts depth (wrap label required) → probe.holdsAt casts depth input :=
  (field_demand_iff enums ctx (.var i) label required).trans
    (CastExtension.parameter_check_iff enums ctx i input (wrap label required) found)

end Yulang.Goal.FieldDemand
