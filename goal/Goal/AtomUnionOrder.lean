import Goal.AtomOrderExact

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.AtomUnionOrder

open AtomOrderExact

inductive AtomTree where
  | bottom
  | atom (head : Head)
  | fork (left right : AtomTree)

def AtomTree.ty : AtomTree → MonoTy
  | .bottom => .never
  | .atom h => AtomOrderExact.atom .producer h
  | .fork l r => .union l.ty r.ty

def AtomTree.heads : AtomTree → List Head
  | .bottom => []
  | .atom h => [h]
  | .fork l r => l.heads++r.heads

def read : {p : Polarity} → Ty Empty p → Option AtomTree
  | _,.never => some .bottom
  | _,.int => some (.atom .int)
  | _,.bool => some (.atom .bool)
  | _,.unit => some (.atom .unit)
  | _,.nominal f => some (.atom (.nominal f))
  | _,.union l r => do
    let a ← read l
    let b ← read r
    some (.fork a b)
  | _,_ => none
termination_by structural _ t => t

theorem read_exact (t : MonoTy) (out : AtomTree) (selected : read t = some out) : t = out.ty := by
  cases t with
  | param i => exact nomatch i
  | union l r =>
    cases lhs : read l <;> cases rhs : read r <;> simp [read,lhs,rhs] at selected
    subst out
    change Ty.union l r = Ty.union _ _
    rw [read_exact l _ lhs,read_exact r _ rhs]
  | _ => simp [read] at selected <;> subst out <;> rfl
termination_by sizeOf t
decreasing_by
  all_goals simp_wf; subst_vars; simp +arith

private def same : Head → Head → Bool
  | .int,.int | .bool,.bool | .unit,.unit => true
  | .nominal a,.nominal b => a == b
  | _,_ => false

private theorem same_exact (a b : Head) : same a b = true ↔ a=b := by
  cases a <;> cases b <;> simp [same]

def inHeads (heads : List Head) (desired : Head) : Bool := heads.any (same desired)

private theorem member_exact (heads : List Head) (desired : Head) : inHeads heads desired = true ↔ desired∈heads := by
  simp [inHeads,List.any_eq_true,same_exact]

def check {p : Polarity} (source : Ty Empty p) (hs : List Head) : Bool :=
  match source with
  | .never => true
  | .union l r => check l hs && check r hs
  | .int => inHeads hs .int
  | .bool => inHeads hs .bool
  | .unit => inHeads hs .unit
  | .nominal j => inHeads hs (.nominal j)
  | _ => false
termination_by structural source

theorem atom_member_subtype (tree : AtomTree) (h : Head) (meets : h∈tree.heads) :
    Subtype (atom .producer h) tree.ty := by
  intro table needed pass
  induction tree with
  | bottom => simp [AtomTree.heads] at meets
  | atom actual =>
    have head : h=actual := List.mem_singleton.mp meets
    subst actual
    exact pass
  | fork left right lIH rIH =>
    have split := (Order.accepts_union_iff table left.ty right.ty needed).mp pass
    rcases List.mem_append.mp meets with earlier | later
    · exact lIH earlier split.1
    · exact rIH later split.2

private def castFrom (heads : List Head) : CastTable := fun source _ => source∈heads

private theorem atomic_cast_accepts (heads : List Head) (source target : Head) (allow : source ∈ heads) :
    Accepts (castFrom heads) (atom .producer source) (atom .demand target) := by
  intro k q must
  cases source <;> cases target <;> cases k <;> cases q <;>
    simp_all [atom,Probe.holdsAt,Probe.step,CastTable.empty,castFrom]

theorem tree_accepts_at_cast (tree : AtomTree) (heads : List Head) (h : Head)
    (included : ∀ x ∈ tree.heads, x∈heads) :
    Accepts (castFrom heads) tree.ty (atom .demand h) := by
  induction tree with
  | bottom => exact Order.never_accepts_all_demands _ _
  | atom x => exact atomic_cast_accepts heads x h (included x List.mem_cons_self)
  | fork l r lIH rIH =>
    apply (Order.accepts_union_iff _ _ _ _).mpr
    exact ⟨lIH (fun x m => included x (List.mem_append_left _ m)),
      rIH (fun x m => included x (List.mem_append_right _ m))⟩

private def distinguishing : Head → Head
  | .int => .bool
  | _ => .int

theorem atom_subtype_member (tree : AtomTree) (h : Head)
    (low : Subtype (atom .producer h) tree.ty) : h∈tree.heads := by
  have available := tree_accepts_at_cast tree tree.heads (distinguishing h) (fun _ n => n)
  have looks := low (castFrom tree.heads) _ available 0 _ (observes_itself (distinguishing h))
  cases h <;> simpa [distinguishing,atom,observes,Probe.holdsAt,Probe.step,castFrom] using looks

/-- Arbitrary closed producers are compared against the finite union of
rigid heads and bottom with a finite palette test. The necessity direction
chooses a separating cast table, rather than using only empty-table tests. -/
theorem check_exact (source : MonoTy) (target : AtomTree) :
    check source target.heads = true ↔ Subtype source target.ty := by
  cases source with
  | param i => exact nomatch i
  | never => exact ⟨fun _ => Order.never_is_bottom _,fun _ => rfl⟩
  | union l r =>
    rw [check,Bool.and_eq_true,check_exact l target,check_exact r target,Order.union_is_join]
  | int => exact (member_exact _ .int).trans ⟨atom_member_subtype target .int,atom_subtype_member target .int⟩
  | bool => exact (member_exact _ .bool).trans ⟨atom_member_subtype target .bool,atom_subtype_member target .bool⟩
  | unit => exact (member_exact _ .unit).trans ⟨atom_member_subtype target .unit,atom_subtype_member target .unit⟩
  | nominal k =>
    exact (member_exact _ (.nominal k)).trans
      ⟨atom_member_subtype target (.nominal k),atom_subtype_member target (.nominal k)⟩
  | _ =>
    refine ⟨fun h => by contradiction,?_⟩
    intro low
    have available := tree_accepts_at_cast target target.heads .int (fun _ n => n)
    have looks := low (castFrom target.heads) _ available 0 _ (observes_itself .int)
    exact False.elim looks
termination_by sizeOf source
decreasing_by
  all_goals simp_wf; rename_i eq; cases eq; simp +arith

end Yulang.Goal.AtomUnionOrder
