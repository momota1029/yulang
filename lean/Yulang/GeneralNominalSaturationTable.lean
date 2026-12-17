import Yulang.GeneralNominalSaturationTemplates

/-!
# A finite decreasing table of source requests

The input is a list of occurrences with slots in the original context.
Every matching declaration is considered, with the actual canonical
emission and its output identities. No choice made by the solver is input.
Depth must strictly decrease on each possible child. This is a sufficient
certificate for the unary nominal fragment and not a rejection criterion.
-/
namespace Yulang.GeneralNominalSaturationTable

open GeneralDeclarations GeneralNominalSaturationState GeneralNominalSaturationSteps
open GeneralNominalSaturationInvariants
open GeneralSourceDictionaries (Occurrence)
open GeneralNominalDemandMerging (pointSite)
open GeneralNominalRecursiveCandidates (Context arguments)
open GeneralNominalSaturationTemplates (Pair Unary packet)

structure Entry (c : Context) (roles : Roles.RoleDecls) where
  request : Occurrence roles
  slots : Pair c
  tag : Nat
  depth : Nat

variable {c : Context} {r : Registry} {roles : Roles.RoleDecls}

private def code (q : Occurrence roles) :=
  (q.identity,q.demand.role,List.ofFn q.demand.arguments,
    q.demand.outputs.map (fun o => (o.name,o.target)))

private theorem injective {a b : Occurrence roles} (same : code a = code b) : a = b := by
  rcases a with ⟨i,role,args,outputs,h⟩
  rcases b with ⟨j,other,params,results,h'⟩
  simp only [code,Prod.mk.injEq] at same
  obtain ⟨rfl,rfl,equal,targets⟩ := same
  have sameArgs : args = params := by
    funext x
    have eq := congrArg (fun xs => xs[x.val]?) equal
    simpa [List.getElem?_ofFn] using eq
  have sameOut : outputs = results :=
    congrArg (List.map fun p : Nat × Nat => GeneralSourceState.Output.mk p.1 p.2) targets
      |> fun eq => by simpa [List.map_map,Function.comp_def] using eq
  subst params
  subst results
  rfl

abbrev Table (c : Context) (roles : Roles.RoleDecls) := List (Entry c roles)

def template (checked : Checked r) (e : Entry c r.roles) (d : {d // d ∈ r.declarations}) :
    Packet r.roles := packet (r := r) e.request e.slots d.val (checked.2 d.val d.property)

private def descriptor (e : Entry c roles) : Bool :=
  match c.state.nominals e.slots.input with
  | none => false
  | some d => decide (d.arguments = [.type (e.slots.child,e.slots.child)] ∧ d.declaration.name = e.tag)

private def branch (checked : Checked r) (table : Table c r.roles) (e : Entry c r.roles)
    (d : {d // d ∈ r.declarations}) : Bool :=
  if d.val.role = e.request.demand.role then
    match GeneralNominalInspection.queries c.state c.interpretation d.val with
    | [.nominal name [.variables [binder]]] =>
      if name = e.tag then
        decide (d.val.inputNames = [binder]) &&
          (template checked e d).children.all (fun q =>
            table.any fun child => decide (code child.request = code q ∧ child.depth < e.depth))
      else true
    | _ => false
  else true

/-- Finite inspection of declaration syntax, actual descriptor slots,
and entire emitted requests, including repeated named outputs. -/
def check (checked : Checked r) (root : Occurrence r.roles) (table : Table c r.roles) : Bool :=
  (table.any fun e => decide (code e.request = code root)) &&
  table.all fun e => decide (List.ofFn e.request.demand.arguments = [(e.slots.inputId,e.slots.inputId)]) &&
    descriptor e && r.declarations.attach.all (branch checked table e)

structure Verified (checked : Checked r) (root : Occurrence r.roles) (table : Table c r.roles) : Prop where
  initial : ∃ e ∈ table, e.request = root
  point : ∀ e ∈ table, List.ofFn e.request.demand.arguments = [(e.slots.inputId,e.slots.inputId)]
  recorded : ∀ e ∈ table, e.slots.Matches e.tag
  covers : ∀ e ∈ table, ∀ d : {d // d ∈ r.declarations}, d.val.role = e.request.demand.role →
    ∃ name binder, GeneralNominalInspection.queries c.state c.interpretation d.val =
        [.nominal name [.variables [binder]]] ∧
      (name = e.tag → d.val.inputNames = [binder] ∧
        ∀ q ∈ (template checked e d).children, ∃ next ∈ table, next.request = q ∧ next.depth < e.depth)

variable {checked : Checked r} {root : Occurrence r.roles} {table : Table c r.roles}

theorem verified (accepted : check checked root table = true) : Verified checked root table := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at accepted
  obtain ⟨⟨entry,present,same⟩,all⟩ := accepted
  refine ⟨⟨entry,present,injective same⟩,fun e member => (all e member).1.1,?_,?_⟩
  · intro e member
    have data := (all e member).1.2
    unfold descriptor at data
    split at data
    · contradiction
    · exact ⟨_,by assumption,of_decide_eq_true data⟩
  · intro e member d role
    have selected := (all e member).2 d (List.mem_attach ..)
    unfold branch at selected
    rw [ite_eq_left role] at selected
    split at selected
    · refine ⟨_,_,by assumption,?_⟩
      intro same
      rw [ite_eq_left same] at selected
      simp only [Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at selected
      refine ⟨selected.1,?_⟩
      intro q found
      obtain ⟨child,present,eq,less⟩ := selected.2 q found
      exact ⟨child,present,injective eq,less⟩
    · contradiction

/-- All resolutions of the same entry on a reachable snapshot are
represented by the initial declaration templates. This applies to every
enabled installation, irrespective of the transition schedule. -/
theorem represented (ok : Verified checked root table)
    {s : State r.roles} (path : Reachable r c root s) {p : Packet r.roles}
    (enabled : Installable r s p) {e : Entry c r.roles} (member : e ∈ table)
    (same : p.site = pointSite e.request) :
    (∃ d, ∀ m, Models s m → (p.Holds m ↔ (template checked e d).Holds m)) ∧
    (∀ q ∈ p.children, ∃ child ∈ table, child.request = q ∧ child.depth < e.depth) ∧
    ∀ i ∈ GeneralNominalState.sources p.privateContext.state,
      i ∈ GeneralNominalState.sources s.context.state ∨
        i ∈ GeneralNominalAllocation.reserved c.state r e.request.identity := by
  have growth := GeneralNominalSaturationTemplates.reachable path
  have old := ok.recorded _ member
  obtain ⟨now,new,input,child⟩ := growth.lift _ _ old
  have located := GeneralNominalSaturationTemplates.located now (q := e.request)
    (by rw [input]; exact ok.point _ member)
  rcases p with ⟨reg,ctx,site,d,valid,bounds⟩
  change site = pointSite e.request at same
  subst site
  obtain ⟨hr,hc,_,visible,role,found,prepared,_⟩ := enabled
  change reg = r at hr
  subst reg
  change ctx = s.context at hc
  subst ctx
  have eq : bounds = [(now.input,now.input)] := Option.some.inj (found.symm.trans located)
  subst bounds
  obtain ⟨name,binder,query,whenMatched⟩ := ok.covers e member ⟨d,visible⟩ role
  have queryNow : GeneralNominalInspection.queries s.context.state s.context.interpretation d =
      [.nominal name [.variables [binder]]] := by
    unfold GeneralNominalInspection.queries
    rw [growth.catalog,growth.interpretation]
    exact query
  obtain ⟨other,whereAt,done,_⟩ := prepared.2.2.2
  have eq := Option.some.inj (whereAt.symm.trans located)
  subst other
  have sameName := GeneralNominalSaturationTemplates.exact_name new queryNow done
  subst name
  obtain ⟨names,smaller⟩ := whenMatched rfl
  have head : Unary c d e.tag binder := ⟨query,names⟩
  refine ⟨⟨⟨d,visible⟩,fun m models => GeneralNominalSaturationTemplates.holds
    (r := r) growth old new input child head valid e.request m models.1⟩,?_,?_⟩
  · intro q present
    apply smaller
    change q ∈ (packet (r := r) e.request now d valid).children at present
    rw [GeneralNominalSaturationTemplates.children (r := r) growth old new child head valid] at present
    exact present
  · intro i present
    have support := GeneralNominalSaturationTemplates.sources (r := r) new
      (head.transfer growth) valid e.request i present
    unfold GeneralNominalAllocation.reserved GeneralNominalAllocation.source at support ⊢
    simpa only [growth.seed] using support

end Yulang.GeneralNominalSaturationTable
