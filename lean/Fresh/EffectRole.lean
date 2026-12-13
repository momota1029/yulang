import Fresh.EffectReplyTyping

/-! Unary role calls interleaved with shallow handlers. An implementation
    head is ground. The one named output is checked only after selection.
    Names, visible implementations and the map from points to input heads
    are parameters. In particular this does not enumerate the base types. -/
namespace Fresh.Effect.Branch.Method.Mixed
open Yulang.Methods
variable {n : Nat}

structure Instance (n : Nat) where
  output : Nat
  body : Reply n

structure Catalog (n : Nat) where
  head : Point → Nat
  visible : Nat → Nat → List Nat
  output : Nat → Nat
  lookup : Nat → Nat → Option (Reply n)

def single (xs : List Nat) : Option Nat :=
  match select xs with
  | .unique x => some x
  | _ => none

theorem single_exact (xs x) : single xs = some x ↔ Unique xs x := by
  rw [← select_unique_iff]
  unfold single
  cases select xs <;> simp

namespace Catalog
variable (w : Catalog n)

/-- The use-site list includes every equally applicable implementation.
    Neither a method body nor a named output participates in the key. -/
def find (d : Domain) (r name : Nat) : Option (Instance n) := do
  let input ← single (d.map w.head)
  let impl ← single (w.visible r input)
  return ⟨w.output impl,← w.lookup impl name⟩

def Matches (d : Domain) (r name : Nat) (i : Instance n) : Prop :=
  ∃ a k, Unique (d.map w.head) a ∧ Unique (w.visible r a) k ∧
    w.output k = i.output ∧ w.lookup k name = some i.body

theorem find_exact (d r name i) : w.find d r name = some i ↔ w.Matches d r name i := by
  simp only [find,Matches,Option.bind_eq_bind,Option.bind_eq_some_iff,single_exact,pure,Option.some.injEq]
  constructor
  · rintro ⟨a,h,k,u,b,hit,rfl⟩
    exact ⟨a,k,h,u,rfl,hit⟩
  · rintro ⟨a,k,h,u,eq,hit⟩
    exact ⟨a,h,k,u,_,hit,by rw [eq]⟩

theorem ambiguous {d r name a} (input : Unique (d.map w.head) a)
    (many : Ambiguous (w.visible r a)) : w.find d r name = none := by
  simp only [find,Option.bind_eq_bind,(single_exact ..).mpr input,Option.bind_some]
  rw [show single (w.visible r a) = none by
    rw [single,(select_ambiguous_iff ..).mpr many]]
  rfl

/-- Distinct methods of one role share the associated output even
    when the same input domain is represented differently. -/
theorem agrees {d e r name other i j}
    (same : ∀ a, a ∈ d.map w.head ↔ a ∈ e.map w.head)
    (l : w.Matches d r name i) (h : w.Matches e r other j) : i.output = j.output := by
  obtain ⟨a,k,u,v,p⟩ := l
  obtain ⟨b,m,s,t,q⟩ := h
  obtain rfl := u.2 b ((same b).mpr s.1)
  obtain rfl := v.2 m t.1
  exact p.1.symm.trans q.1

end Catalog

inductive Pick (n : Nat) where
  | act (h : Body n)
  | role (i : Instance n)

def pick (c : Scope n) (w : Catalog n) (s : Summary n) : Option (Pick n) :=
  match c.resolve s with
  | .unique (.effect _ decl) => (c.bodies decl).map Pick.act
  | .unique (.role r name) => (w.find s.vals r name).map Pick.role
  | _ => none

def Selected (c : Scope n) (w : Catalog n) (s : Summary n) (k : Pick n) : Prop :=
  ∃ t, (c.site s.vals).Answers (fun j => ∃ op, raw op ∈ s.row ∧ op.parent = j)
    (.unique t) ∧ match t, k with
    | .effect _ decl, .act h => c.bodies decl = some h
    | .role r name, .role i => w.Matches s.vals r name i
    | _, _ => False

theorem pick_exact (c : Scope n) (w : Catalog n) (s k) :
    pick c w s = some k ↔ Selected c w s k := by
  simp only [Selected,← Dot.Site.resolve_exact _ _ (Block.visible_exact s.row)]
  unfold pick Scope.resolve
  cases (c.site s.vals).resolve (Block.visible s.row) with
  | unique t => cases t <;> cases k <;> simp [Catalog.find_exact]
  | _ => simp

theorem no_fallback {c : Scope n} {w : Catalog n} {s r name}
    (win : c.resolve s = .unique (.role r name))
    (missing : w.find s.vals r name = none) : pick c w s = none := by
  simp [pick,win,missing]

namespace Pick

def wrap (x : Term n) : Pick n → Term n
  | .act h => h.wrap x
  | .role i => .bind x (i.body.lower id)

/-- Ordinary value methods are pure in this fragment. Their operand
    still has a row. An act method may discharge part of that row. -/
def infer (w : Catalog n) (s : Summary n) : Pick n → Option (Summary n)
  | .act h => h.rules.infer {} s
  | .role i => do
    let v ← (i.body.lower id).infer {vars := [s.vals]}
    if v.row.isEmpty && v.vals.all (fun p => w.head p == i.output)
    then some (s.keep v) else none

def Typing (w : Catalog n) (s : Summary n) : Pick n → Summary n → Prop
  | .act h, t => h.rules.Typing {} s t
  | .role i, t => ∃ v, Reply.Typing {vars := [s.vals]} i.body v ∧ v.row = [] ∧
      (∀ p ∈ v.vals, w.head p = i.output) ∧ s.keep v = t

theorem exact (w : Catalog n) (s k t) : infer w s k = some t ↔ Typing w s k t := by
  cases k with
  | act => exact Handler.exact ..
  | role i =>
    simp [infer,Typing,Option.bind_eq_some_iff,Reply.exact,and_assoc]

theorem forward {w : Catalog n} {i : Instance n} {s t}
    (typed : Typing w s (.role i) t) :
    t.row = s.row ∧ ∀ p ∈ t.vals, w.head p = i.output := by
  obtain ⟨v,_,pure,all,rfl⟩ := typed
  exact ⟨by simp [Summary.keep,pure],all⟩

theorem continuation (x : Term n) (i : Instance n) (σ) :
    (wrap x (.role i)).run σ = (x.run σ).bind fun
      | none => .ret none
      | some v => Reply.run (σ.put v) i.body := by
  change (x.run σ).bind _ = _
  apply congrArg (Trace.bind _)
  funext v
  cases v with
  | none => rfl
  | some v => exact Reply.evaluation i.body (ρ := id) (fun _ => rfl) rfl

theorem expansion {w : Catalog n} {x : Term n} {s k t}
    (hx : x.Typing {} s) (hk : Typing w s k t) : (wrap x k).Typing {} t := by
  cases k with
  | act h => exact ⟨_,hx,hk⟩
  | role i =>
    obtain ⟨v,body,_,_,rfl⟩ := hk
    exact ⟨_,_,hx,(Reply.typing i.body (ρ := id) (fun _ => rfl) rfl _).mpr body,rfl⟩

open Fresh.Interval.UnionFlow.Action in
theorem size (x : Term n) (i : Instance n) :
    instructions (Machine.emit (wrap x (.role i))) ≤
      1 + instructions (Machine.emit x) + 3 * i.body.nodes := by
  have h := Reply.size i.body id
  simp only [emitted_nodes,wrap,nodes] at h ⊢
  omega

end Pick

inductive Chain (n : Nat) where
  | start (x : Term n)
  | dot (e : Chain n) (c : Scope n)
  | explicit (e : Chain n) (h : Body n)

namespace Chain

def lower (w : Catalog n) : Chain n → Option (Plan n)
  | .start x => (x.infer {}).map (Plan.mk x)
  | .dot e c => do
    let p ← lower w e
    let k ← pick c w p.summary
    let s ← k.infer w p.summary
    return ⟨k.wrap p.expanded,s⟩
  | .explicit e h => do
    let p ← lower w e
    let s ← h.rules.infer {} p.summary
    return ⟨h.wrap p.expanded,s⟩

def Typing (w : Catalog n) : Chain n → Plan n → Prop
  | .start x, p => p.expanded = x ∧ x.Typing {} p.summary
  | .dot e c, p => ∃ q k, Typing w e q ∧ Selected c w q.summary k ∧
      k.Typing w q.summary p.summary ∧ p.expanded = k.wrap q.expanded
  | .explicit e h, p => ∃ q, Typing w e q ∧ h.rules.Typing {} q.summary p.summary ∧
      p.expanded = h.wrap q.expanded

theorem exact (w : Catalog n) (e p) : lower w e = some p ↔ Typing w e p := by
  induction e generalizing p with
  | start x =>
    cases p
    simp [lower,Typing,← Term.exact,Option.map_eq_some_iff,eq_comm]
    exact and_comm
  | dot e c ih =>
    simp only [lower,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,
      Option.some.injEq,ih,pick_exact,Pick.exact,Typing]
    constructor
    · rintro ⟨q,ty,k,hit,s,ok,rfl⟩
      exact ⟨q,k,ty,hit,ok,rfl⟩
    · rintro ⟨q,k,ty,hit,ok,eq⟩
      exact ⟨q,ty,k,hit,_,ok,by rw [← eq]⟩
  | explicit e h ih =>
    simp only [lower,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,
      Option.some.injEq,ih,Handler.exact,Typing]
    constructor
    · rintro ⟨q,ty,s,ok,rfl⟩
      exact ⟨q,ty,ok,rfl⟩
    · rintro ⟨q,ty,ok,eq⟩
      exact ⟨q,ty,_,ok,by rw [← eq]⟩

theorem expansion {w : Catalog n} {e p} (ty : Typing w e p) :
    p.expanded.Typing {} p.summary := by
  induction e generalizing p with
  | start x => rw [ty.1]; exact ty.2
  | dot e c ih =>
    obtain ⟨q,k,inner,_,ok,eq⟩ := ty
    rw [eq]
    exact Pick.expansion (ih inner) ok
  | explicit e h ih =>
    obtain ⟨q,inner,ok,eq⟩ := ty
    rw [eq]
    exact ⟨_,ih inner,ok⟩

open Fresh.Interval.UnionFlow (Action)

def compile (w : Catalog n) (e : Chain n) (fuel : Nat) : Option Action :=
  match h : lower w e with
  | none => none
  | some p =>
    if Action.boundary p.summary then
      some (Action.checked fuel p (expansion ((exact ..).mp h)))
    else none

theorem compile_exact (w : Catalog n) (e fuel) :
    (compile w e fuel).isSome = true ↔
      ∃ p, Typing w e p ∧ Action.Closed p.summary := by
  simp only [← exact,← Action.boundary_exact]
  unfold compile
  split <;> rename_i h <;> simp [h]

theorem end_to_end {w : Catalog n} {e fuel a} (ok : compile w e fuel = some a) :
    ∃ p, Typing w e p ∧ Action.Closed p.summary ∧
      a.infer = some (Action.mask p.summary) ∧
      a.emit = some ⟨n,Machine.emit p.expanded,fuel⟩ ∧
      a.eval.Safe (fun k => Action.mask p.summary k = true) ∧
      ∃ budget v, point v ∈ p.summary.vals ∧
        p.expanded.run {} = .ret (some v) ∧
        Machine.Seg.run budget (Machine.Seg.start (Machine.emit p.expanded)) =
          some (.ret (some v)) := by
  unfold compile at ok
  split at ok
  · contradiction
  next p h =>
    split at ok
    · rename_i closed
      cases ok
      have ty := (exact ..).mp h
      have can := (Action.boundary_exact ..).mp closed
      let a := Action.checked fuel p (expansion ty)
      have adm : a.Admits (fun _ => True) := by
        exact ⟨p,⟨rfl,expansion ty⟩,can.1,fun x m => (can.2 x m).imp fun _ eq => ⟨eq,trivial⟩⟩
      have inferred : a.infer = some (Action.mask p.summary) := by
        simp [Action.infer,a,Action.checked,closed]
      refine ⟨p,ty,can,inferred,rfl,?_,?_⟩
      · simpa only [Action.out,inferred,Option.getD_some,and_true] using Action.safe adm
      · obtain ⟨q,v,_,budget,t,r,_,_,run⟩ := Action.reaches
          (x := .action p.expanded) (budget := fuel) adm
        have eq : p = q := Option.some.inj
          (((Method.Source.exact ..).mpr (show (Method.Source.action p.expanded).Typing p from
            ⟨rfl,expansion ty⟩)).symm.trans ((Method.Source.exact ..).mpr t))
        subst q
        have safe := p.expanded.closed ((Term.exact ..).mpr (expansion ty))
        rw [r] at safe
        obtain ⟨_,eq,mem⟩ := safe
        cases eq
        exact ⟨budget,v,mem,r,run⟩
    · contradiction

end Chain
end Fresh.Effect.Branch.Method.Mixed
