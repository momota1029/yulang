import Fresh.IntervalRoleResult

/-!
After nominal discovery has stalled, inspect only the lowest pending
components. Reuse the terminal dot judgment, with the receiver projected
to slot zero. No role implementation is needed at this point.
-/
namespace Fresh.Interval.Scc.Constrained
open Method (Member Block)
open Online (key)

structure Guard where
  dot : Dot
  action : Action
  start : Nat
  deriving Repr

def Guard.stop (r : Guard) := r.start + width r.action

def Layout : Nat → List Guard → Prop
  | _, [] => True
  | n, r :: rs => r.start = n ∧ Layout r.stop rs

def cursor (n : Nat) (rs : List Guard) :=
  rs.foldl (fun j r => j + width r.action) n

def Guard.bound (r : Guard) (i : Nat) : Center.System :=
  match r.action with
  | .role _ b => if r.dot.site.caller = i then [.le (b.lower r.dot.receiver r.start) (.var i)] else []
  | _ => []

structure Selection where
  plan : Plan := []
  guards : List Guard := []
  deriving Repr

def Selection.fresh (s : Selection) (g : Group) := cursor (firstSlot g) s.guards

def Selection.raw (s : Selection) (g : Group) :=
  Online.stage { g with bounds := fun i => g.bounds i ++ s.guards.flatMap (·.bound i) } s.plan

/-- Equal role inputs determine equal named outputs. Method-local
    parameters remain distinct. Use one orientation for each pair. -/
def Guard.links (r t : Guard) : Center.System :=
  match r.action, t.action with
  | .role i a, .role j b =>
    if i = j ∧ r.dot.receiver = t.dot.receiver ∧ r.start < t.start then
      (a.outputs.eraseDups.filter fun k => decide (k ∈ b.outputs)).map fun k =>
        .same (Result.assocSlot r.start k) (Result.assocSlot t.start k)
    else []
  | _,_ => []

def owned (rs : List Guard) (i : Nat) := rs.filter fun r => decide (r.dot.site.caller = i)

def active (rs : List Guard) (ids : List Nat) :=
  rs.filter fun r => decide (r.dot.site.caller ∈ ids)

def links (rs : List Guard) (ids : List Nat) (i : Nat) : Center.System :=
  (owned rs i).flatMap fun r => (active rs ids).flatMap r.links

def Selection.bounds (s : Selection) (g : Group) (i : Nat) :=
  (s.raw g).bounds i ++ links s.guards ((s.raw g).members i) i

def Selection.program (s : Selection) (g : Group) :=
  Online.stage {g with bounds := s.bounds g} s.plan

def Fallback (p : Program) (todo : List Dot) (ms : List Member) (sc : Scopes)
    (d : Dot) (act : Action) :=
  ∃ a, p.Ready todo a ∧
    (p.probe todo a d ms).NoMember (key d) ∧
    (p.probe todo a d ms).Selected (key d) (sc d.site.caller) act

def defer (p : Program) (todo : List Dot) (ms : List Member) (sc : Scopes)
    (a : Cache) (d : Dot) : Option Action :=
  let b := p.probe todo a d ms
  if (b.possible b.discover (key d)).isEmpty then b.select (key d) (sc d.site.caller)
  else none

variable {p : Program} {todo ds : List Dot} {a : Cache} {ms : List Member} {sc : Scopes}

theorem defer_exact (ok : p.Closed) (ready : p.Ready todo a) (d act) :
    defer p todo ms sc a d = some act ↔ Fallback p todo ms sc d act := by
  unfold defer
  dsimp only
  have splitIf {α} (c : Bool) (x : Option α) (y : α) :
      (if c then x else none) = some y ↔ c = true ∧ x = some y := by cases c <;> simp
  rw [splitIf,Block.no_member,Block.select_exact]
  constructor
  · exact fun h => ⟨_,ready,h⟩
  · rintro ⟨b,h,fb⟩
    have eq : p.probe todo a d ms = p.probe todo b d ms := by
      simp only [Program.probe,Program.receiver,ready.same_view ok h]
    rw [eq]; exact fb

def collect (f : Dot → Option Action) : Nat → List Dot → Option (List Guard)
  | _, [] => some []
  | n, d :: rest => (f d).bind fun act =>
    (collect f (n + width act) rest).bind fun rs => some (⟨d,act,n⟩ :: rs)

def Deferred (p : Program) (todo : List Dot) (ms : List Member) (sc : Scopes)
    (n : Nat) (ds : List Dot) (rs : List Guard) :=
  rs.map Guard.dot = ds ∧ (∀ r ∈ rs, Fallback p todo ms sc r.dot r.action) ∧ Layout n rs

theorem collect_exact (ok : p.Closed) (ready : p.Ready todo a) (n ds rs) :
    collect (defer p todo ms sc a) n ds = some rs ↔ Deferred p todo ms sc n ds rs := by
  induction ds generalizing n rs with
  | nil => cases rs <;> simp [collect,Deferred,Layout]
  | cons d ds ih =>
    simp only [collect,Option.bind_eq_some_iff,Option.some.injEq,
      defer_exact ok ready,ih,Deferred]
    constructor
    · rintro ⟨act,h,rest,⟨eq,all,layout⟩,rfl⟩
      simp only [List.map_cons,eq,List.forall_mem_cons,Layout]
      exact ⟨trivial,⟨h,all⟩,trivial,layout⟩
    · rintro ⟨eq,h,layout⟩
      cases rs with
      | nil => contradiction
      | cons r rs =>
        obtain ⟨rfl,tail⟩ := List.cons.inj eq
        obtain ⟨rfl,placed⟩ := layout
        exact ⟨_,h _ List.mem_cons_self,rs,
          ⟨tail,(fun _ m => h _ (List.mem_cons_of_mem _ m)),placed⟩,rfl⟩

theorem Fallback.fixed {d act} (h : Fallback p todo ms sc d act) :
    match act with
    | .member _ => False
    | .role i b => Qualified.Only ((sc d.site.caller).roles d.site.key) i ∧
        b = (sc d.site.caller).result i d.site.key
    | .field k => (sc d.site.caller).roles d.site.key = [] ∧ k = d.site.key := by
  obtain ⟨_,_,no,chosen⟩ := h
  cases act with
  | member m => exact no m chosen.1
  | role => exact chosen.2
  | field => exact ⟨chosen.2.1,chosen.2.2.2⟩

end Fresh.Interval.Scc.Constrained
