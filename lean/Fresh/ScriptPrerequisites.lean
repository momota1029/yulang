import Fresh.ScriptMethodRecursion
import Fresh.IntervalWhereResolve

/-! §6.3. Value and row projections must use the very same evidence.
    Each indirect row reads one slot of a child in the caller's scope.
    No output of the current or a suspended child is a lookup input. -/
namespace Fresh.Effect.ScriptRows.Prerequisites
open Fresh.Interval
open Where (Goal Registry Dictionary)
open Named (Value)

inductive Entry where
  | fixed (ops : List Key)
  | child (premise slot : Nat)

abbrev Slots := Nat → Nat → Option Entry

inductive Reads (s : Slots) : Dictionary → Nat → List Key → Prop where
  | fixed {i ys ds k ops} : s i k = some (.fixed ops) → Reads s (.node i ys ds) k ops
  | child {i ys ds k j l d ops} : s i k = some (.child j l) →
      ds[j]? = some d → Reads s d l ops → Reads s (.node i ys ds) k ops

def project (s : Slots) : Nat → Dictionary → Nat → Option (List Key)
  | 0, _, _ => none
  | fuel+1, .node i _ ds, k => match s i k with
    | none => none
    | some (.fixed ops) => some ops
    | some (.child j l) => ds[j]?.bind fun d => project s fuel d l

variable {r : Registry} {g : Goal} {d : Dictionary} {s : Slots} {k : Nat}
  {ops : List Key} {i : Nat} {ys : Where.Bindings} {ds : List Dictionary}

/-- A premise narrows the search even when a different role is required. -/
theorem descend (ok : r.Valid) (parent : r.Derives g (.node i ys ds))
    {j : Nat} (atJ : ds[j]? = some d) : ∃ b, b.mass < g.mass ∧ r.Derives b d := by
  cases parent with
  | @intro _ _ σ _ _ selected hit len children _ =>
    let goals := (r.rule i).children σ
    obtain ⟨hj,eq⟩ := List.getElem?_eq_some_iff.mp atJ
    have small : j < goals.length := len.symm ▸ hj
    have hj' : j < (goals.zip ds).length := by rw [List.length_zip]; exact Nat.lt_min.mpr ⟨small,hj⟩
    have mem := List.getElem_mem (l := goals.zip ds) hj'
    rw [List.getElem_zip,eq] at mem
    exact ⟨goals[j], Registry.Edge.decreases ok
      ⟨i,σ,selected,hit,List.getElem_mem small⟩,children _ mem⟩

theorem project_exact (ok : r.Valid) (der : r.Derives g d) {fuel : Nat}
    (enough : g.mass < fuel) : project s fuel d k = some ops ↔ Reads s d k ops := by
  induction fuel generalizing g d k with
  | zero => contradiction
  | succ fuel ih =>
    cases d with
    | node i ys ds =>
      rw [project]
      constructor
      · intro h
        split at h
        · contradiction
        · cases h
          exact .fixed (by assumption)
        · rename_i j l leg
          obtain ⟨d,atJ,p⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨b,lt,sub⟩ := descend ok der atJ
          exact .child leg atJ ((ih sub (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ enough))).mp p)
      · rintro h
        cases h with
        | fixed leg => rw [leg]
        | child leg atJ proof =>
          obtain ⟨b,lt,sub⟩ := descend ok der atJ
          simp only [leg,atJ,Option.bind_some]
          exact (ih sub (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ enough))).mpr proof

/-- First resolve every premise and check all value equations. Only then
    project the value and operation list together. -/
def query (r : Registry) (s : Slots) (g : Goal) (v k : Nat) : Option (Value × List Key) := do
  let evidence ← r.resolve g
  return (← evidence.answer v, ← project s (g.mass + 1) evidence k)

theorem query_exact {x : Value} {v : Nat} :
    query r s g v k = some (x,ops) ↔
    r.Valid ∧ ∃ e, r.Derives g e ∧ e.answer v = some x ∧ Reads s e k ops := by
  unfold query
  simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq,
    Registry.resolve_exact]
  constructor
  · rintro ⟨e,⟨ok,der⟩,y,val,z,row,rfl,rfl⟩
    exact ⟨ok,e,der,val,(project_exact ok der (Nat.lt_succ_self _)).mp row⟩
  · rintro ⟨ok,e,der,val,row⟩
    exact ⟨e,⟨ok,der⟩,_,val,_,(project_exact ok der (Nat.lt_succ_self _)).mpr row,rfl,rfl⟩

theorem query_unique (ok : r.Valid) {e : Dictionary} {x y : Value} {v : Nat}
    {other : List Key} (a : r.Derives g d) (b : r.Derives g e)
    (dx : d.answer v = some x) (ey : e.answer v = some y)
    (left : Reads s d k ops) (right : Reads s e k other) : d = e ∧ x = y ∧ ops = other := by
  have eq := Registry.unique ok a b
  have h := (query_exact.mpr ⟨ok,d,a,dx,left⟩).symm.trans
    (query_exact.mpr ⟨ok,e,b,ey,right⟩)
  exact ⟨eq,Prod.mk.inj (Option.some.inj h)⟩

/-- A method delegating its only application to a premise may reuse
    the child's value and row together. Other required dictionaries must
    still exist, even when their methods do not run. -/
theorem delegate (ok : r.Valid) (parent : r.Derives g (.node i ys ds))
    {j u v l : Nat} {x : Value} (atJ : ds[j]? = some d)
    (value : (r.rule i).outputs.lookup v = some (.var (.child j u)))
    (slot : s i k = some (.child j l)) (answer : d.answer u = some x)
    (row : Reads s d l ops) :
    query r s g v k = some (x,ops) ∧
    ∃ b, b.mass < g.mass ∧ r.resolve b = some d ∧ query r s b u l = some (x,ops) := by
  obtain ⟨b,lt,sub⟩ := descend ok parent atJ
  refine ⟨query_exact.mpr ⟨ok,_,parent,?_,.child slot atJ row⟩,b,lt,
    (r.resolve_exact ..).mpr ⟨ok,sub⟩,query_exact.mpr ⟨ok,d,sub,answer,row⟩⟩
  cases parent with
  | intro _ _ _ _ prod =>
    rw [Dictionary.answer,Impl.produce_exact prod,Impl.lookup_map,value]
    simp [Universal.subst,Impl.assignment,atJ,answer]

/-- A shallow handler on a resolved dictionary call. The body contract
    may be smaller than the projected upper bound. A resumption receives
    the full original row. Only matched requests of the body are removed. -/
theorem handle {n v : Nat} {x : Value} {A B C : Type}
    {sig : MethodRecursion.Signatures n A B} {code : MethodRecursion.Bodies n A B}
    (found : query r s g v k = some (x,ops)) (checked : MethodRecursion.Checked sig code)
    (member : Dictionary → Nat) (arg : A) (depth : Nat)
    (Q : C → Prop) (typed : B → Value → Prop)
    (admitted : ∀ e, r.Derives g e → e.answer v = some x → Reads s e k ops →
      (sig (member e)).input arg ∧
      (∀ z, (sig (member e)).result z → typed z x) ∧
      (∀ o, (sig (member e)).row o → MethodBody.offers ops o))
    (target : Mark n) (pat : Pattern) (values arms : Row n)
    (value : Option B → Trace n C) (arm : Nat → (Nat → Trace n (Option B)) → Trace n C)
    (ret : ∀ z, (∀ y, z = some y → typed y x) → (value z).Fits values Q)
    (op : ∀ a cont, pat.matchesPayload a = true →
      (∀ b, Trace.Fits (MethodBody.offers ops) (fun z => ∀ y, z = some y → typed y x) (cont b)) →
      (arm a cont).Fits arms Q) :
    ∃ e, r.resolve g = some e ∧
      ((MethodRecursion.run code depth (member e) arg).handle target pat.matchesPayload value arm).Fits
        (join (residual (MethodBody.offers ops) target pat) (join values arms)) Q := by
  obtain ⟨ok,e,der,answer,row⟩ := query_exact.mp found
  obtain ⟨input,result,sub⟩ := admitted e der answer row
  refine ⟨e,(r.resolve_exact _ _).mpr ⟨ok,der⟩,?_⟩
  apply Trace.Fits.handle_bound _ target pat value arm ret op
  apply (MethodRecursion.sound checked depth _ _ input).mono sub
  rintro _ h y rfl
  exact result _ h

end Fresh.Effect.ScriptRows.Prerequisites
