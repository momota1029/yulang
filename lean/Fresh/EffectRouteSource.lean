import Fresh.EffectRouteFlow

/-! Elaboration for the executable iteration arms. An open diagram
    remains useful for linking. Only a fully linked diagram can be
    evaluated solely by the ordinary Source interpreter. -/
namespace Fresh.Effect.Route.Flow
open Interval
open Interval.Scc.Constrained (after lt_after)
variable {h : Nat} {Γ : List Shape} {a : Shape}

abbrev Script (h : Nat) := Flow h Nat Source

def count {Γ a} : Script h Γ a → Nat
  | .done _ => 0
  | .invoke _ _ x => 1 + x.count
  | .install _ x => x.count
  | .branch _ _ x y => x.count + y.count

def names {Γ a} : Script h Γ a → List Nat
  | .done e => e.typeNames
  | .invoke _ f x => f.typeNames ++ x.names
  | .install _ x => x.names
  | .branch _ e x y => e.typeNames ++ x.names ++ y.names

def old (x : Script h Γ a) (i : Payload.Inputs) :=
  x.names ++ (StateProblem.mk ⟨[],[]⟩ i.base i.reserved).names

def start (x : Script h Γ a) (i) := after (x.old i)

def locals (x : Script h Γ a) (i) := List.range' (x.start i) x.count

def config (x : Script h Γ a) (i : Payload.Inputs) :=
  { i with reserved := x.locals i ++ x.names ++ i.reserved }

private theorem range_unique (j k : Nat) : (List.range' j k).Nodup := by
  induction k generalizing j with
  | zero => exact .nil
  | succ k ih =>
    exact List.nodup_cons.mpr
      ⟨fun mem => Nat.lt_irrefl j (List.mem_range'_1.mp mem).1,ih _⟩

theorem distinct (x : Script h Γ a) (i) : (x.locals i).Nodup :=
  range_unique _ _

theorem fresh (x : Script h Γ a) (i) {j k} (m : j ∈ x.old i) (n : k ∈ x.locals i) :
    j < k := Nat.lt_of_lt_of_le (lt_after m) (List.mem_range'_1.mp n).1

theorem split_names (l r : Script h Γ a) (j) :
    List.range' j (l.count + r.count) =
      List.range' j l.count ++ List.range' (j + l.count) r.count := by
  simp

def link {Γ a} : Script h Γ a → Stack h Nat → Nat → Option (Source Γ a)
  | .done e, _, _ => some e
  | .invoke o f x, s, j => do
    let (g,t) ← pick o s
    return .bind (Twice.response f (.var j) g.arm) (← x.link t (j+1))
  | .install f x, s, j => x.link (f :: s) j
  | .branch test e l r, s, j => do
    return .branch test e (← l.link s j) (← r.link s (j + l.count))

/-- A declarative linking derivation uses the innermost visible
    handler, with separate continuation stacks on each branch. -/
inductive Expands : {Γ : List Shape} → {a : Shape} →
    Script h Γ a → Stack h Nat → Nat → Source Γ a → Prop where
  | done : Expands (.done e) s j e
  | invoke (first : First o s g t) (next : Expands x t (j+1) e) :
      Expands (.invoke o f x) s j (.bind (Twice.response f (.var j) g.arm) e)
  | install (inside : Expands x (f :: s) j e) : Expands (.install f x) s j e
  | branch (yes : Expands l s j p) (no : Expands r s (j + l.count) q) :
      Expands (.branch test e l r) s j (.branch test e p q)

theorem link_exact (x : Script h Γ a) (s j e) :
    x.link s j = some e ↔ Expands x s j e := by
  constructor
  · induction x generalizing s j with
    | done =>
      intro ok
      cases ok
      exact .done
    | install f _ ih => exact fun ok => .install (ih _ _ _ ok)
    | invoke o f x ih =>
      intro ok
      obtain ⟨⟨g,t⟩,hit,m⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨u,next,eq⟩ := Option.bind_eq_some_iff.mp m
      cases eq
      exact .invoke ((pick_exact ..).mp hit) (ih _ _ _ next)
    | branch test v l r hl hr =>
      intro ok
      obtain ⟨p,left,m⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨q,right,eq⟩ := Option.bind_eq_some_iff.mp m
      cases eq
      exact .branch (hl _ _ _ left) (hr _ _ _ right)
  · intro deriv
    induction deriv with
    | done => rfl
    | install _ ih => exact ih
    | invoke first _ ih => simp [link,(pick_exact ..).mpr first,ih]
    | branch _ _ l r => simp [link,l,r]

theorem ready (x : Script h Γ a) (s j) :
    (x.link s j).isSome = true ↔ (x.route s).residual = [] := by
  induction x generalizing s j with
  | done => exact iff_of_true rfl rfl
  | install f _ ih => exact ih (f :: s) _
  | invoke o _ x ih =>
    rw [link,route]
    cases pick o s with
    | none => simp [Diagram.residual]
    | some p =>
      obtain ⟨g,t⟩ := p
      cases eq : x.link t (j+1) <;>
        simp [Diagram.residual,← ih t (j+1),eq]
  | branch _ e l r hl hr =>
    rw [link,route,Diagram.residual,List.append_eq_nil_iff,← hl s j,← hr s (j + l.count)]
    cases l.link s j <;> cases r.link s (j + l.count) <;> simp

end Fresh.Effect.Route.Flow
