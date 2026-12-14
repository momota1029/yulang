import Fresh.ScriptFoldCheck
import Fresh.ScriptStateRows

/-! §6.3. An arithmetic method is a demand on a common argument.
    At a public boundary only its reachable parameters survive. An
    associated result (Div.out) has its own source, independent of the
    operands. Use an arbitrary interpretation, without a finite list
    of primitive types or an implicit integer default. -/
namespace Fresh.Effect.ScriptRows.Arithmetic
open Components
variable {V : Type} {n : Nat}

structure Report where
  edges : Components.Graph
  seeds : List Nat
  /-- An entry for each demanded carrier and each visible result. -/
  views : List (Nat × List Nat)

namespace Report
variable (r : Report) (ρ : Nat → V → Prop)

def check := r.views.all fun (i,xs) =>
  (xs.all fun x => decide (x ∈ r.seeds ∧ i ∈ reachable r.edges x)) &&
  (r.seeds.all fun x => decide (i ∈ reachable r.edges x → x ∈ xs))

def Model (m : Nat → V → Prop) :=
  Fold.Report.ClosedEdges r.edges m ∧ ∀ x ∈ r.seeds, ∀ v, ρ x v → m x v

def least (i : Nat) (v : V) := ∃ x ∈ r.seeds, Components.Path r.edges x i ∧ ρ x v

theorem closed : r.Model ρ (r.least ρ) := by
  constructor
  · rintro a b e v ⟨x,m,p,h⟩
    exact ⟨x,m,p.next e,h⟩
  · exact fun x m v h => ⟨x,m,.refl,h⟩

theorem minimal {m : Nat → V → Prop} (h : r.Model ρ m) {i v} (mem : r.least ρ i v) :
    m i v := by
  obtain ⟨x,mx,p,hx⟩ := mem
  exact Fold.Report.send h.1 p (h.2 x mx v hx)

def opened (xs : List Nat) (v : V) := ∃ x ∈ xs, ρ x v

theorem projection (ok : r.check = true) {i xs} (atPort : (i,xs) ∈ r.views) (v : V) :
    opened ρ xs v ↔ r.least ρ i v := by
  have hit := List.all_eq_true.mp ok (i,xs) atPort
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,reach_exact] at hit
  constructor
  · rintro ⟨x,m,h⟩
    exact ⟨x,(hit.1 x m).1,(hit.1 x m).2,h⟩
  · rintro ⟨x,m,p,h⟩
    exact ⟨x,hit.2 x m p,h⟩

/-- Check a candidate implementation's input domain and any uses of
    its outputs at once. Existence of the candidate is not assumed. -/
theorem principal (ok : r.check = true) (accepts : Nat → V → Prop) :
    (∃ m, r.Model ρ m ∧ ∀ p ∈ r.views, ∀ v, m p.1 v → accepts p.1 v) ↔
      ∀ p ∈ r.views, ∀ v, opened ρ p.2 v → accepts p.1 v := by
  constructor
  · rintro ⟨m,model,upper⟩ p mem v hv
    exact upper p mem v (r.minimal ρ model ((r.projection ρ ok mem v).mp hv))
  · intro h
    exact ⟨_,r.closed ρ,fun p mem v hv => h p mem v ((r.projection ρ ok mem v).mpr hv)⟩

end Report

/-- Two shallow resumes evaluate left to right. Both sites are kept,
    even when they share a dictionary. No claim of purity for k. -/
def combine (op : V → V → V) (k : Nat → Trace n V) (a b : Nat) :=
  (k a).bind fun x => (k b).bind fun y => .ret (op x y)

theorem combine_checked (r : Report) (ok : r.check = true) (ρ : Nat → V → Prop)
    (i : Nat) (xs : List Nat) (view : (i,xs) ∈ r.views)
    (op : V → V → V) (domain : V → Prop)
    (fits : ∀ x, Report.opened ρ xs x → domain x)
    (preserves : ∀ x y, domain x → domain y → domain (op x y))
    (k : Nat → Trace n V) (q : Row n) (a b : Nat)
    (raw : ∀ v, (k v).Fits q (r.least ρ i)) :
    (combine op k a b).Fits q domain := by
  have shot (v) : (k v).Fits q domain :=
    (raw v).mono (fun _ => id) (fun x h => fits x ((r.projection ρ ok view x).mpr h))
  have seq {x : Trace n V} {f : V → Trace n V} (first : x.Fits q domain)
      (next : ∀ u, domain u → (f u).Fits q domain) : (x.bind f).Fits q domain :=
    (first.bind next).mono (fun _ h => h.elim id id) (fun _ => id)
  exact seq (shot a) fun x hx => seq (shot b) fun y hy => preserves x y hx hy

open CollectorCheck

/-- A catch with one operation arm combining two bare resumes and an
    identity return arm. Both the role and result must expose exactly
    the parameter of the handled action. -/
structure Two where
  values : Report
  rows : StateRows.Report
  arg : Nat
  carrier : Nat
  result : Nat
  target : Pair
  left : Nat
  right : Nat

namespace Two
variable (h : Two)

def check :=
  h.values.check && h.rows.check && h.rows.excluded.isEmpty &&
  decide (h.values.seeds = [h.arg]) &&
  decide (h.values.views = [(h.carrier,[h.arg]),(h.result,[h.arg])])

def interpret (op : V → V → V) (t : Trace n V) :=
  Collect.moveMarks release <|
    (Collect.moveMarks (admit h.rows.mask) t).handle (raw (key h.target)) (fun _ => true)
      .ret (fun _ k => combine op k h.left h.right)

theorem execution (ok : h.check = true) (ρ : Nat → V → Prop)
    (op : V → V → V) (preserves : ∀ x y, ρ h.arg x → ρ h.arg y → ρ h.arg (op x y))
    (q : Row n) (t : Trace n V) (typed : t.Fits q (ρ h.arg)) :
    (h.interpret op t).Fits (h.rows.forced h.rows.result q)
      (h.values.least ρ h.result) := by
  simp only [check,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨checked,rows⟩,bare⟩,_⟩,views⟩ := ok
  have carrier : (h.carrier,[h.arg]) ∈ h.values.views := by simp [views]
  have result : (h.result,[h.arg]) ∈ h.values.views := by simp [views]
  have same (x : V) : Report.opened ρ [h.arg] x ↔ ρ h.arg x := by simp [Report.opened]
  have input : (Collect.moveMarks (admit h.rows.mask) t).Fits
      (StateRows.within h.rows q) (ρ h.arg) := by
    induction t with
    | ret => exact typed
    | ask e _ _ ih => exact ⟨⟨e,typed.1,rfl⟩,fun a => ih a (typed.2 a)⟩
  have arm (u : Trace (n+1) V) (hu : u.Fits (StateRows.within h.rows q) (ρ h.arg)) :
      (u.handle (raw (key h.target)) (fun _ => true) .ret
        (fun _ k => combine op k h.left h.right)).Fits (StateRows.within h.rows q) (ρ h.arg) := by
    induction u with
    | ret => exact hu
    | ask e _ k ih =>
      rw [Trace.handle]
      split
      · exact combine_checked h.values checked ρ _ _ carrier op _ (fun x => (same x).mp)
          preserves k _ _ _ fun a => (hu.2 a).mono (fun _ => id) fun x hx =>
            (h.values.projection ρ checked carrier x).mp ((same x).mpr hx)
      · exact ⟨hu.1,fun a => ih a (hu.2 a)⟩
  have out (u : Trace (n+1) V) (hu : u.Fits (StateRows.within h.rows q) (ρ h.arg)) :
      (Collect.moveMarks release u).Fits (h.rows.projected q) (h.values.least ρ h.result) := by
    induction u with
    | ret x => exact (h.values.projection ρ checked result x).mp ((same x).mpr hu)
    | ask e _ _ ih =>
      obtain ⟨y,hy,rfl⟩ := hu.1
      exact ⟨.inl ⟨by rwa [release_admit],by simp [bare]⟩,fun a => ih a (hu.2 a)⟩
  rw [h.rows.exact rows]
  exact out _ (arm _ input)

end Two
end Fresh.Effect.ScriptRows.Arithmetic
