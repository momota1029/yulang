import Yulang.ConsumerExpansion
import Yulang.ConsumerPlans
import Yulang.PortProjection

/-!
The open receiver slots of the whole recursive component are read from
the negative leaves of its exported arrows. At a member boundary, only
its own input rows are pinned. Another member's input can be an
intermediate vertex, including when the members form a cycle.
-/
namespace Yulang.ReceiverScope

open BoundaryCut (Rows row)
open SchemeRow (Path Edge)
open ConsumerSelection (Endpoint Bypass UniqueTarget)
open ConsumerPlans (Context Attempt)

def split (ports : List BoundaryShape.Port) (members visit slots : List Nat) (fw : Rows)
    (searches : List ConsumerExpansion.Search)
    (entries : List (ConsumerExpansion.Site × Option ConsumerExpansion.Edit)) : Bool :=
  BoundaryShape.checkSlots ports members visit slots &&
  ConsumerExpansion.check fw slots searches entries

def Formal (ports : List BoundaryShape.Port) (members : List Nat) (i : Nat) : Prop :=
  ∃ r ∈ members, ∃ a, BoundaryShape.AtArrow ports r false a ∧ a.2.2 = i

theorem branches {ports members visit slots fw searches entries s e}
    (h : split ports members visit slots fw searches entries = true)
    (mem : (s, some e) ∈ entries) (i : Nat) :
    ([e.shared], some (i,s.mask)) ∈ e.branches ↔
      Path (Edge fw) i s.receiver ∧ (Endpoint fw i ∨ Formal ports members i) := by
  obtain ⟨seen, edits⟩ := Bool.and_eq_true_iff.mp h
  rw [ConsumerExpansion.branches edits mem, BoundaryShape.slots_exact seen]
  rfl

def pin (slots tails : List Nat) (fw : Rows) : Rows :=
  fw.filter fun (i, _) => !(slots.contains i && tails.contains i)

def step (slots tails : List Nat) (fw : Rows) (i j : Nat) : Prop :=
  Edge fw i j ∧ ¬(j ∈ slots ∧ j ∈ tails)

variable {slots tails : List Nat} {fw : Rows} {i j : Nat}

private theorem row_pin (slots tails : List Nat) (fw : Rows) (i : Nat) :
    row (pin slots tails fw) i =
      if slots.contains i && tails.contains i then [] else row fw i := by
  induction fw with
  | nil => simp [pin, row]
  | cons pair xs ih =>
    obtain ⟨k, vs⟩ := pair
    simp only [pin, row] at ih ⊢
    rw [List.filter_cons]
    by_cases eq : k = i
    · subst k
      cases l : slots.contains i && tails.contains i <;>
        simp only [l, Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true,
          ite_false, List.lookup_cons_self] at ih ⊢
      exact ih
    · have skip (ys : Rows) : ((k,vs)::ys).lookup i = ys.lookup i := by
        have neq : (i == k) = false := by simp [Ne.symm eq]
        simp [List.lookup, neq]
      split <;> simp only [skip] <;> exact ih

theorem edge : Edge (pin slots tails fw) i j ↔ step slots tails fw i j := by
  by_cases hit : j ∈ slots ∧ j ∈ tails <;> simp [Edge, row_pin, step, hit]

theorem path : Path (Edge (pin slots tails fw)) i j ↔ Path (step slots tails fw) i j := by
  constructor
  · intro p
    induction p with
    | refl => exact .refl _
    | step e _ ih => exact .step (edge.mp e) ih
  · intro p
    induction p with
    | refl => exact .refl _
    | step e _ ih => exact .step (edge.mpr e) ih

theorem endpoint (outside : i ∉ tails) :
    Endpoint (pin slots tails fw) i ↔ Endpoint fw i := by
  simp [Endpoint, pin, outside]

def Unique (fw : Rows) (slots tails : List Nat) (r t : Nat) : Prop :=
  (Path (step slots tails fw) t r ∧ t ∈ tails) ∧
  (∀ j, Path (step slots tails fw) j r ∧ j ∈ tails → j = t)

def Strict (fw : Rows) (slots tails : List Nat) (r : Nat) : Prop :=
  ∃ i, Path (step slots tails fw) i r ∧ i ∉ tails ∧ Endpoint fw i

theorem strict (r : Nat) : Bypass tails (pin slots tails fw) r ↔ Strict fw slots tails r := by
  constructor
  · rintro ⟨s, found, outside, leaf⟩
    exact ⟨s, path.mp found, outside, (endpoint outside).mp leaf⟩
  · rintro ⟨s, found, outside, leaf⟩
    exact ⟨s, path.mpr found, outside, (endpoint outside).mpr leaf⟩

def check (fw : Rows) (slots : List Nat) (ctx : Context) (attempts : List Attempt) : Bool :=
  ctx.data.forwarded == pin slots ctx.data.tails fw && ConsumerPlans.check ctx attempts

theorem receiver {ctx : Context} {attempts a}
    (h : check fw slots ctx attempts = true) (mem : a ∈ attempts) (site t : Nat) :
    ConsumerPlans.receiver ctx a site = some t ↔
    a.src ∈ ctx.data.tails ∧ Path (Edge ctx.data.rows) a.src site ∧
      ∃ r, (site, r) ∈ ctx.data.calls ∧ Unique fw slots ctx.data.tails r t ∧
        ¬ Strict fw slots ctx.data.tails r := by
  simp only [check, Bool.and_eq_true_iff, beq_iff_eq] at h
  rw [ConsumerPlans.target_iff h.2 mem]
  simp only [ConsumerPlans.Target, h.1, strict, UniqueTarget, ConsumerSelection.Target, path, Unique]

/-- The default value has a private arrow from the pattern. Its result
itself needs an arrow for an application to have a strict alternative.
Do not add any edge at the declaration of the supplied callable. -/
abbrev Arrows := List (Nat × BoundaryShape.Arrow)

def target (arrows : Arrows) (port : Nat) : Option Nat := do
  let (_, result, _) ← arrows.lookup port
  let (_, _, latent) ← arrows.lookup result
  return latent

private def installed (rows forwarded : Rows) : Nat → List Nat → Bool
  | _, [] => true
  | n, i :: more => decide (i < n) &&
    (row rows i).contains n && (row forwarded i).contains n &&
    !(forwarded.map Prod.fst).contains n && (row rows n).isEmpty &&
    installed rows forwarded (n+1) more

def defaults (arrows : Arrows) (thunks : List Nat) (base total : Nat) (rows forwarded : Rows) :
    Bool :=
  let latent := thunks.filterMap (target arrows)
  total == base + latent.length && installed rows forwarded base latent

private theorem installed_at {rows fw i n xs} (ok : installed rows fw n xs = true)
    (mem : i ∈ xs) :
    ∃ k, n ≤ k ∧ k < n + xs.length ∧ Edge rows k i ∧ Edge fw k i ∧ Endpoint fw k ∧
      row rows k = [] := by
  induction xs generalizing n with
  | nil => simp at mem
  | cons x xs ih =>
    simp only [installed, Bool.and_eq_true_iff, List.contains_iff_mem, List.isEmpty_iff] at ok
    rcases List.mem_cons.mp mem with eq | more
    · subst x
      exact ⟨n, Nat.le_refl _, by simp, ok.1.1.1.1.2, ok.1.1.1.2,
        by simpa [Endpoint] using ok.1.1.2, ok.1.2⟩
    · obtain ⟨k, low, high, props⟩ := ih ok.2 more
      exact ⟨k, by omega, by simpa only [List.length_cons, Nat.add_right_comm n 1,
        Nat.add_assoc] using high, props⟩

theorem default_edge {arrows thunks base total rows port}
    (h : defaults arrows thunks base total rows fw = true) (mem : port ∈ thunks)
    (found : target arrows port = some i) :
    ∃ k, base ≤ k ∧ k < total ∧ Edge rows k i ∧ Edge fw k i ∧ Endpoint fw k ∧
      row rows k = [] := by
  simp only [defaults, Bool.and_eq_true_iff, beq_iff_eq] at h
  rw [h.1]
  exact installed_at h.2 (List.mem_filterMap.mpr ⟨port,mem,found⟩)

theorem default_choice {ports members visit searches entries s e arrows thunks base total rows port}
    (h : defaults arrows thunks base total rows fw = true) (mem : port ∈ thunks)
    (found : target arrows port = some i)
    (expanded : split ports members visit slots fw searches entries = true)
    (fork : (s, some e) ∈ entries) (reaches : Path (Edge fw) i s.receiver) :
    ∃ k, base ≤ k ∧ k < total ∧ Endpoint fw k ∧
      ([e.shared], some (k,s.mask)) ∈ e.branches := by
  obtain ⟨k,lo,hi,_,link,leaf,_⟩ := default_edge h mem found
  exact ⟨k, lo, hi, leaf, (branches expanded fork k).mpr ⟨.step link reaches, .inl leaf⟩⟩

theorem default_strict {arrows thunks base total rows port}
    (h : defaults arrows thunks base total rows fw = true) (mem : port ∈ thunks)
    (found : target arrows port = some i)
    (old : ∀ k ∈ tails, k < base) (openPort : i ∉ slots ∨ i ∉ tails)
    (reaches : Path (step slots tails fw) i j) : Strict fw slots tails j := by
  obtain ⟨k,lo,_,_,link,leaf,_⟩ := default_edge h mem found
  exact ⟨k, .step ⟨link, fun m => openPort.elim (· m.1) (· m.2)⟩ reaches,
    fun m => Nat.not_lt_of_ge lo (old _ m), leaf⟩

end Yulang.ReceiverScope
