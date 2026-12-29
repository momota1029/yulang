import Yulang.DeclaredReads
import Yulang.SequenceSources

/-!
# Invariant declarations behind empty columns (§4b.1, §6.5)

A declaration constrains all future items of a shared sequence. Tests on
its current contents, such as observing only nil, cannot establish that
constraint. We work with sets of first-order values and aligned positive
paths, including a payload of a fixed nominal constructor. A shared view
is represented by both directions of inclusion.

The finite graph and the alignment of paths on its edges are inputs. This
does not prove the extraction of that graph, representation of packets,
coverage of a match, or totality of an index operation.
-/

namespace Yulang.StoredDeclarations
open CaseValues SequenceSources

variable {F : Type}

/-- In a fixed first-order component, inclusion is preserved in both
directions. Reflection uses witnesses even for never-observed values. -/
theorem step_iff (s : DeclaredReads.Step) (a b : Ty F) :
    Ty.Le (s.source a) (s.source b) ↔ Ty.Le a b := by
  constructor
  · intro le x hx
    exact s.sound b _ _ (le _ (s.fill_source a x hx)) (s.fill_read x)
  · intro le x
    cases s with
    | first | last | element | field =>
      cases x <;> simp only [DeclaredReads.Step.source, Ty.pair, Ty.required, Ty.list] <;>
        first | exact id | grind [Ty.Le]
    | present =>
      rintro (hx | ⟨y, hy, ha⟩)
      · exact .inl hx
      · exact .inr ⟨y, hy, le y ha⟩

inductive Frame where
  | field (s : DeclaredReads.Step)
  | payload (owner ctor : Nat)

def wrap : List Frame → Ty F → Ty F
  | [], a => a
  | .field s :: ps, a => s.source (wrap ps a)
  | .payload owner ctor :: ps, a => Ty.nominal owner ctor (wrap ps a)

theorem wrap_iff (ps : List Frame) (a b : Ty F) :
    Ty.Le (wrap ps a) (wrap ps b) ↔ Ty.Le a b := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | field s => exact (step_iff s _ _).trans ih
    | payload owner ctor =>
      change Ty.Le (Ty.nominal owner ctor _) (Ty.nominal owner ctor _) ↔ _
      rw [← ih]
      constructor
      · exact fun le x hx => (le (.nominal owner ctor x) ⟨rfl, rfl, hx⟩).2.2
      · intro le x hx
        cases x <;> simp only [Ty.nominal] at * <;> try contradiction
        exact ⟨hx.1, hx.2.1, le _ hx.2.2⟩

/-- The same all-absent contents satisfy both annotations, but using
the whole first declaration at the second type tests the payload too. -/
theorem absent (ps : List Frame) (a b : Ty F) :
    let column := fun t => Ty.list (OptionInputs.opt (wrap ps t))
    let sample : Value F := .list [OptionInputs.nilValue]
    column a sample ∧ column b sample ∧ (Ty.Le (column a) (column b) ↔ Ty.Le a b) := by
  have empty : ∀ t : Ty F, Ty.list (OptionInputs.opt t) (.list [OptionInputs.nilValue]) := by
    intro t x hx
    exact Or.inl (List.mem_singleton.mp hx)
  exact ⟨empty _, empty _, wrap_iff (.field (.element 0) :: .field .present :: ps) a b⟩

/-- The aligned paths may differ from one edge to the next. -/
abbrev Paths := Nat → Nat → List Frame

def Model (paths : Paths) (edges : List Edge) (types : Nat → Ty F) :=
  ∀ i j, (i, j) ∈ edges →
    Ty.Le (wrap (paths i j) (types i)) (wrap (paths i j) (types j))

def Required (paths : Paths) (edges : List Edge) (roots : List Nat) (j : Nat) : Prop :=
  ∀ (F : Type) (types : Nat → Ty F) (decl : Ty F), Model paths edges types →
    (∀ i ∈ roots, Ty.Le decl (types i)) → Ty.Le decl (types j)

theorem carry {paths : Paths} {edges : List Edge} {roots : List Nat} {j : Nat}
    {types : Nat → Ty F} {decl : Ty F} (path : Reached edges roots j)
    (ok : Model paths edges types) (seed : ∀ i ∈ roots, Ty.Le decl (types i)) :
    Ty.Le decl (types j) := by
  induction path with
  | start h => exact seed _ h
  | step h edge ih =>
    have le := (wrap_iff _ _ _).mp (ok _ _ edge)
    exact fun x hx => le x (ih x hx)

/-- Outside the reachable set, interpreting the declaration as all
values and each untouched slot as empty gives a countermodel. -/
theorem required_iff (paths : Paths) (edges : List Edge) (roots : List Nat) (j : Nat) :
    Required paths edges roots j ↔ Reached edges roots j := by
  constructor
  · intro forced
    let t : Nat → Ty Empty := fun i _ => Reached edges roots i
    have ok : Model paths edges t := by
      intro i k e
      exact (wrap_iff _ _ _).mpr fun _ h => Reached.step h e
    exact forced Empty t Ty.any ok (fun _ h _ _ => Reached.start h) (.record []) trivial
  · exact fun path _ _ _ ok seed => carry path ok seed

/-- The conditions at two views of a common invariant item must agree
at the corresponding leaf. -/
theorem invariant {paths : Paths} {edges : List Edge} {i j : Nat}
    {types : Nat → Ty F} (ok : Model paths edges types)
    (fwd : Reached edges [i] j) (back : Reached edges [j] i) :
    types i = types j := by
  have le : Ty.Le (types i) (types j) :=
    carry fwd ok (by simp [Ty.Le])
  have ge : Ty.Le (types j) (types i) :=
    carry back ok (by simp [Ty.Le])
  funext v
  exact propext ⟨le v, ge v⟩

theorem conflict {paths : Paths} {edges : List Edge} {i j a b : Nat}
    {types : Nat → Ty F} {row row' : Variants.Merged.Row Nat (Ty F)}
    (ok : Model paths edges types) (fwd : Reached edges [i] j)
    (left : types i = Ty.nominals a row) (right : types j = Ty.nominals b row')
    (live : ∃ x, types i x) : a = b := by
  obtain ⟨x, hx⟩ := live
  have hy : types j x := carry (decl := types i) fwd ok (by simp [Ty.Le]) _ hx
  rw [left] at hx
  rw [right] at hy
  cases x <;> simp only [Ty.nominals] at * <;> try contradiction
  exact hx.1.symm.trans hy.1

/-- A report checks membership, not visitation order or multiplicity. -/
def check (edges : List Edge) (roots marked : List Nat) : Bool :=
  match scan edges (roots.length + edges.length) roots [] with
  | none => false
  | some out => (out.all fun i => marked.contains i) && (marked.all fun i => out.contains i)

theorem check_iff (paths : Paths) (edges : List Edge) (roots marked : List Nat) :
    check edges roots marked = true ↔ ∀ i, i ∈ marked ↔ Required paths edges roots i := by
  obtain ⟨out, done, reach⟩ := SequenceSources.complete edges roots
  simp only [check, done, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, required_iff,
    ← reach]
  exact ⟨fun h i => ⟨h.2 i, h.1 i⟩, fun h => ⟨fun i => (h i).mpr, fun i => (h i).mp⟩⟩

end Yulang.StoredDeclarations
