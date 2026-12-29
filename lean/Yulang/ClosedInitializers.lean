/-! Private scalar initializers whose operands already have fixed lower
bounds. A captured result is imported at its solved mask. There is no
back edge into the producer and the dummy argument is unused.

A mask is a set of raw tags. An operator carries its already selected
input domain and result. The application to a concrete instruction
requires checking that selection independently. -/
namespace Yulang.ClosedInitializers

abbrev Mask := Fin 5 → Prop
def Fits (a b : Mask) := ∀ t, a t → b t

inductive Expr where
  | source (lower : Mask)
  | unary (operand : Expr) (domain result : Mask)
  | binary (left right : Expr) (domain result : Mask)
  | branch (test yes no : Expr) (boolean : Mask)

/-- Project the interval constraints onto their result, existentially
hiding the private operand slots. -/
def Admits : Expr → Mask → Prop
  | .source lower, out => Fits lower out
  | .unary x domain result, out =>
    ∃ a, Admits x a ∧ Fits a domain ∧ Fits result out
  | .binary l r domain result, out =>
    ∃ a b, Admits l a ∧ Admits r b ∧ Fits a domain ∧ Fits b domain ∧ Fits result out
  | .branch c y n boolean, out =>
    ∃ test a b, Admits c test ∧ Fits test boolean ∧ Admits y a ∧ Admits n b ∧
      Fits a out ∧ Fits b out

/-- Only a successful bottom-up check may replace the original constraints. -/
inductive Closed : Expr → Mask → Prop where
  | source (lower) : Closed (.source lower) lower
  | unary {x a domain result} :
    Closed x a → Fits a domain → Closed (.unary x domain result) result
  | binary {l r a b domain result} :
    Closed l a → Closed r b → Fits a domain → Fits b domain →
    Closed (.binary l r domain result) result
  | branch {c y n test a b boolean} :
    Closed c test → Closed y a → Closed n b → Fits test boolean →
    Closed (.branch c y n boolean) (fun t => a t ∨ b t)

theorem masks {e lower} (ok : Closed e lower) (out : Mask) :
    Admits e out ↔ Fits lower out := by
  induction ok generalizing out with
  | source => exact Iff.rfl
  | @unary _ a _ _ _ ha ix =>
    constructor
    · rintro ⟨_, _, _, h⟩
      exact h
    · intro h
      exact ⟨a, (ix a).mpr (fun _ p => p), ha, h⟩
  | @binary _ _ a b _ _ _ _ ha hb il ir =>
    constructor
    · rintro ⟨_, _, _, _, _, _, h⟩
      exact h
    · intro h
      exact ⟨a, b, (il a).mpr (fun _ p => p), (ir b).mpr (fun _ p => p), ha, hb, h⟩
  | @branch _ _ _ test a b _ _ _ _ hc ic iy ino =>
    constructor
    · rintro ⟨_, x, z, _, _, hy, hn, hx, hz⟩ t (h | h)
      · exact hx t ((iy x).mp hy t h)
      · exact hz t ((ino z).mp hn t h)
    · intro h
      exact ⟨test, a, b, (ic test).mpr (fun _ p => p), hc, (iy a).mpr (fun _ p => p),
        (ino b).mpr (fun _ p => p), fun t p => h t (.inl p), fun t p => h t (.inr p)⟩

/-- The rest of the component may constrain the output arbitrarily. -/
theorem replace {e lower} (ok : Closed e lower) (rest : Mask → Prop) :
    (∃ out, Admits e out ∧ rest out) ↔ (∃ out, Fits lower out ∧ rest out) := by
  constructor
  · rintro ⟨out, h, r⟩
    exact ⟨out, (masks ok out).mp h, r⟩
  · rintro ⟨out, h, r⟩
    exact ⟨out, (masks ok out).mpr h, r⟩

/-- A flat sequence of guarded expressions, all of whose tests and
    results have already been checked. No branch is evaluated here. -/
structure Arm (boolean : Mask) where
  test : Expr
  value : Expr
  input : Mask
  result : Mask
  checked : Closed test input
  output : Closed value result
  fits : Fits input boolean

def select {boolean} (arms : List (Arm boolean)) (fallback : Expr) : Expr :=
  arms.foldr (fun a rest => .branch a.test a.value rest boolean) fallback

def joined {boolean} (arms : List (Arm boolean)) (last : Mask) : Mask :=
  arms.foldr (fun a rest t => a.result t ∨ rest t) last

theorem select_masks {boolean fallback last} (arms : List (Arm boolean))
    (final : Closed fallback last) (out : Mask) :
    Admits (select arms fallback) out ↔ Fits (joined arms last) out := by
  apply masks
  induction arms with
  | nil => exact final
  | cons a _ ih => exact .branch a.checked a.output ih a.fits

/-- A cut between two collections of cells. The index sets may include
    cycles on either side. A transfer across the cut is an inclusion
    into a fresh reader, never an equality with the producer. -/
def Below {ι : Type} (x y : ι → Mask) := ∀ i, Fits (x i) (y i)

def Imports {ι κ : Type} (edge : ι → κ → Prop) (x : ι → Mask) (y : κ → Mask) :=
  ∀ i j, edge i j → Fits (x i) (y j)

/-- A least producer solution and the least reader solution seeded
    with it form the least joint solution. No return flow through a
    dummy parameter is allowed. This applies also to sets of lower
    thresholds in a finite precision chain. -/
theorem compose_least {ι κ : Type} (edge : ι → κ → Prop)
    (producer : (ι → Mask) → Prop) (reader : (κ → Mask) → Prop)
    {x : ι → Mask} {y : κ → Mask}
    (px : producer x) (leastX : ∀ a, producer a → Below x a)
    (ry : reader y) (imports : Imports edge x y)
    (leastY : ∀ b, reader b → Imports edge x b → Below y b) :
    (producer x ∧ reader y ∧ Imports edge x y) ∧
    ∀ a b, producer a → reader b → Imports edge a b → Below x a ∧ Below y b := by
  refine ⟨⟨px, ry, imports⟩, ?_⟩
  intro a b ha hb flows
  have le := leastX a ha
  exact ⟨le, leastY b hb fun i j e t h => flows i j e t (le i t h)⟩

/-- Pushing a reader's upper bound back to a producer cannot reject
    a valid import. It need not be published in an input signature. -/
theorem import_upper {source value limit : Mask} (edge : Fits source value) :
    Fits value limit ↔ Fits value limit ∧ Fits source limit := by
  exact ⟨fun h => ⟨h, fun t ht => h t (edge t ht)⟩, And.left⟩

/-- A private reader whose sole incoming edge is its producer may be
    eliminated, even in a cycle. Its outgoing constraints must be
    preserved on smaller inputs. The condition is deliberately local:
    the producer and all other cells may have arbitrary constraints. -/
theorem private_reader {source : Mask} (use : Mask → Prop)
    (smaller : ∀ a b, Fits a b → use b → use a) :
    (∃ value, Fits source value ∧ use value) ↔ use source := by
  constructor
  · rintro ⟨v, flow, used⟩
    exact smaller _ _ flow used
  · exact fun h => ⟨source, fun _ p => p, h⟩

/-- The upper demand and each transfer to a result are such uses.
    The destinations need not be distinct. -/
theorem transfer_reader {ι : Type} (source limit : Mask) (out : ι → Mask) :
    (∃ value, Fits source value ∧ (Fits value limit ∧ ∀ i, Fits value (out i))) ↔
      (Fits source limit ∧ ∀ i, Fits source (out i)) := by
  apply private_reader (fun v => Fits v limit ∧ ∀ i, Fits v (out i))
  intro a b edge used
  exact ⟨fun t h => used.1 t (edge t h), fun i t h => used.2 i t (edge t h)⟩

/-- In a scalar module a possible tag forces a scalar head. If the
    head pass covers all seeds and follows every transfer, the least
    masks already send nothing from a bottom arm. This includes cycles
    of aliases and module links. -/
theorem heads_cover {ι : Type} (edge : ι → ι → Prop) (seed lower : ι → Mask)
    (scalar : ι → Prop) (starts : ∀ i t, seed i t → scalar i)
    (closed : ∀ i j, edge i j → scalar i → scalar j)
    (least : ∀ x, Below seed x → Imports edge x x → Below lower x)
    (i : ι) (bottom : ¬ scalar i) (out : Mask) : Fits (lower i) out := by
  have cover := least (fun j _ => scalar j) starts
    (fun j k e _ h => closed j k e h)
  exact fun t h => (bottom (cover i t h)).elim

/-- A sequence of alternatives can transfer each result straight to
    the final join. Intermediate joins have no other consumers.
    This holds for fixed masks and for any assignment to open inputs,
    including when the outer join has other incoming constraints. -/
theorem flat_join (arms : List Mask) (last out : Mask) :
    Fits (arms.foldr (fun a b t => a t ∨ b t) last) out ↔
      Fits last out ∧ ∀ a ∈ arms, Fits a out := by
  induction arms with
  | nil => exact ⟨fun h => ⟨h, fun _ h => nomatch h⟩, And.left⟩
  | cons a arms ih =>
    constructor
    · intro h
      obtain ⟨hl, hs⟩ := ih.mp (fun t ht => h t (.inr ht))
      refine ⟨hl, ?_⟩
      intro x hx
      cases hx with
      | head => exact fun t ht => h t (.inl ht)
      | tail _ hx => exact hs x hx
    · rintro ⟨hl, hs⟩ t (ht | ht)
      · exact hs a (.head _) t ht
      · exact ih.mpr ⟨hl, fun x hx => hs x (.tail _ hx)⟩ t ht

end Yulang.ClosedInitializers
