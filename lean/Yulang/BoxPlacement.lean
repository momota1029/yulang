/-! Placement after resolving backward references. A shared child can occur at
many offsets. The specification translates all marks in each child, whereas
the worklist keeps only an origin and a reference to the child. -/
namespace Yulang.BoxPlacement

/-- The maxima of one pair determine its two edges. Every left cell
ends at the same offset and every right cell fits before the next pair. -/
theorem alignment_pair (start left gap right a b : Nat) (ha : a ≤ left) (hb : b ≤ right) :
    (start + (left - a)) + a = start + left ∧
    (start + left + gap) + b + 2000 ≤ start + (left + gap + right) + 2000 := by
  omega

structure Offset where
  x : Int
  y : Int

def shift (p q : Offset) : Offset := ⟨p.x + q.x, p.y + q.y⟩

variable {α : Type}

inductive Box (α : Type) where
  | mark (item : α)
  | pair (l : Box α) (a : Offset) (r : Box α) (b : Offset)

def move (p : Offset) (m : Offset × α) := (shift p m.1, m.2)

def flatten : Box α → List (Offset × α)
  | .mark m => [(⟨0,0⟩, m)]
  | .pair l a r b => (flatten l).map (move a) ++ (flatten r).map (move b)

def pending : List (Offset × Box α) → List (Offset × α)
  | [] => []
  | (p,t) :: rest => (flatten t).map (move p) ++ pending rest

private theorem compose (p q : Offset) :
    (move (α := α) p) ∘ move q = move (shift p q) := by
  funext m
  simp [Function.comp, move, shift, Int.add_assoc]

/-- Expanding one pair preserves the entire remaining sequence, including
the order of overlapping marks and the positions of later siblings. -/
theorem expand (rest : List (Offset × Box α)) (p a b : Offset) (l r : Box α) :
    pending ((p, .pair l a r b) :: rest) =
    pending ((shift p a,l) :: (shift p b,r) :: rest) := by
  simp [pending, flatten, List.map_append, List.map_map, compose, List.append_assoc]

def marks (t : Box α) := (flatten t).length

def weight (stack : List (Offset × Box α)) :=
  (stack.map (fun e => 2 * marks e.2 - 1)).sum

private theorem pos (t : Box α) : 0 < marks t := by
  induction t with
  | mark => simp [marks, flatten]
  | pair l a r b ih _ => simp [marks, flatten] at *; omega

/-- The actual LIFO order, with the left child at the head. -/
def visit (stack : List (Offset × Box α)) : List (Offset × α) :=
  match stack with
  | [] => []
  | (p,.mark m) :: rest => (p,m) :: visit rest
  | (p,.pair l a r b) :: rest => visit ((shift p a,l) :: (shift p b,r) :: rest)
termination_by weight stack
decreasing_by
  · simp [weight, marks, flatten]
  · have hl := pos l
    have hr := pos r
    simp [weight, marks, flatten] at *
    omega

theorem visit_eq (stack : List (Offset × Box α)) : visit stack = pending stack := by
  induction stack using visit.induct with
  | case1 => simp [visit, pending]
  | case2 p m rest ih => simp [visit, pending, flatten, move, shift, ih]
  | case3 p l a r b rest ih => rw [visit, ih, expand]

end Yulang.BoxPlacement

namespace Yulang.BoxPlacement

/-- All distances are in thousandths of the surrounding em. Positive y is down.
The exponent's baseline must clear both the math baseline and the top of the base. -/
def raiseBy (shiftUp bottomMin dropMax baseUp exponentDown : Int) : Int :=
  max shiftUp (max (bottomMin + exponentDown) (baseUp - dropMax))

theorem exponent_clearance (shiftUp bottomMin dropMax baseUp exponentDown : Int) :
    let r := raiseBy shiftUp bottomMin dropMax baseUp exponentDown
    shiftUp ≤ r ∧ exponentDown - r ≤ -bottomMin ∧ baseUp - r ≤ dropMax ∧
    ∀ y, shiftUp ≤ y → exponentDown - y ≤ -bottomMin → baseUp - y ≤ dropMax → r ≤ y := by
  dsimp only [raiseBy]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals omega

/-- Reserving a 70/30 strut on each row preserves the requested gap
between the ink boxes, including when only one side exceeds its reserve. -/
theorem display_strut (height depth rise gap : Nat) :
    let above := (height * 700 + 500) / 1000
    let below := height - above
    let step := max below depth + gap + max above rise
    height + gap ≤ step ∧ depth + gap + rise ≤ step ∧
    (depth ≤ below ∧ rise ≤ above → step = height + gap) := by
  omega

/-- In a stack without a rule, split only the missing clearance.
The second baseline receives any indivisible extra unit. -/
theorem stack_clearance (rise drop upperDepth lowerHeight gap : Nat) :
    let extra := upperDepth + lowerHeight + gap - (rise + drop)
    let above := rise + extra / 2
    let below := drop + extra - extra / 2
    upperDepth + lowerHeight + gap ≤ above + below ∧
    rise ≤ above ∧ drop ≤ below ∧
    above + below = max (rise + drop) (upperDepth + lowerHeight + gap) := by
  dsimp
  omega

/-- Align the top of a radical glyph with the upper edge of the bar.
The selected glyph must cover the radicand including its depth. -/
theorem radical_clearance (up down gap rule glyphUp glyphDown : Int)
    (fits : up + down + gap + rule ≤ glyphUp + glyphDown) :
    let y := glyphUp - (up + gap + rule)
    y - glyphUp + rule = -up - gap ∧ down ≤ y + glyphDown := by
  omega

end Yulang.BoxPlacement

namespace Yulang.BoxPlacement

/-- Distance from the first baseline to the last. Each pair lists the depth
above a gap and the ascent below it. No gap crosses a page boundary. -/
def span (leading gap : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (d,a) :: rest => max leading (d + gap + a) + span leading gap rest

inductive Fits (leading gap : Nat) : List (Nat × Nat) → Nat → Prop where
  | nil : Fits leading gap [] 0
  | cons {d a step rest total} : leading ≤ step → d + gap ≤ step - a →
      a ≤ step → Fits leading gap rest total →
      Fits leading gap ((d,a) :: rest) (step + total)

theorem span_minimal (leading gap : Nat) (pairs : List (Nat × Nat)) :
    Fits leading gap pairs (span leading gap pairs) ∧
    ∀ total, Fits leading gap pairs total → span leading gap pairs ≤ total := by
  induction pairs with
  | nil =>
    exact ⟨.nil, fun _ _ => Nat.zero_le _⟩
  | cons pair rest ih =>
    obtain ⟨d,a⟩ := pair
    rw [span]
    constructor
    · exact .cons (by omega) (by omega) (by omega) ih.1
    · intro total h
      cases h with
      | cons _ _ _ tail =>
        exact Nat.add_le_add (by omega) (ih.2 _ tail)

/-- A boundary contributes space only while both of its neighbors remain
in the line. Cumulative positions charge each gap to the next piece. -/
theorem boundary_width (before gap body : Nat) :
    let start := before + gap
    let stop := start + body
    stop - start = body ∧ stop - before = gap + body := by
  omega

end Yulang.BoxPlacement

namespace Yulang.BoxPlacement

/-! Read-only context after the handler and dictionaries are resolved.
Each leaf observes the current environment once. A local change applies
only to its child. The frozen box contains no environment lookups. -/
inductive Scoped (ρ α : Type) where
  | leaf (read : ρ → α)
  | localize (change : ρ → ρ) (body : Scoped ρ α)
  | pair (l : Scoped ρ α) (a : Offset) (r : Scoped ρ α) (b : Offset)

namespace Scoped
variable {ρ α : Type}

def freeze (env : ρ) : Scoped ρ α → Box α
  | .leaf read => .mark (read env)
  | .localize change body => freeze (change env) body
  | .pair l a r b => .pair (freeze env l) a (freeze env r) b

def observe (env : ρ) (atPos : Offset) : Scoped ρ α → List (Offset × α)
  | .leaf read => [(atPos, read env)]
  | .localize change body => observe (change env) atPos body
  | .pair l a r b => observe env (shift atPos a) l ++ observe env (shift atPos b) r

/-- The position and captured result of every read are independent of later
placement work, including the pending siblings outside a local scope. -/
theorem visit_freeze (env : ρ) (p : Offset) (doc : Scoped ρ α)
    (rest : List (Offset × Box α)) :
    visit ((p, freeze env doc) :: rest) = observe env p doc ++ visit rest := by
  induction doc generalizing env p rest with
  | leaf read => simp [freeze, observe, visit]
  | localize change body ih => exact ih (change env) p rest
  | pair l a r b ihl ihr =>
    rw [freeze, visit, ihl, ihr, observe, List.append_assoc]

/-- A paint-only change leaves every box offset and context transition intact. -/
def recolor {β : Type} (paint : α → β) : Scoped ρ α → Scoped ρ β
  | .leaf read => .leaf (paint ∘ read)
  | .localize change body => .localize change (recolor paint body)
  | .pair l a r b => .pair (recolor paint l) a (recolor paint r) b

theorem recolor_positions {β : Type} (paint : α → β) (env : ρ) (p : Offset)
    (doc : Scoped ρ α) :
    visit [(p, freeze env (recolor paint doc))] =
      (visit [(p, freeze env doc)]).map (fun item => (item.1, paint item.2)) := by
  simp only [visit_freeze, show visit (α := β) [] = [] by rw [visit],
    show visit (α := α) [] = [] by rw [visit], List.append_nil]
  induction doc generalizing env p with
  | leaf read => simp [observe, recolor]
  | localize change body ih => exact ih (change env) p
  | pair l a r b ihl ihr => simp only [recolor, observe, List.map_append, ihl, ihr]

end Scoped

/-- Prefix baseline distances include the space before the first line.
Subtracting that baseline removes the gap exactly, even for a one-line page. -/
theorem page_start (prev gap up down : Nat) (steps : List Nat) :
    let first := prev + gap
    let last := steps.foldl (· + ·) first
    up + (last - first) + down = up + steps.sum + down := by
  have aux (xs : List Nat) (n : Nat) : xs.foldl (· + ·) n = n + xs.sum := by
    induction xs generalizing n with
    | nil => simp
    | cons x xs ih => simp [ih, Nat.add_assoc]
  simp [aux]

/-- The right label stays flush with the margin. In doubled coordinates
the formula is centered exactly unless the required gap moves it left. -/
theorem numbered_inset (width formula label gap : Nat)
    (fits : formula + gap + label ≤ width) :
    let x := min (width - formula) (2 * (width - formula - label - gap))
    x + 2 * (formula + gap + label) ≤ 2 * width ∧
    x + formula ≤ width ∧
    ∀ y : Nat, y + formula ≤ width →
      y + 2 * (formula + gap + label) ≤ 2 * width → y ≤ x := by
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · omega
  · omega
  · intro y _ _
    omega

/-- Distribute unused height without reducing the requested clearance or
leaving the bottom of the radicand outside the sign. -/
theorem radical_split (up down gap rule height share : Int)
    (fits : up + down + gap + rule ≤ height) (lo : 0 ≤ share) (hi : share ≤ 1000) :
    let spare := height - (up + down + gap + rule)
    let above := (spare * share + 500) / 1000
    let top := up + gap + rule + above
    up + gap ≤ top - rule ∧ down ≤ height - top ∧
      (top - rule - gap - up) + (height - top - down) = spare := by
  have h : 0 ≤ height - (up + down + gap + rule) := by omega
  have := Int.mul_nonneg h lo
  have := Int.mul_le_mul_of_nonneg_left hi h
  dsimp
  omega

/-- Least baseline displacement for either limit, measured outwards
from the operator's baseline. -/
theorem limit_offset (extent inner gap shift : Int) :
    let d := max shift (extent + gap + inner)
    shift ≤ d ∧ extent + gap ≤ d - inner ∧
    ∀ e, shift ≤ e → extent + gap ≤ e - inner → d ≤ e := by
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · omega
  · omega
  · intro e _ _
    omega

/-- Moving the center towards the axis must stop as soon as either edge
of the fence meets the nucleus. This is the closest admissible shift. -/
theorem fence_position (up down glyphUp glyphDown target : Int)
    (fits : up + down ≤ glyphUp + glyphDown) :
    let y := min (glyphUp - up) (max (down - glyphDown) target)
    up ≤ glyphUp - y ∧ down ≤ glyphDown + y ∧
    ∀ z, up ≤ glyphUp - z → down ≤ glyphDown + z →
      max (target - y) (y - target) ≤ max (target - z) (z - target) := by
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · omega
  · omega
  · intro z _ _
    omega

/-- A candidate must meet the rounded proportional threshold and fall
at most five points short of the axis-centered diameter. Distances are
in thousandths of an em at the point size clamped to at least one. -/
theorem fence_need (up down axis pt : Int) (box : 0 ≤ up + down) :
    let r := max (up - axis) (down + axis)
    let shortfall := 5000 / max 1 pt
    let need := max ((901 * r) / 500) (2 * r - shortfall)
    0 ≤ need ∧ need ≤ 2 * r ∧
      ∀ height, need ≤ height ↔
        901 * r < 500 * (height + 1) ∧ 2 * r ≤ height + shortfall := by
  have : 0 ≤ (5000 : Int) / max 1 pt := Int.ediv_nonneg (by decide) (by omega)
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · omega
  · omega
  · intro height
    omega

/-- Positive offsets point down. The half difference truncates toward
zero, including when the glyph extends further below the baseline. -/
def fenceShift (glyphUp glyphDown axis : Int) : Int :=
  (glyphUp - glyphDown).tdiv 2 - axis

/-- Translating a delimiter preserves its height and puts its midpoint
within half a unit of the axis. No coverage of the nucleus is required. -/
theorem fence_center (glyphUp glyphDown axis : Int) :
    let y := fenceShift glyphUp glyphDown axis
    let top := y - glyphUp
    let bottom := y + glyphDown
    bottom - top = glyphUp + glyphDown ∧
      -1 ≤ top + bottom + 2 * axis ∧ top + bottom + 2 * axis ≤ 1 := by
  have := Int.tmod_add_tdiv_mul (glyphUp - glyphDown) 2
  have := Int.tmod_two_eq (glyphUp - glyphDown)
  dsimp only [fenceShift]
  omega

/-- Even if either glyph is short, the two horizontal joins keep both
nucleus bounds. The resulting extents are the least enclosing all three. -/
theorem fence_bounds (up down leftUp leftDown rightUp rightDown axis : Int) :
    let l := fenceShift leftUp leftDown axis
    let r := fenceShift rightUp rightDown axis
    let rise := max (max (leftUp - l) up) (rightUp - r)
    let depth := max (max (leftDown + l) down) (rightDown + r)
    up ≤ rise ∧ down ≤ depth ∧
      ∀ a b, rise ≤ a ∧ depth ≤ b ↔
        (leftUp - l ≤ a ∧ leftDown + l ≤ b) ∧ (up ≤ a ∧ down ≤ b) ∧
        (rightUp - r ≤ a ∧ rightDown + r ≤ b) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · omega
  · omega
  · intro a b
    omega

/-- After factor parsing, comments have no payload. A factor may
contain several suspended calls. Selecting the first outer relation as
a column boundary preserves their order for any state transition,
including the trace of emitted requests stored in that state. -/
theorem aligned_fold {α σ : Type} (step : σ → α → σ) (init : σ)
    (rel : α → Bool) (row : List (Option α)) :
    let items := row.filterMap id
    let lhs := items.takeWhile (fun x => !rel x)
    let rhs := items.dropWhile (fun x => !rel x)
    rhs.foldl step (lhs.foldl step init) =
      row.foldl (fun s t => match t with | none => s | some x => step s x) init := by
  dsimp
  rw [← List.foldl_append, List.takeWhile_append_dropWhile]
  induction row generalizing init with
  | nil => rfl
  | cons item rest ih =>
    cases item <;> simp [ih]

/-- An aligned pair is measured once. All relation cells start at the
same x, even when the left operand is empty on continuation rows. -/
theorem aligned_cells (l r left right gap : Nat)
    (hl : l ≤ left) (hr : r ≤ right) :
    let x := left - l
    let y := left + gap
    x + l + gap = y ∧ y + r ≤ left + gap + right := by
  dsimp
  omega

/-- Stack a prefix of a derivation and its next row, then move both
so the midpoint lies on the math axis to within half a unit. -/
theorem split_center (up down nextUp nextDown gap axis : Int) :
    let step := down + gap + nextUp
    let depth := step + nextDown
    let dy := (up - depth) / 2 - axis
    let top := dy - up
    let bottom := dy + depth
    dy + step - nextUp = dy + down + gap ∧
      bottom - top = up + down + gap + nextUp + nextDown ∧
      -1 ≤ top + bottom + 2 * axis ∧ top + bottom + 2 * axis ≤ 0 := by
  dsimp
  omega

/-- Only the last row shares the measure with the tag and its clearance. -/
theorem multline_offsets (width first mid last gap tag : Nat)
    (a : first ≤ width) (b : mid ≤ width) (c : last + gap + tag ≤ width) :
    let center := (width - mid) / 2
    let right := width - tag - gap - last
    first ≤ width ∧ center + mid ≤ width ∧
      center ≤ width - (center + mid) ∧ width - (center + mid) ≤ center + 1 ∧
      right + last + gap + tag = width := by
  dsimp
  omega

/-- With the final baseline fixed at zero, prepending the previous stack
retains its full height and precisely the requested inter-row clearance. -/
theorem multline_baseline (up down gap nextUp : Nat) :
    let shift := down + gap + nextUp
    shift - down = gap + nextUp ∧ up + shift = (up + down) + gap + nextUp := by
  dsimp
  omega

/-- Center either a nucleus or its annotation without trimming either edge. -/
theorem annotation_inset (child width : Nat) (h : child ≤ width) :
    let x := (width - child) / 2
    x + child ≤ width ∧ x ≤ width - child - x ∧ width - child - x ≤ x + 1 := by
  dsimp
  omega

/-- Stacking does not change the nucleus baseline, even if the annotation is taller. -/
theorem annotation_clearance (up down gap noteUp noteDown : Int) :
    let above := -(up + gap + noteDown)
    let below := down + gap + noteUp
    above + noteDown + gap = -up ∧ below - noteUp - gap = down ∧
      below - above = up + down + 2 * gap + noteUp + noteDown := by
  dsimp
  omega

/-- A connector can shorten a span by at most its available overlap. -/
theorem horizontal_join (x step low high overlap extra : Nat)
    (room : extra ≤ min low high - min (min low high) overlap)
    (part : low ≤ step) (prev : high ≤ x) :
    let join := min (min low high) overlap + extra
    let start := x - join
    start + join = x ∧ x ≤ start + step ∧ join ≤ low ∧ join ≤ high := by
  dsimp
  omega

end Yulang.BoxPlacement
