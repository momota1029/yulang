import Yulang.ReachCertificate

/-!
First visits of a supplied port graph. The caller provides the exposed fields
of negative products, the list or variant child, and the additional children
found by following product bounds at positive leaves. An empty product still
takes precedence over a list in the value traversal.
-/
namespace Yulang.BoundaryShape

abbrev Arrow := Nat × Nat × Nat
abbrev Port := Option Arrow × Option (List Nat) × List Nat × List Nat × List Nat

inductive Path {α : Type} (edge : α → α → Prop) (root : α) : α → Prop where
  | start : Path edge root root
  | step {i j} : Path edge root i → edge i j → Path edge root j

private theorem path_exact {α : Type} (edge : α → α → Prop) (root : α)
    (encode : α → Nat) (decode : Nat → α)
    (left : ∀ i, decode (encode i) = i) (right : ∀ n, encode (decode n) = n)
    {next : Nat → List Nat} (adj : ∀ i j, encode j ∈ next (encode i) ↔ edge i j)
    {order : List Nat} (h : ReachCertificate.check next [encode root] order = true)
    (i : α) : encode i ∈ order ↔ Path edge root i := by
  rw [ReachCertificate.exact_of_check h]
  constructor
  · have sound {n} (p : ReachCertificate.Reaches next [encode root] n) :
        Path edge root (decode n) := by
      induction p with
      | seed mem =>
        rw [List.mem_singleton.mp mem, left]
        exact .start
      | step _ mem ih =>
        exact .step ih ((adj _ _).mp (by simpa only [right] using mem))
    intro path
    simpa only [left] using sound path
  · intro path
    induction path with
    | start => exact .seed (by simp)
    | step _ e ih => exact .step ih ((adj _ _).mpr e)

def arrowAt (ports : List Port) (i : Nat) : Option Arrow :=
  ports[i]?.bind Prod.fst

/-- A stored arrow never leads into its domain. A head visit stops at the
arrow itself, while a value visit also follows its return type. -/
def ValueEdge (ports : List Port) (followReturn : Bool) (i j : Nat) : Prop :=
  match ports[i]? with
  | some (some (_, output, _), _, _, _, _) => followReturn = true ∧ j = output
  | some (none, some fields, _, _, _) => j ∈ fields
  | some (none, none, _, child, _) => j ∈ child
  | none => False

private def valueNext (ports : List Port) (followReturn : Bool) (i : Nat) : List Nat :=
  match ports[i]? with
  | some (some (_, output, _), _, _, _, _) => if followReturn then [output] else []
  | some (none, fields, _, child, _) => fields.getD child
  | none => []

private theorem value_adj (ports : List Port) (followReturn : Bool) (i j : Nat) :
    j ∈ valueNext ports followReturn i ↔ ValueEdge ports followReturn i j := by
  unfold valueNext ValueEdge
  rcases ports[i]? with _ | ⟨_ | a, _ | fields, _, _, _⟩ <;> cases followReturn <;> simp

private def checkArrows (followReturn : Bool) (ports : List Port) (root : Nat)
    (order : List Nat) (actual : List Arrow) : Bool :=
  order.all (fun i => decide (i < ports.length)) &&
  ReachCertificate.check (valueNext ports followReturn) [root] order &&
  actual == order.filterMap (arrowAt ports)

def checkValue (ports : List Port) (root : Nat) (order : List Nat) (actual : List Arrow) : Bool :=
  checkArrows true ports root order actual

def checkHeads (ports : List Port) (root : Nat) (order : List Nat) (actual : List Arrow) : Bool :=
  checkArrows false ports root order actual

variable {ports : List Port} {root : Nat} {order : List Nat} {actual : List Arrow}

private theorem arrows_exact {followReturn : Bool}
    (h : checkArrows followReturn ports root order actual = true) :
    (∀ i, i ∈ order ↔ Path (ValueEdge ports followReturn) root i) ∧
    (∀ a, a ∈ actual ↔ ∃ i, Path (ValueEdge ports followReturn) root i ∧ arrowAt ports i = some a) := by
  simp only [checkArrows, Bool.and_eq_true_iff, beq_iff_eq] at h
  have seen : ∀ i, i ∈ order ↔ Path (ValueEdge ports followReturn) root i :=
    path_exact _ root id id (fun _ => rfl) (fun _ => rfl) (value_adj ports followReturn) h.1.2
  exact ⟨seen, by simp [h.2, List.mem_filterMap, seen]⟩

theorem value_exact (h : checkValue ports root order actual = true) :
    (∀ i, i ∈ order ↔ Path (ValueEdge ports true) root i) ∧
    (∀ a, a ∈ actual ↔ ∃ i, Path (ValueEdge ports true) root i ∧ arrowAt ports i = some a) :=
  arrows_exact h

theorem heads_exact (h : checkHeads ports root order actual = true) :
    (∀ i, i ∈ order ↔ Path (ValueEdge ports false) root i) ∧
    (∀ a, a ∈ actual ↔ ∃ i, Path (ValueEdge ports false) root i ∧ arrowAt ports i = some a) :=
  arrows_exact h

abbrev Position := Nat × Bool

def code (s : Position) : Nat := 2 * s.1 + if s.2 then 0 else 1

private def readPos (n : Nat) : Position := (n / 2, n % 2 == 0)

private theorem read_code (s : Position) : readPos (code s) = s := by
  rcases s with ⟨i, _ | _⟩ <;> simp [readPos, code] <;> omega

private theorem code_read (n : Nat) : code (readPos n) = n := by
  simp [readPos, code]
  split <;> omega

/-- Only arrow domains reverse polarity. Bounds contribute only at positive leaves. -/
def InterfaceEdge (ports : List Port) (s t : Position) : Prop :=
  match ports[s.1]? with
  | some (some (input, output, _), _, _, _, _) =>
    t = (input, !s.2) ∨ t = (output, s.2)
  | some (none, _, _, i :: rest, _) => t.1 ∈ i :: rest ∧ t.2 = s.2
  | some (none, some fields, exposed, [], _) =>
    t.1 ∈ (if s.2 then fields else exposed) ∧ t.2 = s.2
  | some (none, none, _, [], bounds) => s.2 = true ∧ t.1 ∈ bounds ∧ t.2 = true
  | none => False

private def children (ports : List Port) (s : Position) : List Position :=
  let same := fun i => (i, s.2)
  match ports[s.1]? with
  | some (some (input, output, _), _, _, _, _) => [(input, !s.2), same output]
  | some (none, fields, exposed, child, bounds) =>
    match child, fields with
    | i :: rest, _ => (i :: rest).map same
    | [], some all => (if s.2 then all else exposed).map same
    | [], none => if s.2 then bounds.map same else []
  | none => []

private theorem children_spec (ports : List Port) (s t : Position) :
    t ∈ children ports s ↔ InterfaceEdge ports s t := by
  rcases s with ⟨i, pos⟩
  rcases t with ⟨j, q⟩
  simp only [children, InterfaceEdge]
  rcases ports[i]? with _ | ⟨_ | a, fields, exposed, child, bounds⟩
  · simp
  · cases child <;> cases fields <;> cases pos <;> cases q <;> simp
  · simp

private def interfaceNext (ports : List Port) (n : Nat) : List Nat :=
  (children ports (readPos n)).map code

private theorem interface_adj (ports : List Port) (s t : Position) :
    code t ∈ interfaceNext ports (code s) ↔ InterfaceEdge ports s t := by
  have inj : Function.Injective code := Function.LeftInverse.injective read_code
  simp [interfaceNext, read_code, inj.eq_iff, children_spec]

private def visits (ports : List Port) (order : List Nat) : List (Bool × Arrow) :=
  order.filterMap fun n =>
    let s := readPos n
    (arrowAt ports s.1).map fun a => (s.2, a)

private def takeInputs (actions : List (Nat × List Nat)) (nonempty : List Nat) :
    Bool × Arrow → List Nat
  | (true, input, _, _) => (actions.lookup input).getD []
  | (false, _, _, latent) => if nonempty.contains latent then [latent] else []

private def takeOutput : Bool × Arrow → Option Nat
  | (true, _, _, latent) => some latent
  | _ => none

def checkInterface (ports : List Port) (root : Nat) (order : List Nat)
    (actions : List (Nat × List Nat)) (nonempty pureRows inputs outputs : List Nat) : Bool :=
  let arrows := visits ports order
  order.all (fun n => decide (n < 2 * ports.length)) &&
  ReachCertificate.check (interfaceNext ports) [code (root, true)] order &&
  inputs == arrows.flatMap (takeInputs actions nonempty) &&
  outputs == arrows.filterMap takeOutput ++ pureRows

def AtArrow (ports : List Port) (root : Nat) (pos : Bool) (a : Arrow) : Prop :=
  ∃ i, Path (InterfaceEdge ports) (root, true) (i, pos) ∧ arrowAt ports i = some a

variable {actions : List (Nat × List Nat)} {nonempty pureRows inputs outputs : List Nat}

private theorem visits_spec (seen : ∀ s, code s ∈ order ↔ Path (InterfaceEdge ports) (root, true) s)
    (pos : Bool) (a : Arrow) : (pos, a) ∈ visits ports order ↔ AtArrow ports root pos a := by
  simp only [visits, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨n, hn, _, ha, rfl, rfl⟩
    exact ⟨(readPos n).1, (seen (readPos n)).mp (by rwa [code_read]), ha⟩
  · rintro ⟨i, path, ha⟩
    refine ⟨_, (seen _).mpr path, a, ?_⟩
    simp [read_code, ha]

def Input (ports : List Port) (root : Nat) (actions : List (Nat × List Nat))
    (nonempty : List Nat) (row : Nat) : Prop :=
  (∃ a, AtArrow ports root true a ∧ row ∈ (actions.lookup a.1).getD []) ∨
  (∃ a, AtArrow ports root false a ∧ row = a.2.2 ∧ row ∈ nonempty)

def Output (ports : List Port) (root : Nat) (pureRows : List Nat) (row : Nat) : Prop :=
  (∃ a, AtArrow ports root true a ∧ a.2.2 = row) ∨ row ∈ pureRows

theorem interface_exact (h : checkInterface ports root order actions nonempty pureRows inputs outputs = true) :
    (∀ s, code s ∈ order ↔ Path (InterfaceEdge ports) (root, true) s) ∧
    (∀ r, r ∈ inputs ↔ Input ports root actions nonempty r) ∧
    (∀ r, r ∈ outputs ↔ Output ports root pureRows r) := by
  simp only [checkInterface, Bool.and_eq_true_iff, beq_iff_eq] at h
  have seen := path_exact (InterfaceEdge ports) (root, true) code readPos read_code code_read
    (interface_adj ports) h.1.1.2
  refine ⟨seen, ?_, ?_⟩
  · intro r
    rw [h.1.2, List.mem_flatMap]
    constructor
    · rintro ⟨⟨_ | _, a⟩, present, mem⟩
      · simp [takeInputs] at mem
        exact .inr ⟨a, (visits_spec seen _ _).mp present, mem.2, mem.2.symm ▸ mem.1⟩
      · exact .inl ⟨a, (visits_spec seen _ _).mp present, mem⟩
    · rintro (⟨a, path, mem⟩ | ⟨a, path, rfl, mem⟩)
      · exact ⟨_, (visits_spec seen _ _).mpr path, mem⟩
      · exact ⟨_, (visits_spec seen _ _).mpr path, by simp [takeInputs, mem]⟩
  · intro r
    rw [h.2, List.mem_append, List.mem_filterMap]
    apply or_congr_left
    constructor
    · rintro ⟨⟨_ | _, a⟩, present, eq⟩
      · contradiction
      · exact ⟨a, (visits_spec seen _ _).mp present, Option.some.inj eq⟩
    · rintro ⟨a, path, rfl⟩
      exact ⟨_, (visits_spec seen _ _).mpr path, rfl⟩

/-- `Graph::split_receivers` walks the interfaces of all members together.
Keep exactly the negative arrow rows. There is no nonempty-grant guard. -/
def checkSlots (ports : List Port) (members order slots : List Nat) : Bool :=
  let roots := members.map fun r => code (r,true)
  let expects := (visits ports order).filterMap fun (pos, _, _, i) =>
    if pos then none else some i
  order.all (fun n => decide (n < 2 * ports.length)) &&
    ReachCertificate.check (interfaceNext ports) roots order &&
    decide slots.Nodup && slots.all expects.contains && expects.all slots.contains

theorem slots_exact {members slots : List Nat}
    (h : checkSlots ports members order slots = true) (i : Nat) :
    i ∈ slots ↔ ∃ r ∈ members, ∃ a, AtArrow ports r false a ∧ a.2.2 = i := by
  simp only [checkSlots, Bool.and_eq_true_iff, List.all_eq_true, List.contains_iff_mem] at h
  have seen (s : Position) : code s ∈ order ↔
      ∃ r ∈ members, Path (InterfaceEdge ports) (r,true) s := by
    rw [ReachCertificate.exact_of_check h.1.1.1.2]
    constructor
    · have sound {n} (p : ReachCertificate.Reaches (interfaceNext ports)
          (members.map fun r => code (r,true)) n) :
          ∃ r ∈ members, Path (InterfaceEdge ports) (r,true) (readPos n) := by
        induction p with
        | seed m =>
          obtain ⟨r, mr, rfl⟩ := List.mem_map.mp m
          exact ⟨r, mr, by rw [read_code]; exact .start⟩
        | step _ m ih =>
          obtain ⟨r, mr, path⟩ := ih
          exact ⟨r, mr, .step path ((interface_adj _ _ _).mp (by simpa only [code_read] using m))⟩
      intro path
      simpa only [read_code] using sound path
    · rintro ⟨r, mr, path⟩
      induction path with
      | start => exact .seed (List.mem_map.mpr ⟨r, mr, rfl⟩)
      | step _ e ih => exact .step ih ((interface_adj ports _ _).mpr e)
  have recorded (pos : Bool) (a : Arrow) : (pos,a) ∈ visits ports order ↔
      ∃ r ∈ members, AtArrow ports r pos a := by
    simp only [visits, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨n, hn, _, ha, rfl, rfl⟩
      obtain ⟨r, mr, path⟩ := (seen (readPos n)).mp (by rwa [code_read])
      exact ⟨r, mr, _, path, ha⟩
    · rintro ⟨r, mr, j, path, ha⟩
      exact ⟨_, (seen _).mpr ⟨r, mr, path⟩, a, by simp [read_code, ha]⟩
  constructor
  · intro m
    obtain ⟨⟨pos,a⟩, mem, eq⟩ := List.mem_filterMap.mp (h.1.2 i m)
    cases pos
    · obtain ⟨r, mr, atA⟩ := (recorded _ _).mp mem
      exact ⟨r, mr, a, atA, by simpa using eq⟩
    · simp at eq
  · rintro ⟨r, mr, a, atA, rfl⟩
    exact h.2 _ (List.mem_filterMap.mpr ⟨(false,a), (recorded _ _).mpr ⟨r, mr, atA⟩, rfl⟩)

/-- Replay a single binding's complete signed value interface. In
particular, every negative leaf must be visible to dictionary lookup,
whether the value itself is an arrow or contains one. -/
def checkRoot (ports : List Port) (root : Nat) (order : List Nat) : Bool :=
  order.all (fun n => decide (n < 2 * ports.length)) &&
    ReachCertificate.check (interfaceNext ports) [code (root, true)] order

theorem root_exact (ok : checkRoot ports root order) (s : Position) :
    code s ∈ order ↔ Path (InterfaceEdge ports) (root, true) s :=
  path_exact (InterfaceEdge ports) (root,true) code readPos read_code code_read
    (interface_adj ports) (Bool.and_eq_true _ _ |>.mp ok |>.2) s

end Yulang.BoundaryShape
