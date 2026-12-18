/-! A depth-first traversal of record constraints. Lists are in pop order,
including the successors returned by one visit. Descendants keep their
parent's label (a field name, or a name together with a payload port).
The state can include visited pairs, conflicts and the list of equations. -/
namespace Yulang.FieldStack

variable {State Port Label : Type}
  (visit : State → Port → Label → Option (State × List Port))

def labelPorts (key : Label) (ports : List Port) : List (Port × Label) :=
  ports.map (fun port => (port, key))

private theorem prepend (key : Label) (children rest : List Port)
    (seeds : List (Port × Label)) :
    labelPorts key (children ++ rest) ++ seeds =
      labelPorts key children ++ (labelPorts key rest ++ seeds) := by
  induction children with
  | nil => rfl
  | cons p _ ih => exact congrArg (List.cons (p, key)) ih

/-- Every pending port carries an explicit label. -/
def pairs : Nat → State → List (Port × Label) → Option (State × List (Port × Label))
  | 0, state, pending => some (state, pending)
  | _ + 1, state, [] => some (state, [])
  | n + 1, state, (port, key) :: rest =>
    match visit state port key with
    | none => none
    | some (next, children) => pairs n next (labelPorts key children ++ rest)

/-- The active traversal stores just ports. Switch labels only after all
descendants of the current seed have been processed. -/
def grouped : Nat → State → Label → List Port → List (Port × Label) →
    Option (State × List (Port × Label))
  | 0, state, key, ports, seeds => some (state, labelPorts key ports ++ seeds)
  | _ + 1, state, _, [], [] => some (state, [])
  | n + 1, state, _, [], (start, key) :: seeds =>
    match visit state start key with
    | none => none
    | some (next, children) => grouped n next key children seeds
  | n + 1, state, key, port :: rest, seeds =>
    match visit state port key with
    | none => none
    | some (next, children) => grouped n next key (children ++ rest) seeds

/-- Every finite observation gives the same state and remaining work, or
fails at the same visit. No assumption about the absence of cycles. -/
theorem equivalent (n : Nat) (state : State) (key : Label)
    (ports : List Port) (seeds : List (Port × Label)) :
    grouped visit n state key ports seeds =
      pairs visit n state (labelPorts key ports ++ seeds) := by
  induction n generalizing state key ports seeds with
  | zero => rfl
  | succ n ih =>
    cases ports with
    | nil =>
      cases seeds with
      | nil => rfl
      | cons seed rest =>
        obtain ⟨start, k⟩ := seed
        change _ = pairs visit (n + 1) state ((start, k) :: rest)
        rw [grouped, pairs]
        cases visit state start k with
        | none => rfl
        | some step => exact ih step.1 k step.2 rest
    | cons port rest =>
      change _ = pairs visit (n + 1) state ((port, key) :: (labelPorts key rest ++ seeds))
      rw [grouped, pairs]
      cases visit state port key with
      | none => rfl
      | some step =>
        obtain ⟨next, children⟩ := step
        exact (ih next key (children ++ rest) seeds).trans
          (congrArg (pairs visit n next) (prepend key children rest seeds))

end Yulang.FieldStack
