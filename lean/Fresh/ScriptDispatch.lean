import Fresh.ScriptEscape

/-! An arm-return site is not a source symbol. Several sites can return
    the same symbol with different environment layouts. Check coverage of
    the symbols, and select the layout by the site that actually ran. -/
namespace Fresh.ScriptEscape.Dispatch
open ScriptHandler
variable {α β : Type}

abbrev Branches (α β : Type) := Nat → Option (List (Field α) → β)

def select (sites : List Nat) (symbol : Nat → Nat) (arms : Branches α β)
    (v : Closure α) : Option β :=
  match sites with
  | [] => none
  | tag :: rest =>
    if tag = v.tag then (arms (symbol tag)).map (fun f => f v.fields)
    else select rest symbol arms v

theorem selected (sites : List Nat) (symbol : Nat → Nat) (arms : Branches α β)
    (v : Closure α) :
    select sites symbol arms v =
      if v.tag ∈ sites then (arms (symbol v.tag)).map (fun f => f v.fields) else none := by
  induction sites with
  | nil => simp [select]
  | cons tag rest ih =>
    by_cases h : tag = v.tag
    · subst tag; simp [select]
    · simp [select,h,Ne.symm h,ih]

/-- Coverage is over the image of the possible tags. A label outside
    that image imposes no obligation on the caller. -/
theorem covered (sites : List Nat) (symbol : Nat → Nat) (arms : Branches α β) :
    (∀ tag ∈ sites, (arms (symbol tag)).isSome = true) ↔
    ∀ v : Closure α, v.tag ∈ sites → (select sites symbol arms v).isSome = true := by
  constructor
  · intro h v m
    simp [selected,m,h _ m]
  · intro h tag m
    simpa [selected,m] using h ⟨tag,[]⟩ m

theorem unpack (sites : List Nat) (symbol : Nat → Nat) (arms : Branches α β)
    (tag : Nat) (m : tag ∈ sites) (layout : List Source)
    (cells : Cells (Field α)) (answers : Nat → Answer α)
    (arm : List (Field α) → β) (hit : arms (symbol tag) = some arm) :
    select sites symbol arms (pack tag layout cells answers) =
      some (arm (layout.map (read cells answers))) := by
  simp [selected,pack,m,hit]

/-- A recursive result may have been created at a site not yet visited
    when the caller was emitted. A representative with the same symbol
    and the same field interpretation gives the original case result. -/
theorem recursive (all seed : List Nat) (symbol : Nat → Nat) (arms : Branches α β)
    (representative : Nat → Nat)
    (complete : ∀ t ∈ all, representative t ∈ seed)
    (compatible : ∀ t ∈ all, symbol (representative t) = symbol t)
    (v : Closure α) (member : v.tag ∈ all) :
    select seed symbol arms {v with tag := representative v.tag} = select all symbol arms v := by
  simp [selected,complete _ member,compatible _ member,member]

end Fresh.ScriptEscape.Dispatch
