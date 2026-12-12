import Fresh.EffectDefaultExpression

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults

variable {k : Nat}

/-- A row is observed by membership. Operations are kept distinct for
    dispatch, and projected to their parent families for permission. -/
def Field.effects (d : Shape (Ref k)) (f : Field) : List Op :=
  match f.fallback with
  | none => []
  | some e => if (d.choices f.label).any Option.isNone then e.events else []

def effectsFor (d : Shape (Ref k)) (ps : List Field) : List Op :=
  ps.flatMap (Field.effects d)

/-- Every operation in this row is needed by a default for some
    admissible shape. This is a statement about shapes, not about
    which branch of a concrete condition will execute. -/
def Needed (d : Shape (Ref k)) (ps : List Field) (o : Op) :=
  ∃ f ∈ ps, ∃ e, f.fallback = some e ∧ o ∈ e.events ∧
    ∃ r, d.Has r ∧ r f.label = none

theorem effects_exact (d : Shape (Ref k)) (ps : List Field) (o : Op) :
    o ∈ effectsFor d ps ↔ Needed d ps o := by
  rw [effectsFor,List.mem_flatMap,Needed]
  apply exists_congr
  intro f
  apply and_congr_right
  intro _
  rw [show (∃ r, d.Has r ∧ r f.label = none) =
      ((d.choices f.label).any Option.isNone = true) from by
    rw [List.any_eq_true,← Shape.exact]
    simp]
  cases h : f.fallback with
  | none => simp [Field.effects,h]
  | some e =>
    cases g : (d.choices f.label).any Option.isNone <;> simp [Field.effects,h,g]

theorem effects_least (d : Shape (Ref k)) (ps : List Field) (row : List Op) :
    effectsFor d ps ⊆ row ↔ ∀ op, Needed d ps op → op ∈ row := by
  constructor
  · exact fun sub op h => sub ((effects_exact ..).mpr h)
  · exact fun all op mem => all op ((effects_exact ..).mp mem)

def parents (row : List Op) := (row.map Op.parent).eraseDups

theorem parents_exact (d : Shape (Ref k)) (ps : List Field) (family : Nat) :
    family ∈ parents (effectsFor d ps) ↔
      ∃ op, Needed d ps op ∧ op.parent = family := by
  simp only [parents,List.mem_eraseDups,List.mem_map,effects_exact]

namespace Call

def effects (p : Call) : List Op :=
  match p.erase.lower with
  | none => []
  | some site =>
    match prepare site.params site.view site.call with
    | .ready i => effectsFor i.src p.params
    | _ => []

theorem effects_eq (p : Call) {le : Order p.erase.size} {sig act input}
    (h : Defines le p.erase.positional p.erase.body empty p.erase.params (fresh p.erase.count) sig)
    (a : p.args.Types le empty empty (token p.erase.count) act)
    (s : Supplies sig.params act.view act.call input) :
    p.effects = effectsFor input.src p.params := by
  obtain ⟨cs,gen,_⟩ := (p.erase.generateAt_exact _ _ _ le sig act).mpr ⟨h,a⟩
  have hit := (prepare_exact ..).mpr s
  simp only [effects,Program.lower,Program.lowerAt,gen,Option.map_some,hit]

end Call

abbrev Use.effects (e : Use) := e.initial.effects

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults
