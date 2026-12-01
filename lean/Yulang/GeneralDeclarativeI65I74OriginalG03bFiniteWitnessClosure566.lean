import Yulang.GeneralDeclarativeI65I74OriginalG03bWireCheck566

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalG03b565.FiniteWitness566

variable {V W : Type}

/-- The boundary of internal vertices is explicit. A witness can enter
the boundary multiple times; the cut proof below removes the loop
between its first and last crossings. -/
inductive Through (seed : V → V → Prop) (inner : List V) : V → V → Prop where
  | base {a b} : seed a b → Through seed inner a b
  | join {a m b} : m ∈ inner → Through seed inner a m →
      Through seed inner m b → Through seed inner a b

theorem Through.cut {seed : V → V → Prop} {x : V} {xs : List V} {a b : V}
    (p : Through seed (x::xs) a b) :
    Through seed xs a b ∨ (Through seed xs a x ∧ Through seed xs x b) := by
  induction p with
  | base h => exact Or.inl (.base h)
  | join used _ _ ih₁ ih₂ =>
    rcases ih₁ with plain₁ | ⟨into₁,out₁⟩
    · rcases ih₂ with plain₂ | ⟨into₂,out₂⟩
      · rcases List.mem_cons.mp used with same | middle
        · cases same
          exact Or.inr ⟨plain₁,plain₂⟩
        · exact Or.inl (.join middle plain₁ plain₂)
      · rcases List.mem_cons.mp used with same | middle
        · cases same
          exact Or.inr ⟨plain₁,out₂⟩
        · exact Or.inr ⟨.join middle plain₁ into₂,out₂⟩
    · rcases ih₂ with plain₂ | ⟨_,out₂⟩
      · rcases List.mem_cons.mp used with same | middle
        · cases same
          exact Or.inr ⟨into₁,plain₂⟩
        · exact Or.inr ⟨into₁,.join middle out₁ plain₂⟩
      · exact Or.inr ⟨into₁,out₂⟩

def WitnessLookup (V W : Type) := V → V → Option (List W)

/-- One vertex elimination step, retaining a wire rather than a bit. -/
def eliminate (get : WitnessLookup V W) (x a b : V) : Option (List W) :=
  match get a b with
  | some wire => some wire
  | none => (get a x).bind (fun left => (get x b).map (left ++ ·))

def formulas (get : WitnessLookup V W) : List V → WitnessLookup V W
  | [] => get
  | x::xs => fun a b => eliminate (formulas get xs) x a b

theorem eliminate_sound {valid : V → V → List W → Prop}
    (cat : ∀ {a b c u v}, valid a b u → valid b c v → valid a c (u++v))
    {get : WitnessLookup V W}
    (sound : ∀ a b w, get a b = some w → valid a b w)
    {x a b : V} {wire : List W} (good : eliminate get x a b = some wire) :
    valid a b wire := by
  unfold eliminate at good
  split at good
  · rename_i old h
    exact sound _ _ _ (h.trans good)
  · obtain ⟨left,ok₁,rest⟩ := Option.bind_eq_some_iff.mp good
    obtain ⟨right,ok₂,rfl⟩ := Option.map_eq_some_iff.mp rest
    exact cat (sound _ _ _ ok₁) (sound _ _ _ ok₂)

theorem eliminate_complete {get : WitnessLookup V W} {x a b : V}
    (possible : (∃ w, get a b = some w) ∨
      ((∃ u, get a x = some u) ∧ (∃ v, get x b = some v))) :
    ∃ wire, eliminate get x a b = some wire := by
  rcases possible with ⟨w,got⟩ | ⟨⟨u,one⟩,⟨v,two⟩⟩
  · exact ⟨w,by simp [eliminate,got]⟩
  · cases seen : get a b with
    | some w => exact ⟨w,by simp [eliminate,seen]⟩
    | none => exact ⟨u++v,by simp [eliminate,seen,one,two]⟩

theorem formulas_sound {valid : V → V → List W → Prop} {get : WitnessLookup V W}
    (cat : ∀ {a b c u v}, valid a b u → valid b c v → valid a c (u++v))
    (sound : ∀ a b w, get a b = some w → valid a b w)
    (inner : List V) :
    ∀ a b w, formulas get inner a b = some w → valid a b w := by
  induction inner with
  | nil => exact sound
  | cons x xs ih => exact fun _ _ _ h => eliminate_sound cat ih h

theorem formulas_complete {base : V → V → Prop} {get : WitnessLookup V W}
    (complete : ∀ a b, base a b → ∃ w, get a b = some w)
    (inner : List V) (a b : V) (path : Through base inner a b) :
    ∃ wire, formulas get inner a b = some wire := by
  induction inner generalizing a b with
  | nil =>
    cases path with
    | base h => exact complete _ _ h
    | join missing _ _ => cases missing
  | cons x xs ih =>
    apply eliminate_complete
    rcases path.cut with ordinary | ⟨into,out⟩
    · exact Or.inl (ih _ _ ordinary)
    · exact Or.inr ⟨ih _ _ into,ih _ _ out⟩

/-- Lookup keys use exact endpoint equality; duplicate names are safe
because either copy computes the same entry. -/
def stored [DecidableEq V] (nodes : List V) (get : WitnessLookup V W) : WitnessLookup V W :=
  let table := nodes.flatMap (fun a => nodes.map (fun b => ((a,b),get a b)))
  fun a b => ((table.find? (fun row => decide (row.1 = (a,b)))).map Prod.snd).join

theorem stored_correct [DecidableEq V] (nodes : List V) (get : WitnessLookup V W)
    {a b : V} (left : a ∈ nodes) (right : b ∈ nodes) : stored nodes get a b = get a b := by
  unfold stored
  generalize ht : nodes.flatMap (fun x => nodes.map (fun y => ((x,y),get x y))) = table
  have existsRow : ((a,b),get a b) ∈ table := by
    rw [←ht]
    exact List.mem_flatMap.mpr ⟨a,left,List.mem_map.mpr ⟨b,right,rfl⟩⟩
  generalize hf : table.find? (fun row => decide (row.1 = (a,b))) = read
  cases read with
  | none =>
    have no := List.find?_eq_none.mp hf _ existsRow
    simp at no
  | some r =>
    have ok := List.find?_some hf
    have belongs := List.mem_of_find?_eq_some hf
    have same := of_decide_eq_true ok
    rw [←ht] at belongs
    obtain ⟨x,_,atRow⟩ := List.mem_flatMap.mp belongs
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp atRow
    change (x,y) = (a,b) at same
    cases same
    rfl

/-- Store each intermediate table eagerly; lookup retains both original
endpoint keys. This is a finite positive-wire planner, not a safe stamp. -/
def tabled [DecidableEq V] (nodes : List V) (get : WitnessLookup V W) : List V → WitnessLookup V W
  | [] => stored nodes get
  | x::xs => let prior := tabled nodes get xs; stored nodes (eliminate prior x)

theorem tabled_correct [DecidableEq V] (nodes : List V) (get : WitnessLookup V W)
    (inner : List V) (support : ∀ x ∈ inner, x ∈ nodes)
    (a b : V) (left : a ∈ nodes) (right : b ∈ nodes) :
    tabled nodes get inner a b = formulas get inner a b := by
  induction inner generalizing a b with
  | nil => exact stored_correct nodes get left right
  | cons x xs ih =>
    have atPivot := support x List.mem_cons_self
    have rest : ∀ y ∈ xs, y ∈ nodes := fun y h => support y (List.mem_cons_of_mem _ h)
    change stored nodes (eliminate (tabled nodes get xs) x) a b =
      eliminate (formulas get xs) x a b
    rw [stored_correct nodes _ left right]
    simp only [eliminate,ih rest a b left right,ih rest a x left atPivot,ih rest x b atPivot right]

end Yulang.GeneralDeclarativeI65.I72.OriginalG03b565.FiniteWitness566
