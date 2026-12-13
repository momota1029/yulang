import Fresh.UnionConsumerApply

/-! The dispatch vector keeps the first arm for each tag. Additional
    shadowed arms still contribute type constraints. All occurrences of
    one declaration parameter read the same input mask. -/
namespace Fresh.Interval.UnionFlow.Returns.Consumer
open Heads (Source)

abbrev Target := Nat × Nat

structure Definition where
  owner : Nat
  first : Array Nat
  extra : List Target := []

def Definition.rows (d : Definition) : List Target :=
  (List.range d.first.size).map (fun t => (t,d.first[t]?.getD 0)) ++ d.extra

theorem Definition.covered (d : Definition) {t i} (hit : d.first[t]? = some i) :
    (t,i) ∈ d.rows := by
  obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp hit
  exact List.mem_append_left _ (List.mem_map.mpr ⟨t,List.mem_range.mpr lt,by simp [hit]⟩)

abbrev Head := Nat → Option Kind

def select (h : Head) : List Target → Kind
  | [] => .scalar
  | (_,i)::rest => (h i).getD (select h rest)

def Chosen (h : Head) (rows : List Target) (k : Kind) :=
  (∀ w ∈ rows, ∀ l, h w.2 = some l → l = k) ∧
  (k = .scalar ∨ ∃ w ∈ rows, h w.2 = some k)

theorem selected (h : Head) (rows : List Target) :
    select h rows = .scalar ∨ ∃ w ∈ rows, h w.2 = some (select h rows) := by
  induction rows with
  | nil => exact .inl rfl
  | cons w rest ih =>
    obtain ⟨t,i⟩ := w
    cases eq : h i with
    | none =>
      simp only [select,eq,Option.getD_none]
      rcases ih with yes|⟨w,a,b⟩
      · exact .inl yes
      · exact .inr ⟨_,.tail _ a,b⟩
    | some l => exact .inr ⟨_,.head _,by simp [select,eq]⟩

theorem Chosen.unique {h rows k} (ok : Chosen h rows k) : select h rows = k := by
  induction rows with
  | nil => exact (ok.2.resolve_right (by simp)).symm
  | cons w rest ih =>
    obtain ⟨t,i⟩ := w
    simp only [select]
    cases eq : h i with
    | some l => exact ok.1 _ (.head _) _ eq
    | none =>
      apply ih
      refine ⟨fun w mem => ok.1 w (.tail _ mem),?_⟩
      rcases ok.2 with yes|⟨w,a,b⟩
      · exact .inl yes
      rcases List.mem_cons.mp a with rfl|mem
      · simp [eq] at b
      exact .inr ⟨w,mem,b⟩

def returns (e : Option Kind) (r : Row) : Row :=
  match e with
  | none => fun _ => never
  | some _ => r

def Arm (d : Layout) (h : Head) (rel : Rel) (xs : Args) (r : Row) (w : Target) :=
  ∃ p, d.field w.1 = some p ∧
    rel w.2 ((h w.2).getD .scalar) (argument xs p).ty (returns (h w.2) r)

def projectArm (ds : Catalog) (p : Nat) (head : Option Kind) (qs : Nat → Scheme Base) :=
  (ports ds (head.getD .scalar)).map fun j =>
    cell p (head.map fun _ => j) (qs j)

theorem projected (ds p e qs xs r) :
    Below xs (projectArm ds p e qs) r ↔
    ∀ j ∈ ports ds (e.getD .scalar), (qs j).Offers (argument xs p).ty (returns e r j) := by
  cases e <;> simp only [Below,projectArm,List.forall_mem_map,cell_exact,returns,
    Option.map_none,Option.map_some,result,Projection.result]

def emitArm (ds : Catalog) (d : Layout) (h : Head) (b : Bank) (k : Kind)
    (w : Target) : Option (List Cell) :=
  (d.field w.1).bind fun p => (b w.2).bind fun info =>
  if (h w.2).getD .scalar = info.1 ∧ (h w.2).getD k = k then
    some (projectArm ds p (h w.2) info.2)
  else none

def Agrees (h : Head) (k : Kind) (w : Target) :=
  ∀ l, h w.2 = some l → l = k

theorem agrees (h k w) : (h w.2 : Option Kind).getD k = k ↔ Agrees h k w := by
  unfold Agrees
  cases h w.2 <;> simp

theorem emitted (ds d h b k w xs r) :
    (∃ cs, emitArm ds d h b k w = some cs ∧ Below xs cs r) ↔
    Agrees h k w ∧ Arm d h (view ds b) xs r w := by
  simp only [emitArm,Option.bind_eq_some_iff,Arm,view]
  constructor
  · rintro ⟨cs,⟨p,f,⟨l,qs⟩,hit,ok⟩,ty⟩
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i a
    obtain ⟨rfl,same⟩ := a
    cases ok
    exact ⟨(agrees ..).mp same,p,f,qs,hit,(projected ..).mp ty⟩
  · rintro ⟨a,p,f,qs,hit,ok⟩
    refine ⟨_,⟨p,f,⟨_,qs⟩,hit,?_⟩,(projected ..).mpr ok⟩
    exact ite_eq_left ⟨rfl,(agrees ..).mpr a⟩

end Fresh.Interval.UnionFlow.Returns.Consumer
