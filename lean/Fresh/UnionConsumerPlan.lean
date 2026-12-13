import Fresh.UnionConsumerRows

/-! Compile every arm once. Projecting onto P result columns costs at
    most P cells per arm, even with repeated parameters and dead arms. -/
namespace Fresh.Interval.UnionFlow.Returns.Consumer

def emitRows (ds : Catalog) (d : Layout) (h : Head) (b : Bank) (k : Kind) : List Target → Option (List Cell)
  | [] => some []
  | w::rest => (emitArm ds d h b k w).bind fun here =>
      (emitRows ds d h b k rest).map fun later => here ++ later

theorem rows_exact (ds d h b k rows xs r) :
    (∃ cs, emitRows ds d h b k rows = some cs ∧ Below xs cs r) ↔
    ∀ w ∈ rows, Agrees h k w ∧ Arm d h (view ds b) xs r w := by
  induction rows with
  | nil => simp [emitRows,Below]
  | cons w rest ih =>
    rw [List.forall_mem_cons,← emitted,← ih]
    simp only [emitRows,Option.bind_eq_some_iff,Option.map_eq_some_iff,Below]
    constructor
    · rintro ⟨_,⟨a,p,u,q,rfl⟩,ok⟩
      obtain ⟨l,t⟩ := List.forall_mem_append.mp ok
      exact ⟨⟨_,p,l⟩,_,q,t⟩
    · rintro ⟨⟨a,p,l⟩,u,q,t⟩
      exact ⟨_,⟨_,p,_,q,rfl⟩,List.forall_mem_append.mpr ⟨l,t⟩⟩

theorem arm_size {ds d h b k w cs} (ok : emitArm ds d h b k w = some cs) :
    cs.length ≤ (ports ds k).length := by
  obtain ⟨p,_,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨info,_,ok⟩ := Option.bind_eq_some_iff.mp next
  split at ok <;> try contradiction
  rename_i a
  cases ok
  simp only [projectArm,List.length_map]
  cases eq : h w.2 with
  | none =>
    cases k <;> simp [ports]
  | some l =>
    have same := ((agrees ..).mp a.2) l eq
    simp [same]

theorem rows_size {ds d h b k rows cs} (ok : emitRows ds d h b k rows = some cs) :
    cs.length ≤ rows.length * (ports ds k).length := by
  induction rows generalizing cs with
  | nil => cases ok; simp
  | cons w rest ih =>
    obtain ⟨a,p,u⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v,q,rfl⟩ := Option.map_eq_some_iff.mp u
    rw [List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih q) (arm_size p)

structure Plan where
  kind : Kind
  cells : List Cell
  deriving Repr

def Definition.prepare (d : Definition) (ds : Catalog) (h : Head) (b : Bank) :=
  let layout := ds d.owner
  if layout.fields.size = d.first.size then
    let rows := d.rows
    let k := select h rows
    (emitRows ds layout h b k rows).map fun cs => Plan.mk k cs
  else none

def Definition.Typed (d : Definition) (ds : Catalog) (h : Head) (rel : Rel)
    (xs : Args) (k : Kind) (r : Row) :=
  (ds d.owner).fields.size = d.first.size ∧ Chosen h d.rows k ∧
  ∀ w ∈ d.rows, Arm (ds d.owner) h rel xs r w

def Plan.Offers (p : Plan) (xs : Args) (k : Kind) (r : Row) :=
  p.kind = k ∧ ∃ t, (instantiate xs p.cells).masks = some t ∧ Contains t r

theorem Definition.prepared (d : Definition) (ds h b xs k r) :
    (∃ p, d.prepare ds h b = some p ∧ p.Offers xs k r) ↔
    d.Typed ds h (view ds b) xs k r := by
  simp only [prepare,Plan.Offers,principal,Typed]
  split
  next len =>
    simp only [len,true_and,Option.map_eq_some_iff]
    constructor
    · rintro ⟨_,⟨cs,ok,rfl⟩,rfl,acc⟩
      have all := (rows_exact ..).mp ⟨cs,ok,acc⟩
      exact ⟨⟨fun w mem => (all w mem).1,selected ..⟩,fun w mem => (all w mem).2⟩
    · rintro ⟨choice,arms⟩
      obtain ⟨cs,ok,typed⟩ := (rows_exact ds (ds d.owner) h b k d.rows xs r).mpr
        (fun w mem => ⟨choice.1 w mem,arms w mem⟩)
      rw [choice.unique]
      exact ⟨_,⟨_,ok,rfl⟩,rfl,typed⟩
  next bad => simp [bad]

theorem Definition.bounded {d : Definition} {ds h b p} (ok : d.prepare ds h b = some p) :
    p.cells.length ≤ d.rows.length * (ports ds p.kind).length := by
  simp only [prepare] at ok
  split at ok <;> try contradiction
  obtain ⟨cs,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact rows_size hit

end Fresh.Interval.UnionFlow.Returns.Consumer
