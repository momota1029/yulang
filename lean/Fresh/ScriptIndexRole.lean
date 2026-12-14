import Fresh.ScriptListIndex
import Fresh.ScriptFoldCheck

/-! §3.2, §6.3. An open Index demand has two inputs and one associated
    value. Close it at the use site. The roles of the arguments must
    remain separate even when the runtime representation is the same. -/
namespace Fresh.Effect.ScriptRows.Index
open Components
open Fold.Report (ClosedEdges send)
variable {α : Type} {n : Nat}

structure Report where
  values : Components.Graph
  rows : Components.Graph
  xs : Nat
  key : Nat
  owner : Nat
  arg : Nat
  item : Nat
  result : Nat
  produce : Nat
  offset : Nat
  partialRow : Nat
  finalRow : Nat

namespace Report
variable (r : Report)

def check := decide (
  r.owner ∈ reachable r.values r.xs ∧ r.owner ∉ reachable r.values r.key ∧
  r.owner ∉ reachable r.values r.item ∧
  r.arg ∈ reachable r.values r.key ∧ r.arg ∉ reachable r.values r.xs ∧
  r.arg ∉ reachable r.values r.item ∧
  r.result ∈ reachable r.values r.item ∧ r.result ∉ reachable r.values r.xs ∧
  r.result ∉ reachable r.values r.key ∧
  r.partialRow ∉ reachable r.rows r.produce ∧ r.partialRow ∉ reachable r.rows r.offset ∧
  r.finalRow ∈ reachable r.rows r.produce ∧ r.finalRow ∈ reachable r.rows r.offset)

abbrev Sub (A B : α → Prop) := ∀ x, A x → B x

/-- The selected dictionary accepts owner and arg and provides item.
    Its associated result never counts as evidence for an input. -/
def accepts (xs key owner arg item out : α → Prop) :=
  ∃ m, ClosedEdges r.values m ∧ Sub xs (m r.xs) ∧ Sub key (m r.key) ∧
    Sub item (m r.item) ∧ Sub (m r.owner) owner ∧ Sub (m r.arg) arg ∧ Sub (m r.result) out

theorem discharge (valid : r.check = true) (xs key owner arg item out : α → Prop) :
    r.accepts xs key owner arg item out ↔ Sub xs owner ∧ Sub key arg ∧ Sub item out := by
  simp only [check,decide_eq_true_eq,reach_exact] at valid
  obtain ⟨a,b,c,d,e,f,g,h,i,_⟩ := valid
  constructor
  · rintro ⟨m,closed,l,rk,v,x,y,z⟩
    exact ⟨fun t ht => x t (send closed a (l t ht)),
           fun t ht => y t (send closed d (rk t ht)),
           fun t ht => z t (send closed g (v t ht))⟩
  · rintro ⟨x,y,z⟩
    let m := fun j t => (Components.Path r.values r.xs j ∧ xs t) ∨
      (Components.Path r.values r.key j ∧ key t) ∨ (Components.Path r.values r.item j ∧ item t)
    refine ⟨m,?_,fun _ v => .inl ⟨.refl,v⟩,fun _ v => .inr (.inl ⟨.refl,v⟩),
      fun _ v => .inr (.inr ⟨.refl,v⟩),?_,?_,?_⟩
    · rintro j k edge t (⟨p,l⟩ | ⟨p,l⟩ | ⟨p,l⟩)
      · exact .inl ⟨p.next edge,l⟩
      · exact .inr (.inl ⟨p.next edge,l⟩)
      · exact .inr (.inr ⟨p.next edge,l⟩)
    · simpa [Sub,m,a,b,c] using x
    · simpa [Sub,m,d,e,f] using y
    · simpa [Sub,m,g,h,i] using z

/-- No existence or uniqueness of an impl is assumed. The catalog is a
    predicate, so clients can compare the *sets* of eligible dictionaries. -/
theorem reopen (valid : r.check = true)
    (catalog : (α → Prop) → (α → Prop) → (α → Prop) → Prop) (xs key out : α → Prop) :
    (∃ u k v, catalog u k v ∧ r.accepts xs key u k v out) ↔
    ∃ u k v, catalog u k v ∧ Sub xs u ∧ Sub key k ∧ Sub v out := by
  simp only [r.discharge valid]

def forced (left right : Row n) (i : Nat) (o : Mark n) :=
  ∀ m, ClosedEdges r.rows m →
    (∀ x, left x → m r.produce (admit .hidden x)) →
    (∀ x, right x → m r.offset (admit .hidden x)) →
    ∃ y, m i y ∧ release y = o

theorem flow (valid : r.check = true) (left right : Row n) :
    (∀ x, ¬r.forced left right r.partialRow x) ∧
    r.forced left right r.finalRow = join left right := by
  simp only [check,decide_eq_true_eq,reach_exact] at valid
  obtain ⟨_,_,_,_,_,_,_,_,_,a,b,c,d⟩ := valid
  have upper (i o) (h : r.forced left right i o) :
      (Components.Path r.rows r.produce i ∧ left o) ∨ (Components.Path r.rows r.offset i ∧ right o) := by
    let m : Nat → Row (n+1) := fun j z =>
      (Components.Path r.rows r.produce j ∧ left (release z)) ∨ (Components.Path r.rows r.offset j ∧ right (release z))
    have closed : ClosedEdges r.rows m := by
      rintro j k edge y (⟨p,v⟩ | ⟨p,v⟩)
      · exact .inl ⟨p.next edge,v⟩
      · exact .inr ⟨p.next edge,v⟩
    obtain ⟨_,ok,rfl⟩ := h m closed (fun _ l => .inl ⟨.refl,by rwa [release_admit]⟩)
      (fun _ v => .inr ⟨.refl,by rwa [release_admit]⟩)
    exact ok
  constructor
  · intro x h
    simpa [a,b] using upper _ x h
  · funext o
    apply propext
    constructor
    · intro h
      simpa [c,d,join] using upper _ o h
    · rintro (h | h) m closed l k
      · exact ⟨_,send closed c (l _ h),release_admit ..⟩
      · exact ⟨_,send closed d (k _ h),release_admit ..⟩

/-- When the receiver and key match the list impl, the remaining
    constraints are exactly the bounds on all strict, possibly fatal reads. -/
theorem list (valid : r.check = true) (xs key owner arg item out : α → Prop)
    (left right target : Row n) :
    (r.accepts xs key owner arg item out ∧
      (∀ o, r.forced left right r.finalRow o → target o)) ↔
    Sub xs owner ∧ Sub key arg ∧ ListFlow.Reads item left right target out := by
  rw [r.discharge valid,(r.flow valid left right).2,ListFlow.read_exact]
  exact ⟨fun ⟨⟨a,b,c⟩,d⟩ => ⟨a,b,c,d⟩,fun ⟨a,b,c,d⟩ => ⟨⟨a,b,c⟩,d⟩⟩

end Report
end Fresh.Effect.ScriptRows.Index
