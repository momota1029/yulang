import Fresh.EffectOpenReduce

/-! A variant row has a unique list of explicit tags. Each field
    projects *all* contributions, even those hidden in the tail. -/
namespace Fresh.Effect.Branch.Open

namespace Ty
def heads : Ty → List String
  | .tagged t _ => [t]
  | .plus l r => l.heads ++ r.heads
  | .fixed d => d.filterMap tag
  | _ => []

def distinct : List String → List String
  | [] => []
  | t :: ts => if t ∈ distinct ts then distinct ts else t :: distinct ts

theorem unique (ts) : (distinct ts).Nodup := by
  induction ts with
  | nil => exact .nil
  | cons t ts ih => rw [distinct]; split <;> simp_all

theorem present (ts t) : t ∈ distinct ts ↔ t ∈ ts := by
  induction ts with
  | nil => rfl
  | cons u ts ih =>
    rw [distinct]
    split
    · rename_i h
      rw [List.mem_cons,← ih]
      exact ⟨Or.inr,fun m => m.elim (fun e => e.symm ▸ h) id⟩
    · simp only [List.mem_cons,ih]

def minus (d : Ty) : List String → Ty
  | [] => d
  | t :: ts => (d.omitTag t).minus ts

theorem omitted (d : Ty) (t θ p) :
    p ∈ (d.omitTag t).read θ ↔ p ∈ d.read θ ∧ tag p ≠ some t := by
  rw [read_omitTag,read,List.mem_filter]
  cases p with
  | tag u x => by_cases e : t = u <;> simp [Pat.pick,tag,e,Ne.symm,eq_comm]
  | _ => simp [Pat.pick,tag]

theorem minus_exact (d : Ty) (ts θ p) : p ∈ (d.minus ts).read θ ↔
    p ∈ d.read θ ∧ ∀ t ∈ ts, tag p ≠ some t := by
  induction ts generalizing d with
  | nil => simp [minus]
  | cons t ts ih => simp only [minus,ih,omitted,List.forall_mem_cons,and_assoc]

end Ty

structure Fields where
  names : List String
  unique : names.Nodup
  payload : String → Ty
  tail : Ty

def fields (d : Ty) : Fields :=
  let x := d.reduce
  let keys := Ty.distinct x.heads
  ⟨keys,Ty.unique _,fun t => x.project t,x.minus keys⟩

theorem payload_exact (d t θ p) :
    p ∈ ((fields d).payload t).read θ ↔ Data.tag t p ∈ d.read θ := by
  simp only [fields,Ty.read_project,Ty.slot_exact,Ty.read_reduce]

theorem tail_exact (d θ p) :
    p ∈ (fields d).tail.read θ ↔
      p ∈ d.read θ ∧ ∀ t ∈ (fields d).names, tag p ≠ some t := by
  simp only [fields,Ty.minus_exact,Ty.read_reduce]

theorem partition (d θ p) : p ∈ d.read θ ↔ p ∈ (fields d).tail.read θ ∨
    ∃ t ∈ (fields d).names, ∃ x ∈ ((fields d).payload t).read θ, p = Data.tag t x := by
  rw [tail_exact]
  constructor
  · intro m
    cases p with
    | tag t x =>
      by_cases h : t ∈ (fields d).names
      · exact .inr ⟨t,h,x,(payload_exact ..).mpr m,rfl⟩
      · exact .inl ⟨m,fun _ e eq => by cases eq; contradiction⟩
    | _ => exact .inl ⟨m,fun _ _ eq => by contradiction⟩
  · rintro (⟨h,_⟩|⟨_,_,_,h,rfl⟩)
    · exact h
    · exact (payload_exact ..).mp h

def together (t : String) (i j : Nat) : Ty := .plus (.tagged t (.var i)) (.tagged t (.var j))

theorem together_exact (t i j) :
    let f := fields (together t i j)
    f.names = [t] ∧ f.payload t = .plus (.var i) (.var j) ∧ f.tail = .fixed [] := by
  simp [fields,together,Ty.reduce,Ty.heads,Ty.distinct,Ty.project,Ty.minus,Ty.omitTag,Ty.union]

end Fresh.Effect.Branch.Open
