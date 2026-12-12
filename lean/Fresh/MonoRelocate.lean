import Fresh.MonoMachine

namespace Fresh.Mono
open Fresh.Effect.Branch.Regular.Nested.Args.Source
open Link Link.Rec Interval

/-- Dense position assignment by declaration order. -/
def number (t : Index Nat) (start : Nat) : List (Nat × Code) → Index Nat
  | [] => t
  | (i,_) :: xs => number (t.write i start) (start+1) xs

theorem number_other (xs : List (Nat × Code)) (i : Nat) (h : i ∉ xs.map Prod.fst)
    (t n) : (number t n xs).read i = t.read i := by
  induction xs generalizing t n with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k,_⟩ := x
    simp only [List.map_cons,List.mem_cons,not_or] at h
    rw [number,ih h.2,Index.read_write,ite_eq_right h.1]

theorem numbered (xs : List (Nat × Code)) (nodup : (xs.map Prod.fst).Nodup)
    {i a} (hit : (i,a) ∈ xs) (t n) :
    ∃ j, (number t n xs).read i = some (n+j) ∧ xs[j]? = some (i,a) := by
  induction xs generalizing t n with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨k,b⟩ := x
    rw [List.map_cons,List.nodup_cons] at nodup
    rw [number]
    rcases List.mem_cons.mp hit with eq | here
    · cases eq
      exact ⟨0,by rw [number_other _ _ nodup.1,Index.read_write,ite_eq_left rfl,Nat.add_zero],rfl⟩
    · obtain ⟨j,h,e⟩ := ih nodup.2 here (t.write k n) (n+1)
      exact ⟨j+1,by rwa [show n+(j+1) = n+1+j by omega],e⟩

def Instr.relocate (pc : Nat → Nat) : Instr → Instr
  | .ret a => .ret a
  | .call i a => .call (pc i) a
  | .chain i j a => .chain (pc i) (pc j) a

def Code.relocate (pc : Nat → Nat) : Code → Code
  | .one a => .one (a.relocate pc)
  | .ifZero a b => .ifZero (a.relocate pc) (b.relocate pc)

def Entry.relocate (pc : Nat → Nat) : Entry → Entry
  | .intInt i => .intInt (pc i)
  | .intBool i => .intBool (pc i)
  | .boolInt i => .boolInt (pc i)
  | .boolBool i => .boolBool (pc i)

structure Dense where
  code : Array Code
  entries : Array Entry

/-- The out-of-range sentinel is unreachable on linked images. -/
def Image.pc (m : Image) : Nat → Nat :=
  let t := number .empty 0 m.code
  let sentinel := m.code.length
  fun i => (t.read i).getD sentinel

def Image.load (m : Image) : Dense :=
  let pc := m.pc
  ⟨(m.code.map fun d => d.2.relocate pc).toArray,(m.entries.map (Entry.relocate pc)).toArray⟩

theorem load_fetch {m : Image} (valid : m.Linked) {i a} (hit : (i,a) ∈ m.code) :
    m.load.code[m.pc i]? = some (a.relocate m.pc) := by
  obtain ⟨j,h,k⟩ := numbered m.code valid.1 hit .empty 0
  have pos : m.pc i = j := by simp [Image.pc,h]
  rw [pos]
  simp [Image.load,k]

theorem load_entry (m : Image) (j : Nat) :
    m.load.entries[j]? = m.entries[j]?.map (Entry.relocate m.pc) := by
  simp [Image.load]

theorem relocate_select (b : Code) (pc x) :
    (b.relocate pc).select x = (b.select x).relocate pc := by
  cases b with
  | one => rfl
  | ifZero => rw [Code.relocate,Code.select,Code.select]; split <;> rfl

theorem selected_targets (b : Code) (x) : (b.select x).targets ⊆ b.targets := by
  cases b with
  | one => exact List.Subset.refl _
  | ifZero =>
    rw [Code.select,Code.targets]
    split
    · exact fun _ h => List.mem_append_left _ h
    · exact fun _ h => List.mem_append_right _ h

end Fresh.Mono
