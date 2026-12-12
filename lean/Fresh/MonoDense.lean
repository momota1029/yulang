import Fresh.MonoRelocate

namespace Fresh.Mono
open Fresh.Effect.Branch.Regular.Nested.Args.Source
open Link Link.Rec Interval

def Dense.fetch (p : Dense) (pc : Nat) := p.code[pc]?

def Dense.run (p : Dense) (entry depth : Nat) (v : Value) : Outcome Value :=
  match p.entries[entry]? with
  | none => .stuck
  | some a => a.run (fun i x => dispatch p.fetch depth i x []) v

variable {p : Program}

theorem relocate_table {m : Image} {t : Table} (listing : m.code = t.listing)
    (valid : m.Linked) (depth i) (mem : i ∈ m.code.map Prod.fst)
    (x stack) :
    dispatch m.load.fetch depth (m.pc i) x stack =
      (eval t depth i x).bind (resume m.load.fetch stack) := by
  induction depth generalizing i x stack with
  | zero => rw [dispatch]; rfl
  | succ n ih =>
    obtain ⟨⟨i,a⟩,hit,rfl⟩ := List.mem_map.mp mem
    have f : m.load.fetch (m.pc i) = some (a.relocate m.pc) :=
      load_fetch valid hit
    have r := (Index.listing_mem t i a).mp (listing ▸ hit)
    have sub : (a.select x).targets ⊆ m.code.map Prod.fst :=
      fun _ h => valid.2.1 (i,a) hit (selected_targets a x h)
    change dispatch _ _ (m.pc i) _ _ = (eval _ _ i _).bind _
    rw [dispatch]
    simp only [f,relocate_select,eval,r,select_eq]
    cases e : a.select x with
    | ret a => cases stack with
      | nil => rfl
      | cons v s => cases v; rfl
    | call j a =>
      rw [e] at sub
      exact ih j (sub (.head _)) _ _
    | chain j k a =>
      rw [e] at sub
      simp only [Instr.relocate,Instr.run]
      rw [ih j (sub (.head _))]
      cases eval t n j (a.get x) with
      | ok y => exact ih k (sub (.tail _ (.head _))) y stack
      | timeout | stuck => rfl

theorem dense_table {m : Image} {t : Table} (listing : m.code = t.listing)
    (valid : m.Linked) (idx depth v) :
    m.load.run idx depth v =
      match m.entries[idx]? with
      | none => .stuck
      | some a => a.run (eval t depth) v := by
  rw [Dense.run,load_entry]
  cases h : m.entries[idx]? with
  | none => rfl
  | some a =>
    have mem := valid.2.2 a (List.mem_iff_getElem?.mpr ⟨idx,h⟩)
    have run (x) : dispatch m.load.fetch depth (m.pc a.target) x [] =
        eval t depth a.target x := by
      rw [relocate_table listing valid _ _ mem]
      cases eval t depth a.target x <;> rfl
    cases a <;> cases v <;> simp only [Entry.target] at run <;>
      simp only [Option.map_some,Entry.relocate,Entry.run,run]

theorem relocated (valid : p.image.Linked) (depth i) (mem : i ∈ p.image.code.map Prod.fst)
    (x stack) :
    dispatch p.image.load.fetch depth (p.image.pc i) x stack =
      (eval p.code depth i x).bind (resume p.image.load.fetch stack) :=
  relocate_table (t := p.code) rfl valid depth i mem x stack

theorem dense_eq (valid : p.image.Linked) (idx depth v) :
    p.image.load.run idx depth v =
      match p.image.entries[idx]? with
      | none => .stuck
      | some a => a.run (eval p.code depth) v :=
  dense_table (t := p.code) rfl valid idx depth v

end Fresh.Mono
