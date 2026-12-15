import Yulang.MemberDeclarations

/-! Name resolution for multi-method implementations. The layout is
determined by the role declaration, independently of impl source order. -/
namespace Yulang.UnifiedInference.DictionaryParameters.Bundle

open FieldInference (Term Layout Slot slot)
open InfiniteOperationalCorrespondence (CoreType)

variable {n : Nat} {Key Atom : Type} {b : Bundle n Key}
  {core : RecursiveExecution.Decls n Key Atom}
  {xs ys : Bodies n Key Atom}
  {program : RecursiveExecution.Program n Key Atom}

private theorem gather_all (map : Std.TreeMap Nat (Term n Key Atom))
    (m : Signature n Key) (ms : List (Signature n Key)) (term : Term n Key Atom)
    (ok : gather map m ms = some term) :
    ∀ s ∈ m :: ms, s.label ∈ map := by
  induction ms generalizing m term with
  | nil =>
    intro s mem
    cases List.mem_singleton.mp mem
    exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (by rw [gather] at ok; rw [ok]; rfl)
  | cons a rest ih =>
    rw [gather] at ok
    obtain ⟨body, found, next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail, sub, _⟩ := Option.bind_eq_some_iff.mp next
    intro s mem
    rcases List.mem_cons.mp mem with rfl | inside
    · exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)
    · exact ih a tail sub s inside

theorem exact_names (ok : b.assemble core xs = some program) :
    (CompanionInference.header core b.owner).map (·.labels) = some b.labels ∧
      b.labels.Nodup ∧ (xs.map Prod.fst).Nodup ∧
      ∀ name, name ∈ b.labels ↔ name ∈ xs.map Prod.fst := by
  unfold assemble at ok
  dsimp only at ok
  split at ok
  · rename_i check
    obtain ⟨head, labels, distinct, count⟩ := check
    obtain ⟨term, found, _⟩ := Option.map_eq_some_iff.mp ok
    have sub : b.labels ⊆ xs.map Prod.fst := by
      intro name mem
      obtain ⟨s, member, rfl⟩ := List.mem_map.mp mem
      exact List.contains_iff_mem.mp (Std.TreeMap.mem_ofList.mp
        (gather_all _ _ _ term found s member))
    refine ⟨head, labels, distinct, fun name => ⟨fun h => sub h, fun mem => ?_⟩⟩
    apply Decidable.byContradiction
    intro missing
    have nodup := List.nodup_cons.mpr ⟨missing, labels⟩
    have bound := nodup.length_le_of_subset (l₂ := xs.map Prod.fst)
      (fun _ h => (List.mem_cons.mp h).elim (fun eq => eq ▸ mem) (fun h => sub h))
    simp [count] at bound
    omega
  · contradiction

private theorem indexed (unique : (xs.map Prod.fst).Nodup) (name : Nat)
    (body : Term n Key Atom) :
    (Std.TreeMap.ofList xs)[name]? = some body ↔ (name, body) ∈ xs := by
  have read {t} (mem : (name,t) ∈ xs) : (Std.TreeMap.ofList xs)[name]? = some t := by
    apply Std.TreeMap.getElem?_ofList_of_mem (by simp : compare name name = .eq) _ mem
    simpa [List.Nodup, List.pairwise_map] using unique
  refine ⟨fun h => ?_, read⟩
  have mem : name ∈ Std.TreeMap.ofList xs := Std.TreeMap.mem_iff_isSome_getElem?.mpr
    (by rw [h]; rfl)
  obtain ⟨⟨x,t⟩, member, eq⟩ := List.mem_map.mp
    (List.contains_iff_mem.mp (Std.TreeMap.mem_ofList.mp mem))
  change x = name at eq
  subst x
  exact Option.some.inj ((read member).symm.trans h) ▸ member

private theorem gather_eq {a d : Std.TreeMap Nat (Term n Key Atom)}
    (same : ∀ name : Nat, a[name]? = d[name]?) (m : Signature n Key) (ms : List (Signature n Key)) :
    gather a m ms = gather d m ms := by
  induction ms generalizing m with
  | nil => exact same _
  | cons s ss ih => rw [gather, gather, same, ih]

theorem reorder (ok : b.assemble core xs = some program) (perm : xs.Perm ys) :
    b.assemble core ys = some program := by
  obtain ⟨head, labels, unique, _⟩ := exact_names ok
  have unique' := (perm.map Prod.fst).nodup_iff.mp unique
  have same (name : Nat) : (Std.TreeMap.ofList xs)[name]? = (Std.TreeMap.ofList ys)[name]? := by
    apply Option.ext
    intro t
    rw [indexed unique, indexed unique', perm.mem_iff]
  unfold assemble at ok ⊢
  dsimp only at ok ⊢
  rw [← gather_eq same, ← perm.length_eq]
  simpa only [head, labels, unique', unique, true_and] using ok

def original {names l name out} :
    Slot names l name out → Term n Key Atom → Option (Term n Key Atom)
  | .last, term => some term
  | .first, .pair t _ => some t
  | .next _ path, .pair _ ts => original path ts
  | _, _ => none

/-- Locate the labeled member in the packed type and layout at once.
The path returned is the one used by the executable field elaborator. -/
theorem locate (ty : Signature n Key → CoreType n Key) (m : Signature n Key)
    (ms : List (Signature n Key)) (s : Signature n Key)
    (unique : ((m :: ms).map Signature.label).Nodup) (mem : s ∈ m :: ms) :
    ∃ path : Slot ((m :: ms).map Signature.label) (pack Signature.layout .pair m ms)
        s.label s.layout,
      slot s.label ((m :: ms).map Signature.label) (pack Signature.layout .pair m ms) =
        some ⟨s.layout,path⟩ ∧
      path.component (pack ty .pair m ms) = some (ty s) ∧
      ∀ {A : Type} (table : Std.TreeMap Nat (Term n Key A)) fields,
        gather table m ms = some fields → original path fields = table[s.label]? := by
  induction ms generalizing m with
  | nil =>
    cases List.mem_singleton.mp mem
    refine ⟨.last, ?_, rfl, fun _ _ h => h.symm⟩
    change slot s.label [s.label] s.layout = some ⟨s.layout,.last⟩
    simp [slot]
  | cons a rest ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp mem with rfl | mem
    · refine ⟨.first, ?_, rfl, ?_⟩
      case refine_2 =>
        intro A table fields built
        rw [gather] at built
        obtain ⟨_, found, more⟩ := Option.bind_eq_some_iff.mp built
        obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp more
        cases Option.some.inj eq
        exact found.symm
      change slot s.label (s.label :: a.label :: rest.map Signature.label)
        (.pair s.layout (pack Signature.layout .pair a rest)) = some ⟨s.layout,.first⟩
      simp [slot]
    · have different : m.label ≠ s.label := fun eq =>
        absent (eq.symm ▸ List.mem_map_of_mem (f := Signature.label) mem)
      obtain ⟨path, found, exactType, exactBody⟩ := ih a tail mem
      refine ⟨.next different path, ?_, exactType, ?_⟩
      case refine_2 =>
        intro A table fields built
        rw [gather] at built
        obtain ⟨_, _, restBuilt⟩ := Option.bind_eq_some_iff.mp built
        obtain ⟨ys, selected, eq⟩ := Option.bind_eq_some_iff.mp restBuilt
        cases Option.some.inj eq
        exact exactBody table ys selected
      change slot s.label (m.label :: a.label :: rest.map Signature.label)
        (.pair m.layout (pack Signature.layout .pair a rest)) =
        some ⟨s.layout,.next different path⟩
      change slot s.label (a.label :: rest.map Signature.label)
        (pack Signature.layout .pair a rest) = some ⟨s.layout,path⟩ at found
      simp only [slot, dite_eq_right different, found, Option.map_some]

/-- The source at the emitted projection path is precisely the body
listed under that method name, before any typing assumption. -/
theorem source_at (ok : b.assemble core xs = some program) :
    ∃ fields, program = .finish (.last (.record b.owner fields)) ∧
      ∀ s ∈ b.methods,
        ∃ path : Slot b.labels (pack Signature.layout .pair b.first (b.second :: b.rest))
            s.label s.layout,
          slot s.label b.labels (pack Signature.layout .pair b.first (b.second :: b.rest)) =
            some ⟨s.layout,path⟩ ∧
          ∀ t, original path fields = some t ↔ (s.label,t) ∈ xs := by
  obtain ⟨_, names, unique, _⟩ := exact_names ok
  unfold assemble at ok
  dsimp only at ok
  split at ok
  · obtain ⟨fields, packed, rfl⟩ := Option.map_eq_some_iff.mp ok
    refine ⟨fields, rfl, ?_⟩
    intro s mem
    obtain ⟨path, found, _, same⟩ :=
      locate (fun _ => .bottom) b.first (b.second :: b.rest) s names mem
    refine ⟨path, found, fun t => ?_⟩
    exact Iff.trans (iff_of_eq (congrArg (· = some t) (same _ _ packed))) (indexed unique _ t)
  · contradiction

end Yulang.UnifiedInference.DictionaryParameters.Bundle
