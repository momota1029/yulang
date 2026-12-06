import Lean

namespace EffectiveTable663

inductive Fixity where
  | prefix | infix | suffix | nullfix
  deriving DecidableEq, Repr

structure Key where
  word : String
  fixity : Fixity
  deriving DecidableEq, Repr

inductive Origin where
  | localDecl (byte : Nat)
  | importedDecl (slot byte : Nat)
  deriving DecidableEq, Repr

structure Capability where
  key : Key
  origin : Origin
  components : List Int
  deriving DecidableEq, Repr

abbrev Table := Key → Option Capability

def empty : Table := fun _ => none

/-- Model the reader's single-fixity inputs after imported entries
are expanded, then local header facts are converted. Empty spellings
fail; conflicts for one fixity leave its first capability intact. -/
def install (t : Table) (c : Capability) : Table :=
  fun k => if k = c.key && (t k).isNone then some c else t k

def assemble (imported localDecls : List Capability) : Option Table :=
  let all := imported ++ localDecls
  if all.any (fun x => x.key.word.isEmpty) then none
  else some (all.foldl install empty)

theorem merge_preserves_existing (t : Table) (c : Capability) (k : Key)
    (has : t k ≠ none) : install t c k = t k := by
  cases i : t k with
  | none => contradiction
  | some v => simp [install,i]

private theorem accumulate_first_lookup (xs : List Capability) (t : Table) (k : Key) :
    (xs.foldl install t) k = (t k).or (xs.find? (·.key == k)) := by
  induction xs generalizing t with
  | nil => cases e : t k <;> simp [e,Option.or]
  | cons c xs ih =>
    rw [List.foldl_cons,ih]
    cases e : t k with
    | some v => simp [install,e,Option.or]
    | none =>
      by_cases h : c.key = k
      · subst k
        simp [install,e,Option.or]
      · have ne : k ≠ c.key := Ne.symm h
        simp [install,e,h,ne,Option.or]

/-- Even though actual trie layout is sorted, each key's capability
and origin are from exactly the first matching declaration fact. -/
theorem exact_effective_lookup (is ls : List Capability) (table : Table)
    (h : assemble is ls = some table) (k : Key) :
    table k = (is ++ ls).find? (·.key == k) := by
  change (if ((is ++ ls).any (fun x => x.key.word.isEmpty)) then none else some ((is ++ ls).foldl install empty)) = some table at h
  split at h
  · contradiction
  · have e := Option.some.inj h
    subst table
    simpa [empty,Option.or] using accumulate_first_lookup (is ++ ls) empty k

theorem chosen_empty_context_stays_empty :
    assemble [] [] = some empty := rfl

theorem exact_imported_site_wins (is ls : List Capability) (table : Table) (k : Key)
    (built : assemble is ls = some table) {c : Capability}
    (first : is.find? (·.key == k) = some c) : table k = some c := by
  rw [exact_effective_lookup _ _ _ built,List.find?_append,first]
  rfl

theorem later_local_fills_different_fixity :
    let pref : Capability := ⟨⟨"render",.prefix⟩,.importedDecl 0 3,[7]⟩
    let suf : Capability := ⟨⟨"render",.suffix⟩,.localDecl 5,[9]⟩
    (assemble [pref] [suf]).map (fun t => (t pref.key,t suf.key)) = some (some pref,some suf) := by
  decide +kernel

theorem neither_one_sided_emptiness_is_enough :
    let c : Capability := ⟨⟨"render",.suffix⟩,.localDecl 5,[9]⟩
    let i := {c with origin := .importedDecl 1 2}
    (assemble [] [c]).map (fun t => t c.key) = some (some c) ∧
    (assemble [i] []).map (fun t => t c.key) = some (some i) := by decide +kernel

end EffectiveTable663

#print axioms EffectiveTable663.merge_preserves_existing
#print axioms EffectiveTable663.exact_effective_lookup
#print axioms EffectiveTable663.chosen_empty_context_stays_empty
#print axioms EffectiveTable663.exact_imported_site_wins
#print axioms EffectiveTable663.later_local_fills_different_fixity
#print axioms EffectiveTable663.neither_one_sided_emptiness_is_enough
