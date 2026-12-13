import Fresh.UnionHeadOrder

/-! Size of an emitted image, before any sharing of equal blocks. Count
    an instruction, a branch-table slot, an entry header, a column header
    and each element of a return mask as one unit each. -/
namespace Fresh.Interval.UnionFlow.Returns
open Specialize (key key_eq requests)

def Block.words : Block → Nat
  | .scalar e | .make _ _ e | .jump _ e | .abort e => 1 + Specialize.words e
  | .read _ => 1
  | .bind _ a b => 1 + a.words + b.words
  | .branch c a b => 1 + Specialize.words c + a.words + b.words
  | .cases _ fs a => 1 + fs.size + a.words

def Entry.words (e : Entry) :=
  1 + e.body.words + (e.outputs.map fun c => 1 + c.2.length).sum

def imageWords (file : Image) := (file.map fun p => p.2.words).sum

theorem mask_words (qs : Nat → Scheme Base) (a : Base) (js : List Nat) :
    ((js.map fun j => (j,bits (qs j) a)).map fun c => 1 + c.2.length).sum ≤ 6 * js.length := by
  induction js with
  | nil => simp
  | cons j js ih =>
    have size : (bits (qs j) a).length ≤ 5 := List.length_filter_le ..
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

def Consistent (d : Defs) (b : Bank) := ∀ i k qs, b i = some (k,qs) → k = (d i).body.place.kind

theorem infer_kind {ds d prev gs b} (aligned : Consistent d prev)
    (ok : infer ds d prev gs = some b) : Consistent d b := by
  induction gs generalizing prev with
  | nil => cases ok; exact aligned
  | cons ids rest ih =>
    obtain ⟨mid,h,t⟩ := Option.bind_eq_some_iff.mp ok
    refine ih ?_ t
    unfold inferGroup checkGroup at h
    dsimp only at h
    split at h
    · cases h
      intro i k qs hit
      dsimp only at hit
      split at hit
      · cases hit; rfl
      exact aligned _ _ _ hit
    contradiction

theorem assembled_keys (ds b d) {xs : List (Nat × Base)} (distinct : xs.Nodup) :
    ((assemble ds b d xs).map Prod.fst).Nodup := by
  induction xs with
  | nil => simp [assemble]
  | cons x xs ih =>
    obtain ⟨i,a⟩ := x
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp distinct
    simp only [assemble,List.filterMap_cons] at ih ⊢
    cases e : instanceOf ds b d i a with
    | none => exact ih rest
    | some value =>
      apply List.nodup_cons.mpr
      refine ⟨?_,ih rest⟩
      intro mem
      obtain ⟨p,hit,eq⟩ := List.mem_map.mp mem
      obtain ⟨⟨j,c⟩,fromXs,inst⟩ := List.mem_filterMap.mp hit
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp inst
      obtain ⟨rfl,rfl⟩ := (key_eq ..).mp eq
      exact fresh fromXs

theorem assembled_words {ds b d} (w : Nat → Nat)
    (cost : ∀ i a e, instanceOf ds b d i a = some e → e.words ≤ w i)
    (xs : List (Nat × Base)) :
    imageWords (assemble ds b d xs) ≤ (xs.map fun p => w p.1).sum := by
  induction xs with
  | nil => simp [imageWords,assemble]
  | cons x xs ih =>
    obtain ⟨i,a⟩ := x
    simp only [imageWords,assemble,List.filterMap_cons,List.map_cons,List.sum_cons] at ih ⊢
    cases h : instanceOf ds b d i a with
    | none => exact Nat.le_trans ih (Nat.le_add_left ..)
    | some e => exact Nat.add_le_add (cost i a e h) ih

namespace Heads

def Raw.nodes : Raw → Nat
  | .scalar e | .make _ _ _ (some e) | .jump _ _ e | .abort _ e => 1 + e.nodes
  | .read _ | .make _ _ _ none => 1
  | .bind a b => 1 + a.nodes + b.nodes
  | .branch _ c a b => 1 + c.nodes + a.nodes + b.nodes
  | .cases _ _ fs a => 1 + fs.size + a.nodes

theorem adapt_lower (s x r a) : lower (adapt s x r a) = lower a := by
  unfold adapt; split <;> rfl

theorem Raw.emitted_size (m s a) : (Returns.lower (lower m s a)).words ≤ 3 * a.nodes := by
  have chunk (e : Expr) : Specialize.words (emit e .ret) ≤ 3 * e.nodes + 1 :=
    Specialize.emitted_size e .ret
  induction a with
  | read => simp [nodes,lower,Returns.lower,Block.words]
  | bind _ _ ia ib =>
    simp only [nodes,lower,Returns.lower,Block.words]
    omega
  | make x owner tag arg =>
    cases arg with
    | none => simp [nodes,lower,Returns.lower,Block.words,Specialize.words]
    | some e =>
      have := chunk e
      simp only [nodes,lower,Returns.lower,Block.words]
      omega
  | branch x c _ _ ia ib =>
    have := chunk c
    simp only [nodes,lower,Returns.lower,Block.words,adapt_lower]
    omega
  | cases x o fs _ ia =>
    simp only [nodes,lower,Returns.lower,Block.words,adapt_lower]
    omega
  | scalar e | jump _ _ e | abort _ e =>
    have := chunk e
    simp only [nodes,lower,Returns.lower,Block.words]
    omega

namespace Source
variable (m : Source)

/-- The bound uses only the source syntax and the width of its
    discovered head. It is independent of the inferred column contents. -/
def allowance (s : Env) (i : Nat) :=
  1 + 3 * (m.defs i).body.nodes + 6 * (ports m.catalog (place s (m.result i)).kind).length

def limit (s : Env) := atoms.length * (m.names.eraseDups.map (m.allowance s)).sum

def Sized (file : Image) :=
  (file.map Prod.fst).Nodup ∧ file.length ≤ atoms.length * m.names.eraseDups.length ∧
    ∃ s, Least m.Rules s ∧ imageWords file ≤ m.limit s

theorem entry_size {s b} (h : m.Rules s) (ok : analyze (m.lower s) = some b)
    (i a e) (hit : instanceOf m.catalog b (m.lower s).defs i a = some e) :
    e.words ≤ m.allowance s i := by
  obtain ⟨⟨k,qs⟩,found,eq⟩ := Option.bind_eq_some_iff.mp hit
  dsimp only at eq
  split at eq <;> try contradiction
  cases eq
  have kind := infer_kind (by intro _ _ _ hx; contradiction) (import_ok ok).2.1 i k qs found
  have mem : i ∈ m.names := declared ok found
  have places := Raw.placed (h i mem).2
  change k = ((m.defs i).body.lower m s).place.kind at kind
  rw [places] at kind
  subst k
  have code := Raw.emitted_size m s (m.defs i).body
  have mask := mask_words qs a (ports m.catalog (place s (m.defs i).body.slot).kind)
  simp only [allowance,result,Entry.words,pack,lower]
  exact Nat.add_le_add (Nat.add_le_add_left code _) mask

theorem size {s file} (least : Least m.Rules s) (built : Returns.compile (m.lower s) = some file) :
    m.Sized file := by
  obtain ⟨b,sol,rfl⟩ := Option.map_eq_some_iff.mp built
  have uniq := (Scc.Program.distinct (m.allowance s) m.names).1
  refine ⟨assembled_keys _ _ _ (Specialize.request_unique uniq),?_,s,least,?_⟩
  · exact Nat.le_trans (List.length_filterMap_le ..)
      (Nat.le_of_eq (Specialize.request_weights (m.allowance s) m.names.eraseDups).2)
  · exact Nat.le_trans (assembled_words _ (m.entry_size least.1 sol) _)
      (Nat.le_of_eq (Specialize.request_weights (m.allowance s) m.names.eraseDups).1)

end Source

end Heads
end Fresh.Interval.UnionFlow.Returns
