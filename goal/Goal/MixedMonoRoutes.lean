import Goal.MixedMonoCoverage

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.MixedMono

open Lexical SharedMonoCoverage

abbrev bank (env : Env) (term : Expr) : Nat := max (Intro.signatureCapacity env.locals) (valueBudget term)
abbrev bodyWidth (env : Env) (e : Expr) := width (bank env e) e

theorem bankEnough (env : Env) (term : Expr) : ∀ s ∈ env.locals, s.parameters ≤ bank env term :=
  fun s h => Nat.le_trans (Intro.le_signatureCapacity s h) (Nat.le_max_left _ _)
abbrev count (env : Env) (rhs : Scheme) (e : Expr) := rhs.parameters+bodyWidth env e

def anchor (env : Env) (rhs : Scheme) (e : Expr) : Ty (Fin (count env rhs e)) .producer :=
  rhs.body.subst (fun _ i => .param (Apply.leftIndex (bodyWidth env e) i))

abbrev build (env : Env) (rhs : Scheme) (e : Expr) (pack : Packet (count env rhs e)) : Scheme :=
  ⟨count env rhs e,rhs.bounds.map (Apply.mapBound (Apply.leftIndex (bodyWidth env e))) ++ pack.bounds,pack.body⟩

def run (env : Env) (rhs : Scheme) (body : Expr) : Option Scheme :=
  match emit env (bank env body) [.mono (anchor env rhs body)] rhs.parameters body with
  | none => none
  | some pack =>
    let result := build env rhs body pack
    if pack.needs.isEmpty && LexicalWitness.hasWitness result then some result else none

theorem run_shape (env : Env) (rhs : Scheme) (body : Expr) (result : Scheme)
    (found : run env rhs body = some result) :
    ∃ pack, emit env (bank env body) [.mono (anchor env rhs body)] rhs.parameters body = some pack ∧
      result = build env rhs body pack ∧ LexicalWitness.hasWitness result = true ∧ pack.needs=[] := by
  unfold run at found
  cases wherePack : emit env (bank env body) [.mono (anchor env rhs body)] rhs.parameters body with
  | none => simp [wherePack] at found
  | some pack =>
    by_cases good : (pack.needs.isEmpty && LexicalWitness.hasWitness (build env rhs body pack)) = true
    · simp [wherePack,good] at found
      subst result
      have unpacked : pack.needs=[] ∧ LexicalWitness.hasWitness (build env rhs body pack) = true := by simpa using good
      exact ⟨pack,rfl,rfl,unpacked.2,unpacked.1⟩
    · simp [wherePack,good] at found

theorem fork_model (env : Env) (rhs : Scheme) (body : Expr) (pack : Packet (count env rhs body))
    (u : MonoTy) (existsModel : (build env rhs body pack).Instance u) :
    ∃ a : Assignment (count env rhs body), Intro.Compatible a ∧
      rhs.Instance ((anchor env rhs body).subst a) ∧ SharedMono.BoundModel a pack.bounds ∧
      u = pack.body.subst a := by
  obtain ⟨a,good,all,rfl⟩ := existsModel
  let move := Apply.leftIndex (n := rhs.parameters) (bodyWidth env body)
  have full : SharedMono.BoundModel a (build env rhs body pack).bounds := fun b h => by cases b <;> exact all _ h
  refine ⟨a,good,?_,fun b h => full b (List.mem_append_right _ h),rfl⟩
  change rhs.Instance ((rhs.body.subst (fun _ i => .param (move i))).subst a)
  rw [Apply.subst_rename]
  refine ⟨fun p i => a p (move i),fun i => good (move i),?_,rfl⟩
  intro b used
  have converted := (Apply.holds_mapBound move a b).mp (full _ (List.mem_append_left _ (List.mem_map_of_mem used)))
  cases b <;> exact converted

theorem run_sound (env : Env) (rhs : Scheme) (body : Expr) (result : Scheme)
    (found : run env rhs body = some result) :
    (∃ t, result.Instance t) ∧ ∀ t, result.Instance t →
      ∃ u, rhs.Instance u ∧ LocalTyping env.enums (SharedMono.scope env u) body t := by
  obtain ⟨pack,built,rfl,witness,empty⟩ := run_shape env rhs body result found
  refine ⟨LexicalWitness.witnessed _ witness,?_⟩
  intro t chosen
  obtain ⟨a,well,inRhs,held,rfl⟩ := fork_model env rhs body pack t chosen
  exact ⟨_,inRhs,emit_sound env _ a well body _ [] _ _ pack (.computed .base) built held (by simp [empty])⟩

theorem run_covers (env : Env) (rhs : Scheme) (body : Expr) (result : Scheme)
    (found : run env rhs body = some result) (host out : MonoTy)
    (val : rhs.Instance host) (typed : LocalTyping env.enums (SharedMono.scope env host) body out) :
    ∃ t, result.Instance t ∧ Subtype t out := by
  obtain ⟨pack,built,rfl,_,empty⟩ := run_shape env rhs body result found
  obtain ⟨a,well,bounds,rfl⟩ := val
  let extra : Assignment (bodyWidth env body) := fun _ _ => .any
  let base := Apply.joinAssignment a extra
  let move := Apply.leftIndex (n := rhs.parameters) (bodyWidth env body)
  have baseOk : Intro.Compatible base := by
    intro i c k q seen
    by_cases low : i.val<rhs.parameters
    · simp [base,Apply.joinAssignment,low] at seen ⊢
      exact well _ c k q seen
    · simp [base,Apply.joinAssignment,low,extra] at seen ⊢
      cases k <;> cases q <;> exact seen
  have baseReads : (fun p i => base p (move i)) = a := Apply.join_left a extra
  have rootSame : (anchor env rhs body).subst base = rhs.body.subst a := by
    change ((rhs.body.subst (fun _ i => .param (move i))).subst base) = _
    rw [Apply.subst_rename,baseReads]
  have keptEq (answer : Assignment (count env rhs body)) (saved : Kept base answer rhs.parameters) :
      (anchor env rhs body).subst answer = (anchor env rhs body).subst base := by
    change ((rhs.body.subst (fun _ i => .param (move i))).subst answer) =
      ((rhs.body.subst (fun _ i => .param (move i))).subst base)
    rw [Apply.subst_rename,Apply.subst_rename]
    congr 1
    funext p i
    exact saved p (move i) i.isLt
  have stable : FrameStability [.mono (anchor env rhs body)] base rhs.parameters := by
    intro left right aL aR t mem
    have eq := Frame.mono.inj (List.mem_singleton.mp mem)
    subst t
    exact (keptEq left aL).trans (keptEq right aR).symm
  have scope : Scope env base [] [.mono (anchor env rhs body)] (SharedMono.scope env (rhs.body.subst a)) := by
    rw [← rootSame]
    exact .computed .base
  obtain ⟨final,model,low⟩ := covers (bank env body) (count env rhs body) (bankEnough env body) typed
    _ [] base rhs.parameters rhs.parameters pack scope (Nat.le_refl _) baseOk stable built True.intro
  refine ⟨pack.body.subst final,⟨final,model.compatible,?_,rfl⟩,low⟩
  have preserved : (fun p i => final p (move i)) = a := by
    rw [← baseReads]
    funext p i
    exact model.kept p (move i) i.isLt
  intro b used
  have membership : Apply.Holds final b := by
    rcases List.mem_append.mp used with earlier | later
    · obtain ⟨old,inOld,rfl⟩ := List.mem_map.mp earlier
      apply (Apply.holds_mapBound move final old).mpr
      rw [preserved]
      cases old <;> exact bounds _ inOld
    · exact model.bounds _ later
  cases b <;> exact membership

def runLexical (env : Env) (term : Expr) : Option Scheme :=
  match emit (n := bodyWidth env term) env (bank env term) [] 0 term with
  | none => none
  | some pack =>
    let result : Scheme := ⟨bodyWidth env term,pack.bounds,pack.body⟩
    if pack.needs.isEmpty && LexicalWitness.hasWitness result then some result else none

theorem runLexical_shape (env : Env) (term : Expr) (result : Scheme)
    (found : runLexical env term = some result) :
    ∃ pack : Packet (bodyWidth env term),
      emit env (bank env term) [] 0 term = some pack ∧
      result = ⟨bodyWidth env term,pack.bounds,pack.body⟩ ∧
      LexicalWitness.hasWitness result = true ∧ pack.needs=[] := by
  unfold runLexical at found
  cases wherePack : emit (n := bodyWidth env term) env (bank env term) [] 0 term with
  | none => simp [wherePack] at found
  | some pack =>
    let chosen : Scheme := ⟨bodyWidth env term,pack.bounds,pack.body⟩
    have seen : (if pack.needs.isEmpty && LexicalWitness.hasWitness chosen then some chosen else none) =
        some result := by simpa only [wherePack] using found
    split at seen
    · rename_i good
      have exactScheme := Option.some.inj seen
      subst result
      have unpacked : pack.needs=[] ∧ LexicalWitness.hasWitness chosen = true := by simpa using good
      exact ⟨pack,rfl,rfl,unpacked.2,unpacked.1⟩
    · contradiction

theorem runLexical_sound (env : Env) (term : Expr) (result : Scheme)
    (found : runLexical env term = some result) :
    (∃ t, result.Instance t) ∧ ∀ t, result.Instance t → Typing env term t := by
  obtain ⟨pack,built,rfl,witness,empty⟩ := runLexical_shape env term result found
  refine ⟨LexicalWitness.witnessed _ witness,?_⟩
  rintro t ⟨a,well,bounds,rfl⟩
  exact emit_sound env (bank env term) a well term [] [] _ 0 pack .base built
    (fun b hb => by cases b <;> exact bounds _ hb) (by simp [empty])

/-- Coverage follows from emission alone. It does not need a solver
success, a source-shape classifier, or a proposed witness. -/
theorem emittedLexical_covers (env : Env) (term : Expr)
    (pack : Packet (bodyWidth env term))
    (built : emit env (bank env term) [] 0 term = some pack)
    (t : MonoTy) (typed : Typing env term t) :
    let result : Scheme := ⟨bodyWidth env term,pack.bounds,pack.body⟩
    ∃ u, result.Instance u ∧ Subtype u t := by
  let base : Assignment (bodyWidth env term) := fun _ _ => .any
  have stable : FrameStability [] base 0 := by intro _ _ _ _ _ absent; simp at absent
  obtain ⟨a,model,low⟩ := covers (bank env term) (bodyWidth env term) (bankEnough env term) typed
    [] [] base 0 0 pack .base (Nat.le_refl _) Intro.anyCompatible stable built True.intro
  exact ⟨pack.body.subst a,⟨a,model.compatible,fun b mem => by cases b <;> exact model.bounds _ mem,rfl⟩,low⟩

theorem runLexical_covers (env : Env) (term : Expr) (result : Scheme) (t : MonoTy)
    (found : runLexical env term = some result) (typed : Typing env term t) :
    ∃ u, result.Instance u ∧ Subtype u t := by
  obtain ⟨pack,built,rfl,_,_⟩ := runLexical_shape env term result found
  exact emittedLexical_covers env term pack built t typed

/-- Budget here is a space allocation computed from the syntax and the
whole scheme, not a solver search cap. -/
abbrev boundedBank (env : Env) (rhs : Scheme) (body : Expr) :=
  max (bank env body) rhs.parameters

abbrev boundedWidth (env : Env) (rhs : Scheme) (body : Expr) :=
  width (boundedBank env rhs body) body

def emitBounded (env : Env) (rhs : Scheme) (body : Expr) :
    Option (Packet (boundedWidth env rhs body)) :=
  emit env (boundedBank env rhs body) [.bounded rhs] 0 body

def runBounded (env : Env) (rhs : Scheme) (body : Expr) : Option Scheme :=
  (emitBounded env rhs body).bind fun pack =>
    let s : Scheme := ⟨boundedWidth env rhs body,pack.bounds,pack.body⟩
    if pack.needs.isEmpty && LexicalWitness.hasWitness s then some s else none

theorem runBounded_shape (env : Env) (rhs : Scheme) (body : Expr) (out : Scheme)
    (hit : runBounded env rhs body = some out) :
    ∃ pack, emitBounded env rhs body = some pack ∧
      out = ⟨boundedWidth env rhs body,pack.bounds,pack.body⟩ ∧
      LexicalWitness.hasWitness out = true ∧ pack.needs = [] := by
  unfold runBounded at hit
  cases made : emitBounded env rhs body with
  | none => simp [made] at hit
  | some pack =>
    simp only [made,Option.bind_some] at hit
    split at hit
    · rename_i checked
      injection hit with correct
      subst out
      obtain ⟨closed,witness⟩ := Bool.and_eq_true_iff.mp checked
      exact ⟨pack,rfl,rfl,witness,List.isEmpty_iff.mp closed⟩
    · contradiction

abbrev boundedCtx (env : Env) (origin : Expr) : List Binding :=
  SharedMono.scopeWith env (.poly origin (env.locals.map Binding.signature))

theorem runBounded_sound (env : Env) (rhs : Scheme) (source body : Expr) (out : Scheme)
    (hit : runBounded env rhs body = some out)
    (rhsSound : ∀ t, rhs.Instance t → Typing env source t) :
    (∃ t, out.Instance t) ∧ ∀ t, out.Instance t → LocalTyping env.enums (boundedCtx env source) body t := by
  obtain ⟨pack,made,rfl,inhabited,closed⟩ := runBounded_shape env rhs body out hit
  refine ⟨LexicalWitness.witnessed _ inhabited,?_⟩
  intro t member
  obtain ⟨assignment,valid,holds,rfl⟩ := member
  have sound : BoundedRoot.Sound (some (source,rhs)) env := by
    intro expr s authorized
    cases authorized
    exact rhsSound
  apply emit_sound_with env (some (source,rhs)) sound _ assignment valid body [.bounded rhs] [] _ 0 pack
    (.bounded rfl .base) made
  · intro b mem
    cases b <;> exact holds _ mem
  · simp [closed]

/-- The scope compiler—not its witness filter—preserves all needed
declarative types, provided the original RHS scheme covers both modes. -/
theorem emittedBounded_covers (env : Env) (rhs : Scheme) (source body : Expr)
    (pack : Packet (boundedWidth env rhs body)) (made : emitBounded env rhs body = some pack)
    (rhsPos : ∀ t, Typing env source t → ∃ u, rhs.Instance u ∧ Subtype u t)
    (rhsNeg : ∀ d, LocalTyping env.enums (env.locals.map Binding.signature) source d →
      ∃ u, rhs.Instance u ∧ Accepts CastTable.empty u d)
    (t : MonoTy) (typed : LocalTyping env.enums (boundedCtx env source) body t) :
    ∃ u, pack.needs = [] ∧ (⟨boundedWidth env rhs body,pack.bounds,pack.body⟩ : Scheme).Instance u ∧ Subtype u t := by
  have coversSource : BoundedRoot.Covers (some (source,rhs)) env := by
    intro e s linked
    cases linked
    exact ⟨rhsPos,rhsNeg⟩
  let base : Assignment (boundedWidth env rhs body) := fun _ _ => .any
  have nonMono : FrameStability [.bounded rhs] base 0 := by
    intro _ _ _ _ _ impossible
    simp at impossible
  have capacity : ∀ s ∈ env.locals, s.parameters≤boundedBank env rhs body :=
    fun s h => Nat.le_trans (bankEnough env body s h) (Nat.le_max_left _ _)
  obtain ⟨a,model,sub⟩ := covers_with (some (source,rhs)) coversSource _ _ capacity typed
    [.bounded rhs] [] base 0 0 pack (.bounded rfl .base) (Nat.le_refl _) Intro.anyCompatible
      nonMono made True.intro
  have empty : pack.needs = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro needed used
    obtain ⟨_,impossible,_⟩ := model.needs needed used
    simp at impossible
  exact ⟨pack.body.subst a,empty,⟨a,model.compatible,fun b mem => by cases b <;> exact model.bounds _ mem,rfl⟩,sub⟩

theorem runBounded_covers (env : Env) (rhs : Scheme) (source body : Expr) (out : Scheme)
    (hit : runBounded env rhs body = some out)
    (rhsPos : ∀ t, Typing env source t → ∃ u, rhs.Instance u ∧ Subtype u t)
    (rhsNeg : ∀ d, LocalTyping env.enums (env.locals.map Binding.signature) source d →
      ∃ u, rhs.Instance u ∧ Accepts CastTable.empty u d)
    (t : MonoTy) (typed : LocalTyping env.enums (boundedCtx env source) body t) :
    ∃ u, out.Instance u ∧ Subtype u t := by
  obtain ⟨pack,made,rfl,_,_⟩ := runBounded_shape env rhs body out hit
  obtain ⟨u,_,model,below⟩ := emittedBounded_covers env rhs source body pack made rhsPos rhsNeg t typed
  exact ⟨u,model,below⟩

#print axioms emitBounded
#print axioms runBounded_sound
#print axioms emittedBounded_covers

end Yulang.Goal.MixedMono
