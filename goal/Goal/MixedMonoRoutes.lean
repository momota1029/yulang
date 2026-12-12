import Goal.MixedMonoCoverage
import Goal.ExprEquality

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

namespace Yulang.Goal.MixedMono

open Lexical LexicalLocality SharedMono SharedMonoCoverage

/-- Start and size of slots owned by one prepared source packet. All slots
outside the window retain their original identity. No expression is copied. -/
structure OpenTemplate (n : Nat) where
  origin : Nat
  slots : Nat
  packet : Packet n

def compileOpen {n : Nat} (env : Env) (bank : Nat) (frames : List (Frame n))
    (start : Nat) (source : Expr) : Option (OpenTemplate n) :=
  (emit env bank frames start source).map (fun p => ⟨start,width bank source,p⟩)

def relocateOpen {n : Nat} (start amount target : Nat) (room : target+amount≤n)
    (i : Fin n) : Fin n :=
  if owned : start≤i.val ∧ i.val<start+amount then
    ⟨target+(i.val-start),by omega⟩
  else i

def mapOpen {n m : Nat} (move : Fin n → Fin m) (extra : Nat) (old : Packet n) : Packet m :=
  ⟨old.body.subst (fun _ i => .param (move i)),old.bounds.map (Apply.mapBound move),
   old.needs.map fun q => (extra+q.1,q.2.subst (fun _ i => .param (move i)))⟩

/-- A read allocates the whole output/bound/demand packet in one fresh window.
Only unresolved lambda needs are shifted when passing under binders. -/
def OpenTemplate.read {n : Nat} (self : OpenTemplate n) (target extra : Nat) : Option (Packet n) :=
  if room : target+self.slots≤n then
    some (mapOpen (relocateOpen self.origin self.slots target room) extra self.packet)
  else none

/-- Liveness is an ordinary instance with an unobserved result; consuming
the result as a monomorphic binding is deliberately a separate operation. -/
def OpenTemplate.guard {n : Nat} (self : OpenTemplate n) (target extra : Nat) : Option (Packet n) :=
  (self.read target extra).map (fun p => ⟨.unit,p.bounds,p.needs⟩)

theorem mapOpen_body {n m : Nat} (move : Fin n → Fin m) (extra : Nat) (old : Packet n)
    (a : Assignment m) :
    (mapOpen move extra old).body.subst a = old.body.subst (fun p i => a p (move i)) :=
  Apply.subst_rename _ _ _

theorem mapOpen_bounds {n m : Nat} (move : Fin n → Fin m) (extra : Nat) (old : Packet n)
    (a : Assignment m) :
    BoundModel a (mapOpen move extra old).bounds ↔
      BoundModel (fun p i => a p (move i)) old.bounds := by
  constructor
  · intro h b mem
    exact (Apply.holds_mapBound _ _ _).mp (h _ (List.mem_map_of_mem mem))
  · intro h b mem
    obtain ⟨initial,seen,rfl⟩ := List.mem_map.mp mem
    exact (Apply.holds_mapBound _ _ _).mpr (h initial seen)

theorem mapOpen_needs {n m : Nat} (move : Fin n → Fin m)
    (added saved : List Demand) (old : Packet n) (a : Assignment m) :
    (∀ q ∈ (mapOpen move added.length old).needs, Meets a (added++saved) q) ↔
      (∀ q ∈ old.needs, Meets (fun p i => a p (move i)) saved q) := by
  have shiftAt (q : Need n) :
      Meets a (added++saved) (added.length+q.1,q.2.subst (fun _ i => .param (move i))) ↔
        Meets (fun p i => a p (move i)) saved q := by
    rcases q with ⟨j,d⟩
    simp [Meets,List.getElem?_append_right (show added.length ≤ added.length+j by omega),Apply.subst_rename]
  constructor
  · intro h q mem
    exact (shiftAt q).mp (h _ (List.mem_map_of_mem mem))
  · intro h q mem
    obtain ⟨prior,seen,rfl⟩ := List.mem_map.mp mem
    exact (shiftAt prior).mpr (h _ seen)

theorem relocateOpen_prefix {n : Nat} (start amount target : Nat) (room : target+amount≤n)
    (i : Fin n) (lo : i.val<start) :
    relocateOpen start amount target room i = i := by
  simp [relocateOpen,show ¬(start≤i.val ∧ i.val<start+amount) by omega]

theorem install_sourceWindow {n : Nat} (origin amount target : Nat) (room : target+amount≤n)
    (base old : Assignment n) (existsWindow : origin+amount≤n) :
    Agree (fun p i => (insertRead base (fun p (j : Fin amount) => old p
      ⟨origin+j.val,by have _ := j.isLt; omega⟩) target) p
        (relocateOpen origin amount target room i)) old origin amount := by
  intro p i lo hi
  have owned : origin≤i.val ∧ i.val<origin+amount := ⟨lo,hi⟩
  have fresh : target≤target+(i.val-origin) ∧ target+(i.val-origin)<target+amount := by omega
  have dst : relocateOpen origin amount target room i = ⟨target+(i.val-origin),by omega⟩ := by
    unfold relocateOpen
    rw [dite_eq_left owned]
  dsimp only
  rw [dst]
  unfold insertRead
  rw [dite_eq_left fresh]
  dsimp only
  congr 1
  apply Fin.ext
  simp
  omega

theorem restore_owned_agreement {n : Nat} (start amount target : Nat)
    (room : target+amount≤n) (base old : Assignment n) (fits : start+amount≤n)
    (earlier : start≤target) :
    let moved := insertRead base (fun p (j : Fin amount) => old p
      ⟨start+j.val,by have _ := j.isLt; omega⟩) target
    Kept base (fun p i => moved p (relocateOpen start amount target room i)) start ∧
      Agree (fun p i => moved p (relocateOpen start amount target room i)) old start amount := by
  dsimp only
  refine ⟨?_,install_sourceWindow start amount target room base old fits⟩
  intro p i held
  dsimp only
  rw [relocateOpen_prefix start amount target room i held]
  exact (insert_kept base _ target start earlier p i held)

/-- Give the source packet exactly the model seen by its renamed instance.
The lexical frame remains in its original context; only variable-slot
assignments and outstanding lambda demands are pulled back. -/
theorem readOpen_sound {n : Nat} (env : Env) (root : BoundedRoot)
    (licensed : root.Sound env) (bank : Nat) (frames : List (Frame n))
    (ctx : List Binding) (base a : Assignment n) (start target : Nat)
    (saved added : List Demand) (source : Expr) (initial : Packet n)
    (room : target+width bank source≤n) (prefixKept : Kept base a start)
    (stable : FrameStability frames base start)
    (scope : ScopeAt env root base saved frames ctx)
    (compiled : emit env bank frames start source = some initial) :
    let read := mapOpen (relocateOpen start (width bank source) target room) added.length initial
    Intro.Compatible a → BoundModel a read.bounds →
    (∀ need ∈ read.needs, Meets a (added++saved) need) →
    LocalTyping env.enums ctx source (read.body.subst a) := by
  dsimp only
  let move := relocateOpen start (width bank source) target room
  let pulled : Assignment n := fun p i => a p (move i)
  intro compatible bounds needs
  have lower : Kept base pulled start := by
    intro p i lo
    change a p (move i) = base p i
    dsimp [move]
    rw [relocateOpen_prefix start (width bank source) target room i lo]
    exact prefixKept p i lo
  have oldScope := scope.interpret_eq (stable base pulled (fun _ _ _ => rfl) lower)
  rw [mapOpen_body]
  exact emit_sound_with env root licensed bank pulled (fun i => compatible (move i)) source
    frames saved ctx start initial oldScope compiled
    ((mapOpen_bounds move added.length initial a).mp bounds)
    ((mapOpen_needs move added saved initial a).mp needs)

/-- Conversely, every source producer type has a relocated instance below it.
Installation changes only the destination window, hence preserves every
earlier result, not just the binding's own lexical prefix. -/
theorem readOpen_covers_result {n : Nat} {env : Env} (root : BoundedRoot)
    (licensed : root.Covers env) (bank : Nat) (capacity : ∀ s ∈ env.locals, s.parameters≤bank)
    (frames : List (Frame n)) (ctx : List Binding) (base current : Assignment n)
    (start target : Nat) (saved added : List Demand) (source : Expr) (initial : Packet n)
    (room : target+width bank source≤n) (before : start≤target)
    (baseOK : Intro.Compatible base) (currentOK : Intro.Compatible current)
    (currentKept : Kept base current start) (stable : FrameStability frames base start)
    (scope : ScopeAt env root base saved frames ctx)
    (compiled : emit env bank frames start source = some initial)
    {p : Polarity} (out : Ty Empty p) (typed : LocalTyping env.enums ctx source out)
    (admissible : match p with
      | .producer => True
      | .demand => tailInput (frames.map Frame.isInput) source = false) :
    let read := mapOpen (relocateOpen start (width bank source) target room) added.length initial
    ∃ a, Model current a target read (added++saved) ∧ Result a read out := by
  obtain ⟨old,prior,low⟩ := covers_with root licensed bank n capacity typed
    frames saved base start start initial scope (Nat.le_refl _) baseOK stable compiled (by cases p <;> exact admissible)
  let count := width bank source
  have fits : start+count≤n := by dsimp [count]; omega
  let data : Assignment count := fun p j => old p ⟨start+j.val,by have _ := j.isLt; omega⟩
  let placed : Assignment n := insertRead current data target
  let move := relocateOpen start count target room
  let pulled : Assignment n := fun p i => placed p (move i)
  have priorCompatible : Intro.Compatible data := fun j => prior.compatible ⟨start+j.val,by have _ := j.isLt; omega⟩
  have compatible := insert_ok current data target currentOK priorCompatible
  have kept : Kept current placed target := insert_kept current data target target (Nat.le_refl _)
  have ⟨keptPrefix,sameOwned⟩ := restore_owned_agreement start count target room current old fits before
  have pulledPrefix : Kept base pulled start := by
    intro p i lo
    exact (keptPrefix p i lo).trans (currentKept p i lo)
  have same := locality env bank capacity old pulled source frames start initial compiled
    (stable old pulled prior.kept pulledPrefix) (fun p i lo hi => (sameOwned p i lo hi).symm)
  have pulledModel := transfer prior (fun i => compatible (move i)) pulledPrefix same
  refine ⟨placed,⟨compatible,?_,kept,?_⟩,?_⟩
  · exact (mapOpen_bounds move added.length initial placed).mpr pulledModel.bounds
  · exact (mapOpen_needs move added saved initial placed).mpr pulledModel.needs
  · cases p with
    | producer =>
      change Subtype ((mapOpen move added.length initial).body.subst placed) out
      rw [mapOpen_body]
      change Subtype (initial.body.subst pulled) out
      rw [← same.result]
      exact low
    | demand =>
      change Accepts CastTable.empty ((mapOpen move added.length initial).body.subst placed) out
      rw [mapOpen_body]
      change Accepts CastTable.empty (initial.body.subst pulled) out
      rw [← same.result]
      exact low


/-- A value let has exactly two obligations: a live RHS, and a body typed
with the corresponding polymorphic binding. This includes source derivations
that happened to choose the more restrictive mono rule for a value. -/
theorem valueLet_open_parts (enums : List EnumDecl) (ctx : List Binding)
    (rhs body : Expr) (isValue : rhs.isValue = true) {p : Polarity} (t : Ty Empty p) :
    LocalTyping enums ctx (.letE rhs body) t ↔
      (∃ u : MonoTy, LocalTyping enums ctx rhs u) ∧
        LocalTyping enums (.poly rhs ctx::ctx) body t := by
  constructor
  · intro checked
    have main : ∀ {q} {u : Ty Empty q}, LocalTyping enums ctx (.letE rhs body) u →
        (∃ v : MonoTy, LocalTyping enums ctx rhs v) ∧ LocalTyping enums (.poly rhs ctx::ctx) body u := by
      intro q u typed
      let View (scope : List Binding) (term : Expr) {q : Polarity} (u : Ty Empty q) : Prop :=
        scope = ctx → term = .letE rhs body →
          (∃ v : MonoTy, LocalTyping enums ctx rhs v) ∧ LocalTyping enums (.poly rhs ctx::ctx) body u
      apply LocalTyping.rec (motive_1 := fun scope term {_} u _ => View scope term u)
        (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
        (motive_4 := fun _ _ _ _ _ => True) (t := typed) <;> try (intros; exact True.intro)
      case letValue =>
        intro _ scope source _ term _ val lhs tbody _ _ here eq
        obtain ⟨rfl,rfl⟩ := Expr.letE.inj eq
        subst scope
        exact ⟨⟨_,lhs⟩,tbody⟩
      case letMono =>
        intro _ scope source _ term _ lhs tbody _ _ here eq
        obtain ⟨rfl,rfl⟩ := Expr.letE.inj eq
        subst scope
        refine ⟨⟨_,lhs⟩,?_⟩
        apply LiteralLet.transport tbody (.cons (.direct ?_) (LiteralLet.sameContext _ _))
        intro _ _ _ _ found instanceAt
        cases instanceAt
        exact LocalTyping.var found (BindingTyping.poly lhs)
      case subsume =>
        intro _ _ _ _ _ le ih same form
        exact ⟨(ih same form).1,LocalTyping.subsume (ih same form).2 le⟩
      case check =>
        intro _ _ _ _ _ le ih same form
        exact ⟨(ih same form).1,LocalTyping.check (ih same form).2 le⟩
      all_goals simp [View]
    exact main checked
  · rintro ⟨⟨u,lhs⟩,tbody⟩
    exact LocalTyping.letValue isValue lhs tbody

/-- The direct compile boundary relates the guard for the original
(unexpanded) RHS to declarative liveness. In particular an unused let
still checks every RHS bound and pending demand. -/
theorem openGuard_iff_live {n : Nat} {env : Env} (root : BoundedRoot)
    (isSound : root.Sound env) (isComplete : root.Covers env)
    (bank : Nat) (capacity : ∀ s ∈ env.locals, s.parameters≤bank)
    (frames : List (Frame n)) (ctx : List Binding) (base current : Assignment n)
    (start target : Nat) (saved added : List Demand) (source : Expr) (initial : Packet n)
    (room : target+width bank source≤n) (before : start≤target)
    (baseOK : Intro.Compatible base) (currentOK : Intro.Compatible current)
    (currentKept : Kept base current start) (stable : FrameStability frames base start)
    (scope : ScopeAt env root base saved frames ctx)
    (compiled : emit env bank frames start source = some initial) :
    let read := mapOpen (relocateOpen start (width bank source) target room) added.length initial
    let guard : Packet n := ⟨.unit,read.bounds,read.needs⟩
    (∃ a, Model current a target guard (added++saved)) ↔
      ∃ t : MonoTy, LocalTyping env.enums ctx source t := by
  dsimp only
  constructor
  · rintro ⟨a,checked⟩
    have keep : Kept base a start := kept_trans currentKept checked.kept before
    exact ⟨_,readOpen_sound env root isSound bank frames ctx base a start target saved added source initial
      room keep stable scope compiled checked.compatible checked.bounds checked.needs⟩
  · rintro ⟨t,typed⟩
    obtain ⟨a,checked,_⟩ := readOpen_covers_result root isComplete bank capacity frames ctx base current start target
      saved added source initial room before baseOK currentOK currentKept stable scope compiled t typed True.intro
    exact ⟨a,⟨checked.compatible,checked.bounds,checked.kept,checked.needs⟩⟩


/-- Another allocation can change arbitrary later slots without altering an
existing read, as long as it leaves the lexical prefix and that read's
owned block alone. This is about the actual source compiler, not an
assumed graph dependency list. -/
theorem readOpen_locality {n : Nat} (env : Env) (bank : Nat)
    (capacity : ∀ s ∈ env.locals, s.parameters≤bank)
    (frames : List (Frame n)) (base a b : Assignment n) (start target extra : Nat)
    (source : Expr) (initial : Packet n) (room : target+width bank source≤n)
    (stable : FrameStability frames base start)
    (fixedA : Kept base a start) (fixedB : Kept base b start)
    (agree : Agree a b target (width bank source))
    (compiled : emit env bank frames start source = some initial) :
    InterpretEq a b (mapOpen (relocateOpen start (width bank source) target room) extra initial) := by
  let move := relocateOpen start (width bank source) target room
  let left : Assignment n := fun p i => a p (move i)
  let right : Assignment n := fun p i => b p (move i)
  have leftFixed : Kept base left start := by
    intro p i lo
    change a p (relocateOpen start (width bank source) target room i) = base p i
    rw [relocateOpen_prefix start (width bank source) target room i lo]
    exact fixedA p i lo
  have rightFixed : Kept base right start := by
    intro p i lo
    change b p (relocateOpen start (width bank source) target room i) = base p i
    rw [relocateOpen_prefix start (width bank source) target room i lo]
    exact fixedB p i lo
  have same : Agree left right start (width bank source) := by
    intro p i lo hi
    have owned : start≤i.val ∧ i.val<start+width bank source := ⟨lo,hi⟩
    change a p (move i) = b p (move i)
    apply agree
    all_goals dsimp [move,relocateOpen]; rw [dite_eq_left owned]
    · change target≤target+(i.val-start)
      omega
    · change target+(i.val-start)<target+width bank source
      omega
  have eq := locality env bank capacity left right source frames start initial compiled
    (stable left right leftFixed rightFixed) same
  refine ⟨?_,?_,?_⟩
  · rw [mapOpen_body,mapOpen_body]
    exact eq.result
  · intro c seen
    obtain ⟨old,used,rfl⟩ := List.mem_map.mp seen
    exact (Apply.holds_mapBound move a old).trans
      ((eq.constraints old used).trans (Apply.holds_mapBound move b old).symm)
  · intro q seen
    obtain ⟨old,used,rfl⟩ := List.mem_map.mp seen
    simp only [Apply.subst_rename]
    exact eq.demands old used

/-- Some copies are liveness-only; discarding their result is sound,
but it never drops a constraint, or equates distinct consumed reads. -/
def maskOpen {n : Nat} (consumed : Bool) (p : Packet n) : Packet n :=
  ⟨if consumed then p.body else .unit,p.bounds,p.needs⟩

theorem maskOpen_locality {n : Nat} {a b : Assignment n} {packet : Packet n}
    (seen : InterpretEq a b packet) (consumed : Bool) : InterpretEq a b (maskOpen consumed packet) := by
  refine ⟨?_,seen.constraints,seen.demands⟩
  cases consumed
  · rfl
  · exact seen.result

/-- A binder is visited once. Its site recipe says how many lambda binders
intervene and whether that occurrence consumes the produced type.
Slots are allocated consecutively, with one capacity check for the list.
Even unused binding frames request a separate guard site. -/
def OpenTemplate.layout {n : Nat} (self : OpenTemplate n) (start : Nat) :
    (sites : List (Nat × Bool)) → start+self.slots*sites.length≤n → List (Packet n)
  | [],_ => []
  | (extra,consume)::more,room =>
    let move := relocateOpen self.origin self.slots start
      (show start+self.slots≤n by simp [Nat.mul_succ] at room; omega)
    maskOpen consume (mapOpen move extra self.packet) ::
      self.layout (start+self.slots) more (by simp [Nat.mul_succ] at room; omega)
termination_by structural sites _ => sites

def OpenTemplate.layoutChecked {n : Nat} (self : OpenTemplate n) (start : Nat)
    (sites : List (Nat × Bool)) : Option (List (Packet n)) :=
  if room : start+self.slots*sites.length≤n then some (self.layout start sites room) else none

structure OpenObservation where
  added : List Demand
  result : Option MonoTy

def OpenObservation.recipe (s : OpenObservation) : Nat × Bool :=
  (s.added.length,s.result.isSome)

def OpenObservation.sourceOK (env : Env) (ctx : List Binding) (rhs : Expr) (site : OpenObservation) : Prop :=
  match site.result with
  | none => ∃ u : MonoTy, LocalTyping env.enums ctx rhs u
  | some t => LocalTyping env.enums ctx rhs t

def OpenObservation.packetOK {n : Nat} (a : Assignment n) (saved : List Demand)
    (site : OpenObservation) (packet : Packet n) : Prop :=
  BoundModel a packet.bounds ∧ (∀ q ∈ packet.needs, Meets a (site.added++saved) q) ∧
    (match site.result with | none => True | some out => Subtype (packet.body.subst a) out)

def BatchOK {n : Nat} (a : Assignment n) (saved : List Demand) :
    List OpenObservation → List (Packet n) → Prop
  | [],[] => True
  | s::ss,p::ps => s.packetOK a saved p ∧ BatchOK a saved ss ps
  | _,_ => False

theorem layout_length {n : Nat} (self : OpenTemplate n) (start : Nat)
    (sites : List (Nat × Bool)) (room : start+self.slots*sites.length≤n) :
    (self.layout start sites room).length = sites.length := by
  induction sites generalizing start with
  | nil => rfl
  | cons s ss ih =>
    rcases s with ⟨extra,consume⟩
    simp [OpenTemplate.layout,ih]

/-- Simultaneously replace any finite number of source reads (or erased
checks) of a compiled RHS by one allocation plan. Different sites can sit
under different added lambdas. Their local constraints remain independent
while the captured prefix is identical. The final assignment preserves
every earlier slot, including unrelated mono producers. -/
theorem layout_exact_source {n : Nat} {env : Env} (root : BoundedRoot)
    (isSound : root.Sound env) (isComplete : root.Covers env)
    (bank : Nat) (capacity : ∀ s ∈ env.locals, s.parameters≤bank)
    (frames : List (Frame n)) (ctx : List Binding) (base current : Assignment n)
    (start target : Nat) (saved : List Demand) (source : Expr) (initial : Packet n)
    (before : start≤target)
    (baseOK : Intro.Compatible base) (currentOK : Intro.Compatible current)
    (currentKept : Kept base current start) (stable : FrameStability frames base start)
    (scope : ScopeAt env root base saved frames ctx)
    (compiled : emit env bank frames start source = some initial)
    (sites : List OpenObservation)
    (room : target+width bank source*(sites.map OpenObservation.recipe).length≤n) :
    let recipe : OpenTemplate n := ⟨start,width bank source,initial⟩
    (∃ a : Assignment n, Intro.Compatible a ∧ Kept current a target ∧
      BatchOK a saved sites (recipe.layout target (sites.map OpenObservation.recipe) room)) ↔
      ∀ q ∈ sites, OpenObservation.sourceOK env ctx source q := by
  induction sites generalizing target current with
  | nil =>
    constructor
    · simp
    · intro _
      exact ⟨current,currentOK,fun _ _ _ => rfl,True.intro⟩
  | cons site rest ih =>
    let w := width bank source
    have single : target+w≤n := by
      simp [List.length_map,Nat.mul_succ] at room
      omega
    have tailFits : (target+w)+w*(rest.map OpenObservation.recipe).length≤n := by
      simp [List.length_map,Nat.mul_succ,w] at room ⊢
      omega
    let template : OpenTemplate n := ⟨start,w,initial⟩
    let read := mapOpen (relocateOpen start w target single) site.added.length initial
    let head := maskOpen site.result.isSome read
    let tail := template.layout (target+w) (rest.map OpenObservation.recipe) tailFits
    change (∃ a : Assignment n, Intro.Compatible a ∧ Kept current a target ∧
      BatchOK a saved (site::rest) (head::tail)) ↔ _
    constructor
    · rintro ⟨a,ok,preserve,checked,remaining⟩ q present
      have fixed := kept_trans currentKept preserve before
      have typed := readOpen_sound env root isSound bank frames ctx base a start target saved site.added
        source initial single fixed stable scope compiled ok checked.1 checked.2.1
      rcases List.mem_cons.mp present with belongsHere | later
      · subst q
        cases h : site.result with
        | none =>
          simp only [OpenObservation.sourceOK,h]
          exact ⟨_,typed⟩
        | some out =>
          simp only [OpenObservation.sourceOK,h]
          have lower : Subtype (read.body.subst a) out := by
            simpa [OpenObservation.packetOK,head,maskOpen,h] using checked.2.2
          exact LocalTyping.subsume typed lower
      · have tailEarlier : start≤target+w := by omega
        exact (ih a (target+w) tailEarlier ok fixed tailFits).mp
          ⟨a,ok,fun _ _ _ => rfl,remaining⟩ q later
    · intro each
      have one := each site List.mem_cons_self
      have canType : ∃ u : MonoTy, LocalTyping env.enums ctx source u ∧
          (match site.result with | none => True | some t => u=t) := by
        cases h : site.result with
        | none =>
          simp only [OpenObservation.sourceOK,h] at one
          obtain ⟨u,typed⟩ := one
          exact ⟨u,typed,True.intro⟩
        | some u =>
          simp only [OpenObservation.sourceOK,h] at one
          exact ⟨u,one,rfl⟩
      obtain ⟨u,typed,expected⟩ := canType
      obtain ⟨a,first,lower⟩ := readOpen_covers_result root isComplete bank capacity frames ctx base current
        start target saved site.added source initial single before baseOK currentOK currentKept stable scope compiled
        u typed True.intro
      have fixed := kept_trans currentKept first.kept before
      have tailEarlier : start≤target+w := by omega
      obtain ⟨b,ok,preserved,remaining⟩ := (ih a (target+w) tailEarlier first.compatible fixed tailFits).mpr
        (fun q h => each q (List.mem_cons_of_mem _ h))
      have bothFixed : Kept base b start := kept_trans fixed preserved tailEarlier
      have bothKept : Kept current b target := kept_trans first.kept preserved (by omega)
      have exactRead := readOpen_locality env bank capacity frames base a b start target site.added.length
        source initial single stable fixed bothFixed (fun p i _ hi => (preserved p i hi).symm) compiled
      have final : Model current b target read (site.added++saved) := transfer first ok bothKept exactRead
      refine ⟨b,ok,bothKept,⟨final.bounds,final.needs,?_⟩,remaining⟩
      cases h : site.result with
      | none => exact True.intro
      | some out =>
        change Subtype (head.body.subst b) out
        have sameOut : u=out := by simpa only [h] using expected
        have unfoldHead : head.body = read.body := by simp [head,maskOpen,h]
        rw [← sameOut,unfoldHead,← exactRead.result]
        exact lower

/-- A real read is already the liveness guard for its own template. This
uses the same assignment and the same bound rows, even for a read under
extra lambdas: only the indices of the outstanding captured demands have
moved. In particular this does not identify two requested output types. -/
theorem mapOpen_read_iff_guard {n m : Nat} (move : Fin n → Fin m)
    (saved added : List Demand) (old : Packet n)
    (base a : Assignment m) (target : Nat) :
    let read := mapOpen move added.length old
    let original := mapOpen move 0 old
    let guard : Packet m := ⟨.unit,original.bounds,original.needs⟩
    Model base a target read (added++saved) ↔ Model base a target guard saved := by
  dsimp only
  have Captured :
      (∀ need ∈ (mapOpen move added.length old).needs, Meets a (added++saved) need) ↔
        ∀ need ∈ (mapOpen move 0 old).needs, Meets a saved need := by
    refine (mapOpen_needs move added saved old a).trans ?_
    simpa only [List.length_nil, List.nil_append] using
      (mapOpen_needs move [] saved old a).symm
  constructor
  · intro h
    exact ⟨h.compatible,h.bounds,h.kept,Captured.mp h.needs⟩
  · intro h
    exact ⟨h.compatible,h.bounds,h.kept,Captured.mpr h.needs⟩



/-- Keep separately observed uses. An erased liveness check can use any one
of them as its witness; with no observed use it needs one private check. -/
def compactOpenSites {α : Type} (used : α → Bool) (sites : List α) : List α :=
  let reads := sites.filter used
  if reads.isEmpty then sites.take 1 else reads

theorem compactOpenSites_map {α β : Type} (f : α → β) (used : β → Bool) (sites : List α) :
    (compactOpenSites (used ∘ f) sites).map f = compactOpenSites used (sites.map f) := by
  rw [compactOpenSites,compactOpenSites,List.filter_map,List.isEmpty_map]
  split <;> simp [List.map_take]

/-- For exactly one prepared RHS in exactly one captured context, one live
read witnesses the same guard even under different added lambda binders.
No two consumed reads are merged, and a completely unused RHS is checked. -/
theorem compactOpenSites_source (env : Env) (ctx : List Binding) (rhs : Expr)
    (sites : List OpenObservation) :
    (∀ q ∈ compactOpenSites (fun s => s.result.isSome) sites, q.sourceOK env ctx rhs) ↔
      ∀ q ∈ sites, q.sourceOK env ctx rhs := by
  let used : OpenObservation → Bool := fun s => s.result.isSome
  change (∀ q ∈ compactOpenSites used sites, q.sourceOK env ctx rhs) ↔ _
  cases sites with
  | nil => simp [compactOpenSites]
  | cons hd tl =>
    let xs := hd::tl
    change (∀ q ∈ compactOpenSites used xs, q.sourceOK env ctx rhs) ↔
      ∀ q ∈ xs, q.sourceOK env ctx rhs
    by_cases empty : xs.filter used = []
    · have noRead (q : OpenObservation) (seen : q ∈ xs) : q.result = none := by
        cases r : q.result with
        | none => rfl
        | some out =>
          have keep : q ∈ xs.filter used := List.mem_filter.mpr ⟨seen,by simp [used,r]⟩
          simp [empty] at keep
      have onlyOne : compactOpenSites used xs = [hd] := by simp [compactOpenSites,empty,xs]
      rw [onlyOne]
      constructor
      · intro check q member
        have live := check hd List.mem_cons_self
        simpa only [OpenObservation.sourceOK,noRead q member] using
          (show ∃ t : MonoTy, LocalTyping env.enums ctx rhs t from by
            simpa only [OpenObservation.sourceOK,noRead hd List.mem_cons_self] using live)
      · intro check q h
        have same : q = hd := List.mem_singleton.mp h
        subst q
        exact check hd List.mem_cons_self
    · have notEmpty : (xs.filter used).isEmpty = false := by
        cases asList : xs.filter used with
        | nil => exact False.elim (empty asList)
        | cons _ _ => rfl
      have exactlyReads : compactOpenSites used xs = xs.filter used := by
        simp [compactOpenSites,notEmpty]
      rw [exactlyReads]
      constructor
      · intro check q member
        cases answer : q.result with
        | some t => exact check q (List.mem_filter.mpr ⟨member,by simp [used,answer]⟩)
        | none =>
          obtain ⟨reader,rest,first⟩ := List.exists_cons_of_ne_nil empty
          have found : reader ∈ xs.filter used := by rw [first]; exact List.mem_cons_self
          have consumed := (List.mem_filter.mp found).2
          cases read : reader.result with
          | none => simp [used,read] at consumed
          | some t =>
            have typed := check reader found
            simp only [OpenObservation.sourceOK,read] at typed
            simpa only [OpenObservation.sourceOK,answer] using
              (show ∃ u : MonoTy, LocalTyping env.enums ctx rhs u from ⟨t,typed⟩)
      · intro check q seen
        exact check q (List.mem_filter.mp seen).1

def OpenTemplate.layoutCompactChecked {n : Nat} (self : OpenTemplate n) (start : Nat)
    (sites : List (Nat × Bool)) : Option (List (Packet n)) :=
  self.layoutChecked start (compactOpenSites Prod.snd sites)

theorem layoutCompact_exact_source {n : Nat} {env : Env} (root : BoundedRoot)
    (isSound : root.Sound env) (isComplete : root.Covers env)
    (bank : Nat) (capacity : ∀ s ∈ env.locals, s.parameters≤bank)
    (frames : List (Frame n)) (ctx : List Binding) (base current : Assignment n)
    (start target : Nat) (saved : List Demand) (source : Expr) (initial : Packet n)
    (before : start≤target)
    (baseOK : Intro.Compatible base) (currentOK : Intro.Compatible current)
    (currentKept : Kept base current start) (stable : FrameStability frames base start)
    (scope : ScopeAt env root base saved frames ctx)
    (compiled : emit env bank frames start source = some initial)
    (sites : List OpenObservation)
    (room : target+width bank source*
      ((compactOpenSites (fun s => s.result.isSome) sites).map OpenObservation.recipe).length≤n) :
    let recipe : OpenTemplate n := ⟨start,width bank source,initial⟩
    let observed := compactOpenSites (fun s => s.result.isSome) sites
    let packets := recipe.layout target (observed.map OpenObservation.recipe) room
    recipe.layoutCompactChecked target (sites.map OpenObservation.recipe) = some packets ∧
      ((∃ a : Assignment n, Intro.Compatible a ∧ Kept current a target ∧
        BatchOK a saved observed packets) ↔ ∀ q ∈ sites, q.sourceOK env ctx source) := by
  dsimp only
  constructor
  · have preservesRecipe := compactOpenSites_map OpenObservation.recipe
      (Prod.snd : Nat × Bool → Bool) sites
    unfold OpenTemplate.layoutCompactChecked OpenTemplate.layoutChecked
    rw [← preservesRecipe]
    exact dite_eq_left room
  · exact (layout_exact_source root isSound isComplete bank capacity frames ctx base current
      start target saved source initial before baseOK currentOK currentKept stable scope compiled _ room).trans
      (compactOpenSites_source env ctx source sites)


end Yulang.Goal.MixedMono


namespace Yulang.Goal.MixedMono


open Lexical

namespace Reemit

abbrev ty {n : Nat} (move : Fin n → Fin n) {p : Polarity} (t : Ty (Fin n) p) :=
  t.subst (fun _ i => .param (move i))
abbrev rowTy {n : Nat} (move : Fin n → Fin n) {p : Polarity} (t : RecordTy (Fin n) p) :=
  t.subst (fun _ i => .param (move i))

def need {n : Nat} (move : Fin n → Fin n) (k : Need n) : Need n := (k.1,ty move k.2)
def frame {n : Nat} (move : Fin n → Fin n) : Frame n → Frame n
  | .mono t => .mono (ty move t)
  | .input k => .input k
  | .encoded s => .encoded s
  | .bounded s => .bounded s
  | .captured k j => .captured k j

def packet {n : Nat} (move : Fin n → Fin n) (p : Packet n) : Packet n :=
  ⟨ty move p.body,p.bounds.map (Apply.mapBound move),p.needs.map (need move)⟩

def rows {n : Nat} (move : Fin n → Fin n) (p : RowPacket n) : RowPacket n :=
  ⟨rowTy move p.shape,p.bounds.map (Apply.mapBound move),p.needs.map (need move)⟩

def Window {n : Nat} (move : Fin n → Fin n) (a b w : Nat) : Prop :=
  ∀ i : Fin n, a ≤ i.val → i.val < a+w → (move i).val+a=i.val+b

theorem subWindow {n : Nat} {move : Fin n → Fin n} {a b w : Nat}
    (main : Window move a b w) (skip small : Nat) (fits : skip+small≤w) :
    Window move (a+skip) (b+skip) small := by
  intro i lo hi
  have h := main i (by omega) (by omega)
  omega

theorem firstWindow {n : Nat} {move : Fin n → Fin n} {a b w z : Nat}
    (main : Window move a b w) (small : z≤w) : Window move a b z :=
  fun i lo hi => main i lo (by omega)

theorem atSlot {n : Nat} {move : Fin n → Fin n} {a b w : Nat}
    (main : Window move a b w) (k : Nat) (inWin : k<w) (old : a+k<n) (new : b+k<n) :
    move ⟨a+k,old⟩ = ⟨b+k,new⟩ := by
  apply Fin.ext
  have h := main ⟨a+k,old⟩ (by simp) (by change a+k<a+w; omega)
  change (move ⟨a+k,old⟩).val=b+k
  change (move ⟨a+k,old⟩).val+a=(a+k)+b at h
  omega

theorem packet_mapOpen {n : Nat} (move : Fin n → Fin n) (p : Packet n) :
    packet move p = mapOpen move 0 p := by
  cases p
  simp [packet,mapOpen,need]

@[simp] private theorem frame_shift {n : Nat} (move : Fin n → Fin n) (f : Frame n) :
    frame move f.shift = (frame move f).shift := by cases f <;> rfl

@[simp] private theorem map_push {n : Nat} (move : Fin n → Fin n) (fs : List (Frame n)) :
    (pushInput fs).map (frame move) = pushInput (fs.map (frame move)) := by
  simp only [pushInput,List.map_cons,List.map_map,Function.comp_def,frame_shift] <;> rfl

@[simp] private theorem frame_flag {n : Nat} (move : Fin n → Fin n) (f : Frame n) :
    (frame move f).isInput = f.isInput := by cases f <;> rfl

@[simp] private theorem demandRoot_map {n : Nat} (move : Fin n → Fin n)
    (fs : List (Frame n)) (e : Expr) : demandRoot (fs.map (frame move)) e = demandRoot fs e := by
  unfold demandRoot
  cases FieldDemand.root e <;> try rfl
  rename_i i
  simp only [List.getElem?_map]
  cases fs[i]? with
  | none => rfl
  | some f => cases f <;> rfl

@[simp] private theorem capture_map {n : Nat} (move : Fin n → Fin n)
    (fs : List (Frame n)) (e : Expr) : captureProbe (fs.map (frame move)) e = captureProbe fs e := by
  unfold captureProbe
  cases CapturedConstant.split e with
  | none => rfl
  | some use =>
    obtain ⟨k,i⟩ := use
    change (if 0<k ∧ k≤i then _ else none) = (if 0<k ∧ k≤i then _ else none)
    by_cases h : 0<k ∧ k≤i
    · simp only [ite_eq_left h,List.getElem?_map]
      cases fs[i-k]? with
      | none => rfl
      | some f => cases f <;> rfl
    · simp [h]

private theorem value_map {n : Nat} (move : Fin n → Fin n) (env : Env)
    (bank : Nat) (fs : List (Frame n)) (e : Expr) :
    valueFrame env bank (fs.map (frame move)) e = (valueFrame env bank fs e).map (frame move) := by
  simp only [valueFrame,capture_map]
  cases ClosedValues.encode env e with
  | none => simp [Option.map_map,Function.comp_def,frame]
  | some sig => by_cases h : sig.parameters≤bank <;> simp [h,frame]

private theorem lit_ty {n : Nat} (move : Fin n → Fin n) (v : Literal) :
    ty move (Intro.literalBody v : Ty (Fin n) .producer) = Intro.literalBody v := by cases v <;> rfl

private theorem here_map {n : Nat} (move : Fin n → Fin n) (ns : List (Need n)) :
    here (ns.map (need move)) = (here ns).map (ty move) := by
  induction ns with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨k,d⟩ := q
    cases k <;> simp [here,need] at ih ⊢ <;> simp [ih]

private theorem outer_map {n : Nat} (move : Fin n → Fin n) (ns : List (Need n)) :
    outer (ns.map (need move)) = (outer ns).map (need move) := by
  induction ns with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨k,d⟩ := q
    cases k <;> simp [outer,need] at ih ⊢ <;> simp [ih]

private theorem meet_map {n : Nat} (move : Fin n → Fin n) (ns : List (Ty (Fin n) .demand)) :
    meet (ns.map (ty move)) = ty move (meet ns) := by
  induction ns with
  | nil => rfl
  | cons q qs ih =>
    cases qs with
    | nil => rfl
    | cons t ts =>
      change Ty.inter (ty move q) (meet ((t::ts).map (ty move))) = ty move (.inter q (meet (t::ts)))
      rw [ih]
      rfl

private def abs {n : Nat} (p : Packet n) : Packet n :=
    ⟨.arrow (meet (here p.needs)) p.body,p.bounds,outer p.needs⟩

private theorem abs_map {n : Nat} (move : Fin n → Fin n) (p : Packet n) :
    abs (packet move p) = packet move (abs p) := by
  simp only [abs,packet,here_map,outer_map,meet_map]
  rfl

private theorem pull_map {n : Nat} (move : Fin n → Fin n) (e : Expr) (d : Ty (Fin n) .demand) :
    ty move (FieldDemand.pull e d) = FieldDemand.pull e (ty move d) := by
  cases e <;> try rfl
  case field source label =>
    exact pull_map move source (.record (.cons label d .nil))
termination_by sizeOf e
decreasing_by simp_wf; omega

private theorem call_map {n : Nat} (move : Fin n → Fin n) (fn : Packet n) (i o : Fin n)
    (bs : List (Bound (Fin n))) (ns : List (Need n)) :
    call (packet move fn) (move i) (move o) (bs.map (Apply.mapBound move)) (ns.map (need move)) =
      packet move (call fn i o bs ns) := by
  simp [call,packet,Apply.mapBound,Ty.subst,List.map_append]

private theorem proj_map {n : Nat} (move : Fin n → Fin n) (label : Nat) (i : Fin n)
    (p : Packet n) :
    projection label (move i) (packet move p) = packet move (projection label i p) := by
  simp [projection,packet,Apply.mapBound,Ty.subst,RecordTy.subst]

private theorem row_cons_map {n : Nat} (move : Fin n → Fin n) (l : Nat) (p : Packet n) (ps : RowPacket n) :
    rowCons l (packet move p) (rows move ps) = rows move (rowCons l p ps) := by
  simp [rowCons,rows,packet,RecordTy.subst,List.map_append]

private theorem row_value_map {n : Nat} (move : Fin n → Fin n) (p : RowPacket n) :
    (rows move p).asValue = packet move p.asValue := rfl

private theorem let_map {n : Nat} (move : Fin n → Fin n) (p q : Packet n) :
    joinLet (packet move p) (packet move q) = packet move (joinLet p q) := by
  simp [joinLet,packet,List.map_append]

private theorem renamed_map {n : Nat} (move : Fin n → Fin n) (sig : Signature)
    (a b w : Nat) (win : Window move a b w) (fits : sig.parameters≤w)
    (old : a+sig.parameters≤n) (new : b+sig.parameters≤n) :
    ty move (renamedSignature sig a old) = renamedSignature sig b new := by
  unfold ty renamedSignature
  rw [Intro.subst_comp]
  congr 1
  funext p i
  have inside := i.isLt
  exact congrArg Ty.param (atSlot win i.val (by omega) (by omega) (by omega))

private theorem bound_map {n : Nat} (move : Fin n → Fin n) (rhs : Scheme)
    (a b w : Nat) (win : Window move a b w) (fits : rhs.parameters≤w)
    (old : a+rhs.parameters≤n) (new : b+rhs.parameters≤n) :
    packet move (boundedPacket rhs a old) = boundedPacket rhs b new := by
  have names : (fun i => move (boundedShift a old i)) = boundedShift b new := by
    funext i
    have inside := i.isLt
    exact atSlot win i.val (by omega) (by omega) (by omega)
  have comp {p : Polarity} (t : Ty (Fin rhs.parameters) p) :
      ty move (t.subst (fun _ i => .param (boundedShift a old i))) =
        t.subst (fun _ i => .param (boundedShift b new i)) := by
    unfold ty
    rw [Intro.subst_comp]
    change t.subst (fun _ i => .param ((fun j => move (boundedShift a old j)) i)) = _
    rw [names]
  change Packet.mk _ _ [] = Packet.mk _ _ []
  congr 1
  · exact comp rhs.body
  · simp only [boundedPacket,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro z _
    cases z <;> simp only [Apply.mapBound,comp]

private theorem constant_ty {n : Nat} (move : Fin n → Fin n) (k : Nat) (t : Ty (Fin n) .producer) :
    ty move (CapturedConstant.constantType k t) = CapturedConstant.constantType k (ty move t) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Ty.arrow .any (ty move (CapturedConstant.constantType k t)) = _
    exact congrArg (Ty.arrow .any) ih

private theorem variable_emit {n : Nat} (move : Fin n → Fin n) (env : Env) (bank : Nat)
    (cap : ∀ s ∈ env.locals, s.parameters≤bank) (fs : List (Frame n)) (a b i : Nat)
    (old : a+max 1 bank≤n) (new : b+max 1 bank≤n)
    (win : Window move a b (max 1 bank)) :
    emit env bank (fs.map (frame move)) b (.var i) =
        (emit env bank fs a (.var i)).map (packet move) := by
  have ba : a<n := by omega
  have bb : b<n := by omega
  have hd : move ⟨a,ba⟩ = ⟨b,bb⟩ := by
    simpa only [Nat.add_zero] using atSlot win 0 (by omega) (by omega) (by omega)
  simp only [emit,List.getElem?_map]
  cases seen : fs[i]? with
  | none =>
    simp only [Option.map_none,List.length_map]
    cases global : env.locals[i-fs.length]? with
    | none => rfl
    | some sig =>
      have strong := cap sig (List.mem_of_getElem? global)
      have left : a+sig.parameters≤n := by omega
      have right : b+sig.parameters≤n := by omega
      simp only [dite_eq_left left,dite_eq_left right,Option.map_some]
      change (some ⟨renamedSignature sig b right,[],[]⟩ : Option (Packet n)) =
        some ⟨ty move (renamedSignature sig a left),[],[]⟩
      rw [renamed_map move sig a b _ win (by omega) left right]
  | some f =>
    cases f with
    | input j =>
      simp [frame,ba,bb,packet,need,Ty.subst,hd]
    | captured k j =>
      simp [frame,ba,bb,packet,need,constant_ty,Ty.subst,hd]
    | mono t => rfl
    | encoded sig =>
      by_cases h : sig.parameters≤bank
      · have left : a+sig.parameters≤n ∧ sig.parameters≤bank := ⟨by omega,h⟩
        have right : b+sig.parameters≤n ∧ sig.parameters≤bank := ⟨by omega,h⟩
        simp only [Option.map_some,frame,dite_eq_left left,dite_eq_left right]
        change (some ⟨renamedSignature sig b right.1,[],[]⟩ : Option (Packet n)) =
          some ⟨ty move (renamedSignature sig a left.1),[],[]⟩
        rw [renamed_map move sig a b _ win (by omega) left.1 right.1]
      · simp [frame,h]
    | bounded s =>
      by_cases h : s.parameters≤bank
      · have left : a+s.parameters≤n ∧ s.parameters≤bank := ⟨by omega,h⟩
        have right : b+s.parameters≤n ∧ s.parameters≤bank := ⟨by omega,h⟩
        simp only [Option.map_some,frame,dite_eq_left left,dite_eq_left right]
        rw [bound_map move s a b _ win (by omega) left.1 right.1]
      · simp [frame,h]

private def At {n : Nat} (env : Env) (bank : Nat) (move : Fin n → Fin n) (e : Expr) : Prop :=
  ∀ (fs : List (Frame n)) (a b : Nat),
    a+width bank e≤n → b+width bank e≤n →
    Window move a b (width bank e) →
    emit env bank (fs.map (frame move)) b e = (emit env bank fs a e).map (packet move)

private def RowsAt {n : Nat} (env : Env) (bank : Nat) (move : Fin n → Fin n)
    (es : List (Nat × Expr)) : Prop :=
  ∀ (fs : List (Frame n)) (a b : Nat),
    a+widths bank es≤n → b+widths bank es≤n →
    Window move a b (widths bank es) →
    emitRows env bank (fs.map (frame move)) b es = (emitRows env bank fs a es).map (rows move)

private def ArmsAt {n : Nat} (env : Env) (bank : Nat) (move : Fin n → Fin n)
    (es : List (Pattern × Expr)) : Prop :=
  ∀ (fs : List (Frame n)) (mode : Option Nat) (root : Ty (Fin n) .producer) (a b : Nat),
    a+armWidths bank es≤n → b+armWidths bank es≤n →
    Window move a b (armWidths bank es) →
    emitArms env bank (fs.map (frame move)) mode (ty move root) b es =
      (emitArms env bank fs mode root a es).map (packet move)
private theorem closed_ty {n : Nat} (move : Fin n → Fin n) (t : MonoTy) :
    ty move (MonomorphicCtor.liftClosed t) = MonomorphicCtor.liftClosed t := by
  unfold ty MonomorphicCtor.liftClosed
  rw [Intro.subst_comp]
  congr 1
  funext _ i
  exact nomatch i

private theorem codes_map {n : Nat} (move : Fin n → Fin n) (code : List (Option MonoTy))
    (t : Ty (Fin n) .producer) :
    (codeFrames t code).map (frame move) = codeFrames (ty move t) code := by
  induction code with
  | nil => rfl
  | cons s ss ih =>
    change frame move (.mono (s.elim t MonomorphicCtor.liftClosed)) ::
      (codeFrames t ss).map (frame move) =
      .mono (s.elim (ty move t) MonomorphicCtor.liftClosed) :: codeFrames (ty move t) ss
    rw [ih]
    cases s with
    | none => rfl
    | some q => simp [frame,closed_ty]

private theorem union_map {n : Nat} (move : Fin n → Fin n) (p q : Packet n) :
    unionArms (packet move p) (packet move q) = packet move (unionArms p q) := by
  simp [unionArms,packet,List.map_append,Ty.subst]

private theorem case_map {n : Nat} (move : Fin n → Fin n) (m : Option Nat) (p q : Packet n) :
    casePacket m (packet move p) (packet move q) = packet move (casePacket m p q) := by
  cases m with
  | none => exact let_map move p q
  | some f => simp [casePacket,enumPacket,packet,List.map_append,Apply.mapBound,Ty.subst]

private theorem general_case {n : Nat} (env : Env) (bank : Nat) (move : Fin n → Fin n)
    (lhs : Expr) (arms : List (Pattern × Expr)) (left : At env bank move lhs)
    (right : ArmsAt env bank move arms) (fs : List (Frame n)) (a b : Nat)
    (old : a+width bank lhs+armWidths bank arms≤n) (new : b+width bank lhs+armWidths bank arms≤n)
    (win : Window move a b (width bank lhs+armWidths bank arms)) :
    (do
      let mode ← caseHead env arms
      let p ← emit env bank (fs.map (frame move)) b lhs
      let q ← emitArms env bank (fs.map (frame move)) mode p.body (b+width bank lhs) arms
      some (casePacket mode p q)) =
    (do
      let mode ← caseHead env arms
      let p ← emit env bank fs a lhs
      let q ← emitArms env bank fs mode p.body (a+width bank lhs) arms
      some (casePacket mode p q)).map (packet move) := by
  have l := left fs a b (by omega) (by omega) (firstWindow win (by omega))
  cases mode : caseHead env arms with
  | none => rfl
  | some m =>
    rw [l]
    cases lu : emit env bank fs a lhs with
    | none => rfl
    | some lp =>
      have rr := right fs m lp.body (a+width bank lhs) (b+width bank lhs)
        old new (subWindow win _ _ (Nat.le_refl _))
      change (do
        let q ← emitArms env bank (fs.map (frame move)) m (ty move lp.body) (b+width bank lhs) arms
        some (casePacket m (packet move lp) q)) = (do
        let q ← emitArms env bank fs m lp.body (a+width bank lhs) arms
        some (casePacket m lp q)).map (packet move)
      rw [rr]
      cases ru : emitArms env bank fs m lp.body (a+width bank lhs) arms with
      | none => rfl
      | some rp => exact congrArg some (case_map move m lp rp)

private theorem app_at {n : Nat} (env : Env) (bank : Nat) (move : Fin n → Fin n)
    (f arg : Expr) (l : At env bank move f) (r : At env bank move arg) :
    At env bank move (.app f arg) := by
  intro fs a b old new win
  change a+(2+width bank f+width bank arg)≤n at old
  change b+(2+width bank f+width bank arg)≤n at new
  change Window move a b (2+width bank f+width bank arg) at win
  have la : a+1<n := by omega
  have lb : b+1<n := by omega
  have aIn : a<n := by omega
  have bIn : b<n := by omega
  let i : Fin n := ⟨a,aIn⟩
  let j : Fin n := ⟨a+1,la⟩
  have mi : move i = ⟨b,bIn⟩ := by
    simpa only [i,Nat.add_zero] using atSlot win 0 (by omega) (by omega) (by omega)
  have mj : move j = ⟨b+1,lb⟩ := atSlot win 1 (by omega) la lb
  have head := l fs (a+2) (b+2) (by omega) (by omega) (subWindow win 2 _ (by omega))
  simp only [emit,dite_eq_left la,dite_eq_left lb,demandRoot_map,head]
  cases rec : emit env bank fs (a+2) f with
  | none => rfl
  | some fn =>
    cases mode : demandRoot fs arg with
    | some pair =>
      obtain ⟨idx,d⟩ := pair
      change some (call (packet move fn) ⟨b,bIn⟩ ⟨b+1,lb⟩ [] [(d,FieldDemand.pull arg (.param ⟨b,bIn⟩))]) =
        some (packet move (call fn i j [] [(d,FieldDemand.pull arg (.param i))]))
      apply congrArg some
      rw [←mi,←mj]
      have eq := call_map move fn i j [] [(d,FieldDemand.pull arg (.param i))]
      simpa only [List.map_nil,List.map_cons,need,pull_map,Ty.subst] using eq
    | none =>
      have flags : (fs.map (frame move)).map Frame.isInput = fs.map Frame.isInput := by
        simp only [List.map_map,Function.comp_def,frame_flag]
      rw [flags]
      by_cases tail : tailInput (fs.map Frame.isInput) arg = true
      · simp [tail]
      · have right := r fs (a+2+width bank f) (b+2+width bank f) (by omega) (by omega)
          (by simpa only [Nat.add_assoc] using subWindow win (2+width bank f) (width bank arg) (by omega))
        simp only [tail,Bool.false_eq_true,ite_false,right]
        cases ar : emit env bank fs (a+2+width bank f) arg with
        | none => rfl
        | some q =>
          change some (call (packet move fn) ⟨b,bIn⟩ ⟨b+1,lb⟩
            (.accepts (ty move q.body) (.param ⟨b,bIn⟩)::(q.bounds.map (Apply.mapBound move)))
            (q.needs.map (need move))) =
            some (packet move (call fn i j (.accepts q.body (.param i)::q.bounds) q.needs))
          apply congrArg some
          rw [←mi,←mj]
          exact call_map move fn i j (.accepts q.body (.param i)::q.bounds) q.needs

/-- A second compilation of the original source changes only the indices of its
fresh allocation window and the explicitly mapped mono references. Bounds,
pending binder demands, and fallback (including failure) agree exactly. -/
theorem emit_map {n : Nat} (env : Env) (bank : Nat) (move : Fin n → Fin n)
    (cap : ∀ s ∈ env.locals, s.parameters≤bank) (source : Expr) :
    At env bank move source := by
  apply Expr.rec (motive_1 := At env bank move)
    (motive_2 := RowsAt env bank move)
    (motive_3 := fun arms => (∀ item ∈ arms, At env bank move item.2) ∧ ArmsAt env bank move arms)
    (motive_4 := fun row => At env bank move row.2)
    (motive_5 := fun arm => At env bank move arm.2) (t := source)
  case lit =>
    intro v fs a b _ _ _
    cases v <;> rfl
  case var =>
    intro i fs a b old new win
    exact variable_emit move env bank cap fs a b i old new win
  case lam =>
    intro body ih fs a b old new win
    have branch := ih (pushInput fs) a b old new win
    rw [map_push] at branch
    simp only [emit,branch]
    cases h : emit env bank (pushInput fs) a body with
    | none => rfl
    | some p => exact congrArg some (abs_map move p)
  case app => exact app_at env bank move
  case letE =>
    intro rhs body rhsIH bodyIH fs a b old new win
    change a+(width bank rhs+width bank body)≤n at old
    change b+(width bank rhs+width bank body)≤n at new
    change Window move a b (width bank rhs+width bank body) at win
    by_cases yes : rhs.isValue = true
    · simp only [emit,yes,ite_true,value_map]
      cases code : valueFrame env bank fs rhs with
      | none => rfl
      | some f =>
        exact bodyIH (f::fs) a b (by omega) (by omega) (firstWindow win (by omega))
    · have l := rhsIH fs a b (by omega) (by omega) (firstWindow win (by omega))
      simp only [emit,yes,l]
      cases p : emit env bank fs a rhs with
      | none => rfl
      | some lp =>
        have r := bodyIH (.mono lp.body::fs) (a+width bank rhs) (b+width bank rhs)
          (by omega) (by omega) (subWindow win _ _ (Nat.le_refl _))
        change ((emit env bank (.mono (ty move lp.body)::fs.map (frame move)) (b+width bank rhs) body).map
          (joinLet (packet move lp))) = ((emit env bank (.mono lp.body::fs) (a+width bank rhs) body).map
          (joinLet lp)).map (packet move)
        change (emit env bank (.mono (ty move lp.body)::fs.map (frame move)) (b+width bank rhs) body) = _ at r
        rw [r]
        cases q : emit env bank (.mono lp.body::fs) (a+width bank rhs) body with
        | none => rfl
        | some rp => exact congrArg some (let_map move lp rp)
  case record =>
    intro es ih fs a b old new win
    simp only [emit,ih fs a b old new win]
    cases h : emitRows env bank fs a es with
    | none => rfl
    | some r => exact congrArg some (row_value_map move r)
  case field =>
    intro src lab ih fs a b old new win
    change a+(1+width bank src)≤n at old
    change b+(1+width bank src)≤n at new
    change Window move a b (1+width bank src) at win
    have ha : a<n := by omega
    have hb : b<n := by omega
    have m : move ⟨a,ha⟩ = ⟨b,hb⟩ := by
      simpa only [Nat.add_zero] using atSlot win 0 (by omega) (by omega) (by omega)
    have ss := ih fs (a+1) (b+1) (by omega) (by omega) (subWindow win 1 _ (Nat.le_refl _))
    simp only [emit,dite_eq_left ha,dite_eq_left hb,ss,←m]
    cases e : emit env bank fs (a+1) src with
    | none => rfl
    | some p => exact congrArg some (proj_map move lab ⟨a,ha⟩ p)
  case ctor =>
    intro famil tag fs a b _ _ _
    simp only [emit]
    cases h : MonomorphicCtor.code env famil tag with
    | none => rfl
    | some t =>
      change (some ⟨MonomorphicCtor.liftClosed t,[],[]⟩ : Option (Packet n)) =
        some ⟨ty move (MonomorphicCtor.liftClosed t),[],[]⟩
      rw [closed_ty]
  case caseE =>
    intro lhs arms left right fs a b old new win
    have h1 : a+width bank lhs+armWidths bank arms≤n := by simpa only [width,Nat.add_assoc] using old
    have h2 : b+width bank lhs+armWidths bank arms≤n := by simpa only [width,Nat.add_assoc] using new
    have ready : Window move a b (width bank lhs+armWidths bank arms) := win
    have general := general_case env bank move lhs arms left right.2 fs a b h1 h2 ready
    cases arms with
    | nil => exact general
    | cons head tail =>
      obtain ⟨pat,body⟩ := head
      cases tail with
      | cons more rest => cases pat <;> exact general
      | nil =>
        have bodyIH := right.1 (pat,body) List.mem_cons_self
        have l := left fs a b (by simp [armWidths] at h1; omega) (by simp [armWidths] at h2; omega)
          (firstWindow ready (by omega))
        have h1' : a+width bank lhs+width bank body≤n := by simpa [armWidths] using h1
        have h2' : b+width bank lhs+width bank body≤n := by simpa [armWidths] using h2
        have parts : Window move (a+width bank lhs) (b+width bank lhs) (width bank body) :=
          subWindow ready _ _ (by simp [armWidths])
        cases pat with
        | ctor fam tag k => exact general
        | wildcard =>
          simp only [emit,l]
          cases lt : emit env bank fs a lhs with
          | none => rfl
          | some lp =>
            simp only [Option.map_some,bodyIH fs _ _ h1' h2' parts]
            cases rt : emit env bank fs (a+width bank lhs) body with
            | none => rfl
            | some rp => exact congrArg some (let_map move lp rp)
        | bind =>
          simp only [emit,l]
          cases lt : emit env bank fs a lhs with
          | none => rfl
          | some lp =>
            simp only [Option.map_some]
            have r := bodyIH (.mono lp.body::fs) _ _ h1' h2' parts
            change emit env bank (.mono (ty move lp.body)::fs.map (frame move)) (b+width bank lhs) body = _ at r
            change ((emit env bank (.mono (ty move lp.body)::fs.map (frame move)) (b+width bank lhs) body).map
              (joinLet (packet move lp))) = _
            rw [r]
            cases rt : emit env bank (.mono lp.body::fs) (a+width bank lhs) body with
            | none => rfl
            | some rp => exact congrArg some (let_map move lp rp)
  case nil => intro fs a b _ _ _; rfl
  case cons =>
    intro h rest left right fs a b old new win
    obtain ⟨lab,term⟩ := h
    change At env bank move term at left
    change a+(width bank term+widths bank rest)≤n at old
    change b+(width bank term+widths bank rest)≤n at new
    change Window move a b (width bank term+widths bank rest) at win
    have l := left fs a b (by omega) (by omega) (firstWindow win (by omega))
    have r := right fs (a+width bank term) (b+width bank term) (by omega) (by omega)
      (subWindow win _ _ (Nat.le_refl _))
    simp only [emitRows,l,r]
    cases p : emit env bank fs a term with
    | none => rfl
    | some head =>
      cases q : emitRows env bank fs (a+width bank term) rest with
      | none => rfl
      | some tail => exact congrArg some (row_cons_map move lab head tail)
  case mk => intro _ _ ih; exact ih
  case nil =>
    exact ⟨fun item h => False.elim (List.not_mem_nil h),by intro fs mode root a b _ _ _; rfl⟩
  case cons =>
    intro h rest left right
    constructor
    · intro item mem
      rcases List.mem_cons.mp mem with same | later
      · subst item; exact left
      · exact right.1 item later
    · intro fs mode root a b old new win
      obtain ⟨pat,term⟩ := h
      change At env bank move term at left
      change a+(width bank term+armWidths bank rest)≤n at old
      change b+(width bank term+armWidths bank rest)≤n at new
      change Window move a b (width bank term+armWidths bank rest) at win
      have r := right.2 fs mode root (a+width bank term) (b+width bank term)
        (by omega) (by omega) (subWindow win _ _ (Nat.le_refl _))
      cases c : armCodes env mode pat with
      | none => simp [emitArms,c]
      | some codes =>
        have l := left (codeFrames root codes++fs) a b (by omega) (by omega) (firstWindow win (by omega))
        rw [List.map_append,codes_map] at l
        simp only [emitArms,c,bind,Option.bind,l,r]
        cases p : emit env bank (codeFrames root codes++fs) a term with
        | none => rfl
        | some hd =>
          cases q : emitArms env bank fs mode root (a+width bank term) rest with
          | none => rfl
          | some tl => exact congrArg some (union_map move hd tl)
  case mk => intro _ _ ih; exact ih

#print axioms emit_map

theorem relocate_window {n : Nat} (a b w : Nat) (new : b+w≤n) :
    Window (relocateOpen a w b new) a b w := by
  intro i lo hi
  have owned : a≤i.val ∧ i.val<a+w := ⟨lo,hi⟩
  simp only [relocateOpen,dite_eq_left owned]
  change b+(i.val-a)+a=i.val+b
  omega

/-- A stored packet may be read at any disjoint fresh position as long as
its captured mono references are preserved by the relocation. The
equation also covers overlapping positions (for syntactic readback);
semantic independence of multiple uses still needs disjoint positions. -/
theorem read_exact {n : Nat} (env : Env) (bank : Nat)
    (cap : ∀ s ∈ env.locals, s.parameters≤bank) (fs : List (Frame n))
    (a b : Nat) (e : Expr) (old : a+width bank e≤n) (new : b+width bank e≤n)
    (stable : fs.map (frame (relocateOpen a (width bank e) b new)) = fs) :
    (compileOpen env bank fs a e).bind (fun template => template.read b 0) =
      emit env bank fs b e := by
  have eq := emit_map env bank (relocateOpen a (width bank e) b new) cap e
    fs a b old new (relocate_window a b _ new)
  rw [stable] at eq
  rw [eq]
  unfold compileOpen
  cases hit : emit env bank fs a e with
  | none => rfl
  | some p =>
    change (if room : b+width bank e≤n then
      some (mapOpen (relocateOpen a (width bank e) b room) 0 p) else none) =
      some (packet (relocateOpen a (width bank e) b new) p)
    rw [dite_eq_left new,packet_mapOpen]

#print axioms read_exact

end Reemit


open Lexical


open SharedMonoCoverage LexicalLocality

private def stamp {n : Nat} (base : Assignment n) (limit : Nat) (marker : Bool) : Assignment n :=
  fun p i => if i.val<limit then base p i else if marker then .int else .unit

private theorem stamp_kept {n : Nat} (base : Assignment n) (limit : Nat) (marker : Bool) :
    Kept base (stamp base limit marker) limit := by
  intro p i ok
  simp [stamp,ok]

-- Two closing substitutions that use different rigid constructors above the
-- protected prefix distinguish every such occurrence in the authored syntax.
private theorem fixed_from_syntax {n : Nat} (base : Assignment n) (limit : Nat)
    (move : Fin n → Fin n) (fixed : ∀ i : Fin n, i.val<limit → move i=i)
    {p : Polarity} (t : Ty (Fin n) p) :
    t.subst (stamp base limit true) = t.subst (stamp base limit false) → Reemit.ty move t=t := by
  apply Ty.rec
    (motive_1 := fun _ t => t.subst (stamp base limit true) = t.subst (stamp base limit false) →
      Reemit.ty move t=t)
    (motive_2 := fun _ t => t.subst (stamp base limit true) = t.subst (stamp base limit false) →
      Reemit.rowTy move t=t)
    (t := t)
  all_goals try (intros; rfl)
  case param =>
    intro p i h
    by_cases below : i.val<limit
    · change Ty.param (move i) = (@Ty.param (Fin n) p i)
      rw [fixed i below]
    · simp [Ty.subst,stamp,below] at h
  case arrow =>
    intro p d u left right e
    simp only [Ty.subst,Ty.arrow.injEq] at e
    change Ty.arrow (Reemit.ty move d) (Reemit.ty move u) = _
    rw [left e.1,right e.2]
  case union =>
    intro a b left right e
    simp only [Ty.subst,Ty.union.injEq] at e
    change Ty.union (Reemit.ty move a) (Reemit.ty move b) = _
    rw [left e.1,right e.2]
  case inter =>
    intro a b left right e
    simp only [Ty.subst,Ty.inter.injEq] at e
    change Ty.inter (Reemit.ty move a) (Reemit.ty move b) = _
    rw [left e.1,right e.2]
  case record =>
    intro p row ih e
    simp only [Ty.subst,Ty.record.injEq] at e
    change Ty.record (Reemit.rowTy move row) = _
    rw [ih e]
  case cons =>
    intro p label t rows ih tail e
    simp only [RecordTy.subst,RecordTy.cons.injEq,true_and] at e
    change RecordTy.cons label (Reemit.ty move t) (Reemit.rowTy move rows) = _
    rw [ih e.1,tail e.2]

/-- Existing semantic frame locality forces exact syntactic invariance under
freshening only slots outside the protected prefix. No runtime comparison
of captured types is needed for frames reached by the old emitter. -/
theorem frame_map_of_stability {n : Nat} {fs : List (Frame n)} {base : Assignment n} {limit : Nat}
    (h : FrameStability fs base limit) (move : Fin n → Fin n)
    (fixed : ∀ i : Fin n, i.val<limit → move i=i) :
    fs.map (Reemit.frame move) = fs := by
  have seen := h (stamp base limit true) (stamp base limit false)
    (stamp_kept base limit true) (stamp_kept base limit false)
  calc
    fs.map (Reemit.frame move) = fs.map id := by
      apply List.map_congr_left
      intro f mem
      cases f with
      | mono t =>
        change Frame.mono (Reemit.ty move t) = .mono t
        rw [fixed_from_syntax base limit move fixed t (seen t mem)]
      | input _ | captured _ _ | encoded _ | bounded _ => rfl
    _ = fs := List.map_id _

theorem stable_mono {n : Nat} {fs : List (Frame n)} {base : Assignment n} {l r : Nat}
    (h : FrameStability fs base l) (later : l≤r) : FrameStability fs base r := by
  intro a b ka kb
  exact h a b (fun p i hi => ka p i (by omega)) (fun p i hi => kb p i (by omega))

theorem fixed_relocate_prefix {n : Nat} {start width target : Nat} (room : target+width≤n) :
    ∀ i : Fin n, i.val<start → relocateOpen start width target room i=i := by
  intro i before
  have no : ¬(start≤i.val ∧ i.val<start+width) := by omega
  simp [relocateOpen,no]

#print axioms frame_map_of_stability
namespace Cached

/-- Runtime data plus an erased proof that the actual ordinary emission agrees
exactly. Reuses counts only reads of already compiled callee packets. -/
structure Exact {α : Type} (expected : Unit → Option α) where
  result : Option α
  reuses : Nat
  checked : result = expected ()

def direct {α : Type} (o : Unit → Option α) : Exact o := ⟨o (),0,rfl⟩

@[inline] def Exact.map {α β : Type} {o : Unit → Option α} (p : Exact o) (f : α → β) : Exact (fun _ => (o ()).map f) :=
  ⟨p.result.map f,p.reuses,congrArg (Option.map f) p.checked⟩

@[inline] def Exact.then {α β : Type} {o : Unit → Option α} {f : α → Unit → Option β}
    (p : Exact o) (next : (a : α) → Exact (f a)) : Exact (fun _ => (o ()).bind (fun a => f a ())) :=
  match h : p.result with
  | none => ⟨none,p.reuses,by change none = (o ()).bind _; rw [←p.checked,h]; rfl⟩
  | some a =>
    let r := next a
    ⟨r.result,p.reuses+r.reuses,by change r.result = (o ()).bind _; rw [←p.checked,h]; exact r.checked⟩

@[inline] def Exact.thenChecked {α β : Type} {o : Unit → Option α} {f : α → Unit → Option β}
    (p : Exact o) (next : (a : α) → o () = some a → Exact (f a)) :
    Exact (fun _ => (o ()).bind (fun a => f a ())) :=
  match h : p.result with
  | none => ⟨none,p.reuses,by change none = (o ()).bind _; rw [←p.checked,h]; rfl⟩
  | some a =>
    let r := next a (p.checked.symm.trans h)
    ⟨r.result,p.reuses+r.reuses,by
      change r.result = (o ()).bind _
      rw [←p.checked,h]
      exact r.checked⟩

abbrev seed (n : Nat) : Assignment n := fun _ _ => .any

/-- An entry is scoped to the exact symbolic frames of its record. The original
compile position and agreement proof go with the packet. -/
structure Entry {n : Nat} (env : Env) (bank : Nat) (fs : List (Frame n)) where
  source : Expr
  start : Nat
  room : start + width bank source ≤ n
  frozen : FrameStability fs (seed n) start
  packet : Packet n
  compiled : emit env bank fs start source = some packet

/-- On a miss the suspended fresh compilation is used in the same scope.
On a hit the owned window is renamed, not shared between uses. -/
def obtainCallee {n : Nat} (env : Env) (bank : Nat)
    (cap : ∀ s ∈ env.locals, s.parameters≤bank) (fs : List (Frame n))
    (source : Expr) (start : Nat) (room : start+width bank source≤n)
    (previous : Option (Entry env bank fs))
    (fresh : Unit → Exact (fun _ => emit env bank fs start source)) :
    Exact (fun _ => emit env bank fs start source) :=
  match previous with
  | none => fresh ()
  | some e =>
    if same : ExprEquality.same e.source source = true then
      have equal : e.source=source := (ExprEquality.exact e.source source).mp same
      have fit : start+width bank e.source≤n := equal ▸ room
      let move := relocateOpen e.start (width bank e.source) start fit
      ⟨some (mapOpen move 0 e.packet),1,by
        have code := Reemit.emit_map env bank move cap e.source
          fs e.start start e.room fit (Reemit.relocate_window e.start start _ fit)
        have fixed := frame_map_of_stability e.frozen move (fixed_relocate_prefix fit)
        rw [fixed,e.compiled] at code
        rw [←equal,code]
        exact congrArg some (Reemit.packet_mapOpen move e.packet).symm⟩
    else fresh ()

private def applyFrom {n : Nat} (env : Env) (bank : Nat) (fs : List (Frame n))
    (a : Nat) (f arg : Expr)
    (whole : a+width bank (.app f arg)≤n)
    (stable : FrameStability fs (seed n) a)
    (head : Exact (fun _ => emit env bank fs (a+2) f))
    (tail : Unit → Exact (fun _ => emit env bank fs (a+2+width bank f) arg)) :
    Exact (fun _ => emit env bank fs a (.app f arg)) × Option (Entry env bank fs) := by
  have enough : a+1<n := by
    change a+(2+width bank f+width bank arg)≤n at whole
    omega
  have enoughFn : (a+2)+width bank f≤n := by
    change a+(2+width bank f+width bank arg)≤n at whole
    omega
  let i : Fin n := ⟨a,by omega⟩
  let o : Fin n := ⟨a+1,enough⟩
  exact match hh : head.result with
    | none =>
      (⟨none,head.reuses,by
        have l := head.checked.symm.trans hh
        simp [emit,enough,l]⟩,none)
    | some fp =>
      let seen := head.checked.symm.trans hh
      let e : Entry env bank fs := ⟨f,a+2,enoughFn,stable_mono stable (by omega),fp,seen⟩
      let right := match q : demandRoot fs arg with
        | some (_,j) => (⟨some (call fp i o [] [(j,FieldDemand.pull arg (.param i))]),0,by
            simp [emit,enough,seen,q,i,o]⟩ : Exact (fun _ => emit env bank fs a (.app f arg)))
        | none => if hz : tailInput (fs.map Frame.isInput) arg then
            ⟨none,0,by simp [emit,enough,seen,q,hz]⟩
          else
            let data := tail ()
            ⟨data.result.map (fun (ap : Packet n) => call fp i o (.accepts ap.body (.param i)::ap.bounds) ap.needs),
              data.reuses,by rw [data.checked]; simp [emit,enough,seen,q,hz,i,o]⟩
      (⟨right.result,head.reuses+right.reuses,right.checked⟩,some e)

private def abs {n : Nat} (p : Packet n) : Packet n :=
  ⟨.arrow (meet (here p.needs)) p.body,p.bounds,outer p.needs⟩

/- Compile a record with a last-callee packet in the same lexical scope.
The structural recursion leaves case execution to the original compiler.
An uncached call and the ordinary typed-frame decisions are unchanged. -/
mutual
  def emitExact {n : Nat} (env : Env) (bank : Nat) (cap : ∀ s ∈ env.locals, s.parameters≤bank)
      (fs : List (Frame n)) (a : Nat) (e : Expr) (room : a+width bank e≤n)
      (stable : FrameStability fs (seed n) a) :
      Exact (fun _ => emit env bank fs a e) :=
    match e with
    | .lam body => (emitExact env bank cap (pushInput fs) a body room stable.shift).map abs
    | .field src label =>
      have slot : a<n := by change a+(1+width bank src)≤n at room; omega
      have rest : a+1+width bank src≤n := by change a+(1+width bank src)≤n at room; omega
      let next := (emitExact env bank cap fs (a+1) src rest (stable_mono stable (by omega))).map (projection label ⟨a,slot⟩)
      ⟨next.result,next.reuses,by simpa [emit,slot] using next.checked⟩
    | .record rs => (rowsExact env bank cap fs a rs room stable none).map RowPacket.asValue
    | .app f arg =>
      have roomF : a+2+width bank f≤n := by change a+(2+width bank f+width bank arg)≤n at room; omega
      have roomA : a+2+width bank f+width bank arg≤n := by
        change a+(2+width bank f+width bank arg)≤n at room; omega
      (applyFrom env bank fs a f arg room stable
        (emitExact env bank cap fs (a+2) f roomF (stable_mono stable (by omega)))
        (fun _ => emitExact env bank cap fs (a+2+width bank f) arg roomA (stable_mono stable (by omega)))).1
    | .lit v => direct (fun _ => emit env bank fs a (.lit v))
    | .var i => direct (fun _ => emit env bank fs a (.var i))
    | .ctor f t => direct (fun _ => emit env bank fs a (.ctor f t))
    | .letE rhs body =>
      have fit : a+width bank rhs+width bank body≤n := by
        change a+(width bank rhs+width bank body)≤n at room; omega
      if val : rhs.isValue = true then
        match encoded : valueFrame env bank fs rhs with
        | none => ⟨none,0,by simp [emit,val,encoded]⟩
        | some closure =>
          have bodyFit : a+width bank body≤n := by omega
          let out := emitExact env bank cap (closure::fs) a body bodyFit (stable.adjoinValue rhs closure encoded)
          ⟨out.result,out.reuses,by rw [out.checked]; simp [emit,val,encoded]⟩
      else
        have rhsFit : a+width bank rhs≤n := by omega
        let rhsRun := emitExact env bank cap fs a rhs rhsFit stable
        let combined := rhsRun.thenChecked (fun q emitted =>
          let after := FrameStability.afterRhs env bank cap stable (fun _ _ _ => rfl)
            (Nat.le_refl _) rhs q emitted
          (emitExact env bank cap (.mono q.body::fs) (a+width bank rhs) body fit after).map (joinLet q))
        ⟨combined.result,combined.reuses,by
          rw [combined.checked]
          simp only [emit,val]
          cases emit env bank fs a rhs <;> rfl⟩
    | .caseE lhs arms => direct (fun _ => emit env bank fs a (.caseE lhs arms))
  termination_by structural e

  def rowsExact {n : Nat} (env : Env) (bank : Nat) (cap : ∀ s ∈ env.locals, s.parameters≤bank)
      (fs : List (Frame n)) (a : Nat) (rs : List (Nat × Expr)) (room : a+widths bank rs≤n)
      (stable : FrameStability fs (seed n) a)
      (memo : Option (Entry env bank fs)) : Exact (fun _ => emitRows env bank fs a rs) :=
    match rs with
    | [] => direct (fun _ => emitRows env bank fs a [])
    | (label,term)::rest =>
      have whole : a+width bank term+widths bank rest≤n := by
        change a+(width bank term+widths bank rest)≤n at room; omega
      have headFit : a+width bank term≤n := by omega
      let current : Exact (fun _ => emit env bank fs a term) × Option (Entry env bank fs) := match term with
        | .app f arg =>
          have roomF : a+2+width bank f≤n := by change a+(2+width bank f+width bank arg)≤n at headFit; omega
          have roomA : a+2+width bank f+width bank arg≤n := by
            change a+(2+width bank f+width bank arg)≤n at headFit; omega
          let head := obtainCallee env bank cap fs f (a+2) roomF memo
            (fun _ => emitExact env bank cap fs (a+2) f roomF (stable_mono stable (by omega)))
          applyFrom env bank fs a f arg headFit stable head
            (fun _ => emitExact env bank cap fs (a+2+width bank f) arg roomA (stable_mono stable (by omega)))
        | .lit v => (emitExact env bank cap fs a (.lit v) headFit stable,memo)
        | .var i => (emitExact env bank cap fs a (.var i) headFit stable,memo)
        | .lam e => (emitExact env bank cap fs a (.lam e) headFit stable,memo)
        | .letE u v => (emitExact env bank cap fs a (.letE u v) headFit stable,memo)
        | .record es => (emitExact env bank cap fs a (.record es) headFit stable,memo)
        | .field e l => (emitExact env bank cap fs a (.field e l) headFit stable,memo)
        | .ctor f t => (emitExact env bank cap fs a (.ctor f t) headFit stable,memo)
        | .caseE lhs arms => (emitExact env bank cap fs a (.caseE lhs arms) headFit stable,memo)
      let combined := current.1.then (fun p =>
        (rowsExact env bank cap fs (a+width bank term) rest whole (stable_mono stable (by omega)) current.2).map (rowCons label p))
      ⟨combined.result,combined.reuses,by
        rw [combined.checked]
        simp only [emitRows]
        cases emit env bank fs a term <;> rfl⟩
  termination_by structural rs
end

theorem emit_reuses_exactly {n : Nat} (env : Env) (bank : Nat)
    (cap : ∀ s ∈ env.locals, s.parameters≤bank) (fs : List (Frame n)) (a : Nat) (e : Expr)
    (room : a+width bank e≤n) (stable : FrameStability fs (seed n) a) :
    (emitExact env bank cap fs a e room stable).result = emit env bank fs a e :=
  (emitExact env bank cap fs a e room stable).checked

#print axioms emit_reuses_exactly

end Cached
/- This test chooses only an optimization, never a source-language
decision. If no repeated callee is visible in a traversed record,
use the ordinary compiler directly instead of allocating cache state. -/
private def calleeOf : Expr → Option Expr
  | .app f _ => some f
  | _ => none

mutual
  private def reuseOpportunity : Expr → Bool
    | .lam e | .field e _ => reuseOpportunity e
    | .app f x | .letE f x => reuseOpportunity f || reuseOpportunity x
    | .record fields => reuseAmong fields none
    | _ => false
  termination_by structural e => e

  private def reuseAmong : List (Nat × Expr) → Option Expr → Bool
    | [],_ => false
    | (_,term)::rest,previous =>
      let next := calleeOf term
      (previous.any fun p => next.any fun f => ExprEquality.same p f) ||
        reuseAmong rest (next.orElse (fun _ => previous)) || reuseOpportunity term
  termination_by structural fields => fields
end

/-- Actual emission at the mixed lexical entrance, with the original
emitter's exact result and the number of reused source compilations. -/
def lexicalEmission (env : Env) (term : Expr) :
    Cached.Exact (fun _ => emit (n := bodyWidth env term) env (bank env term) [] 0 term) :=
  if reuseOpportunity term then
    Cached.emitExact env (bank env term) (bankEnough env term) [] 0 term (by simp [bodyWidth])
      (by intro _ _ _ _ _ absent; exact False.elim (List.not_mem_nil absent))
  else Cached.direct (fun _ => emit (n := bodyWidth env term) env (bank env term) [] 0 term)

@[simp] theorem lexicalEmission_original (env : Env) (term : Expr) :
    (lexicalEmission env term).result =
      emit (n := bodyWidth env term) env (bank env term) [] 0 term :=
  (lexicalEmission env term).checked


end Yulang.Goal.MixedMono

namespace Yulang.Goal.FiniteTree
open Yulang.Goal Yulang.Goal.Lexical Yulang.Goal.MixedMono
set_option maxHeartbeats 3000000
variable {n : Nat}

private def safe (fs : List (Frame n)) : Prop := ∀ s, .bounded s ∈ fs → eligibleBounds s.bounds

private theorem safe_push {fs : List (Frame n)} (h : safe fs) : safe (pushInput fs) := by
  intro s k
  simp only [pushInput,List.mem_cons,List.mem_map] at k
  rcases k with k | ⟨t,m,e⟩
  · contradiction
  cases t <;> cases e
  exact h _ m

private theorem safe_codes {fs : List (Frame n)} (h : safe fs)
    (src : Ty (Fin n) .producer) (cs : List (Option MonoTy)) : safe (codeFrames src cs ++ fs) := by
  intro s k
  rcases List.mem_append.mp k with a | a
  · obtain ⟨_,_,e⟩ := List.mem_map.mp a
    contradiction
  · exact h _ a

private theorem mixed (env : Env) (bank : Nat) (fs : List (Frame n)) (i : Nat) (e : Expr) :
    safe fs → ∀ p, MixedMono.emit env bank fs i e = some p → eligibleBounds p.bounds := by
  induction fs, i, e using MixedMono.emit.induct env bank
    (motive_2 := fun fs mode src i xs => safe fs →
      ∀ p, emitArms env bank fs mode src i xs = some p → eligibleBounds p.bounds)
    (motive_3 := fun fs i xs => safe fs →
      ∀ p, emitRows env bank fs i xs = some p → eligibleBounds p.bounds)
  -- 埋め込んだ値の行を読み直すとき、右辺の形は添字変更で保存される。
  case case7 fs i start rhs picked room =>
    intro ready out made
    rw [MixedMono.emit] at made
    simp only [picked,dite_eq_left room,Option.some.injEq] at made
    subst out
    exact eligible_bounds_renamed _ _ (ready rhs (List.mem_of_getElem? picked))
  case case14 fs _ _ ih =>
    intro hf
    rw [MixedMono.emit]
    simpa [Option.map_eq_some_iff] using ih (safe_push hf)
  -- 値 let は署名か捕捉定数だけを加える。
  case case21 fs i rhs body hv c got ih =>
    intro hf
    rw [MixedMono.emit]
    simp only [hv,ite_true,got]
    apply ih
    rcases valueFrame_shape _ _ _ _ _ got with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;>
      simpa [safe] using hf
  -- 一般の case は検査対象と枝を合わせ、列挙型なら名目型への行を加える。
  case case32 fs i lhs arms a b ih it =>
    intro hf p got
    rw [MixedMono.emit.eq_def] at got
    split at got <;> try contradiction
    · rename_i eq
      exact False.elim (a _ (Expr.caseE.inj eq).2)
    · rename_i eq
      exact False.elim (b _ (Expr.caseE.inj eq).2)
    rename_i eq
    injection eq
    subst_vars
    simp [Option.bind_eq_some_iff] at got
    obtain ⟨mode,_,src,hs,rest,hr,rfl⟩ := got
    have u := ih hf _ hs
    have v := it mode src hf _ hr
    cases mode <;> simp [casePacket,joinLet,enumPacket,eligibleBounds,Yulang.Goal.FiniteTree.Lowering.simple, -List.all_eq_true] at u v ⊢ <;> exact ⟨u,v⟩
  -- 枝の和は本体に入り、行は連結される。
  case case37 fs mode src i pat e rest ih it hf p got =>
    rw [emitArms] at got
    simp [Option.bind_eq_some_iff] at got
    obtain ⟨codes,_,x,hx,xs,ht,rfl⟩ := got
    have u := ih codes (safe_codes hf _ _) _ hx
    have v := it hf _ ht
    simp [unionArms,eligibleBounds] at u v ⊢
    exact ⟨u,v⟩
  all_goals
    first
      | (intro hf; rw [MixedMono.emit])
      | (rename_i p got; revert p; first | rw [emitRows] | rw [emitArms])
    simp_all [Option.map_eq_some_iff,eligibleBounds,call,projection,RowPacket.asValue,rowNil,rowCons,
      joinLet,Yulang.Goal.FiniteTree.Lowering.simple,Yulang.Goal.FiniteTree.Lowering.simpleFields,safe, -List.all_eq_true]
  all_goals grind


/-- 空のフレーム列から混合発行が返す全パケットは、要求の回収前から条件を満たす。 -/
theorem mixed_eligible {env : Env} {e : Expr} {p : Packet (bodyWidth env e)}
    (h : (lexicalEmission env e).result = some p) :
    eligible ⟨bodyWidth env e,p.bounds,p.body⟩ = true := by
  rw [lexicalEmission_original] at h
  exact eligible_of_bounds (mixed _ _ _ _ _ (by simp [safe]) p h)

/-- Independently of witness decisions, bounded re-emission only copies
the eligible scheme's old rows and adds eligible new ones. -/
theorem mixed_bounded_eligible {env : Env} {rhs : Scheme} {e : Expr}
    {p : Packet (boundedWidth env rhs e)}
    (ready : eligible rhs = true)
    (made : emitBounded env rhs e = some p) :
    eligible ⟨boundedWidth env rhs e,p.bounds,p.body⟩ = true := by
  apply eligible_of_bounds
  apply mixed _ _ _ _ _ _ _ made
  intro s stored
  have same : s = rhs := by simpa using stored
  subst s
  exact eligible_bounds_of_scheme _ ready

theorem mixed_shared_candidate_eligible (env : Env) (rhs : Scheme) (e : Expr)
    (ready : eligible rhs = true) (p : Packet (MixedMono.count env rhs e))
    (made : MixedMono.emit env (MixedMono.bank env e)
      [.mono (MixedMono.anchor env rhs e)] rhs.parameters e = some p) :
    eligible (MixedMono.build env rhs e p) = true := by
  apply eligible_of_bounds
  apply eligible_bounds_append
  · exact eligible_bounds_renamed _ _ (eligible_bounds_of_scheme _ ready)
  · exact mixed _ _ _ _ _ (by simp [safe]) p made

theorem mixed_shared_run_eligible (env : Env) (rhs : Scheme) (e : Expr)
    (ready : eligible rhs = true) (out : Scheme) (hit : MixedMono.run env rhs e = some out) :
    eligible out = true := by
  obtain ⟨p,made,rfl,_,_⟩ := MixedMono.run_shape env rhs e out hit
  exact mixed_shared_candidate_eligible env rhs e ready p made

theorem mixed_bounded_run_eligible (env : Env) (rhs : Scheme) (e : Expr)
    (ready : eligible rhs = true) (out : Scheme) (hit : MixedMono.runBounded env rhs e = some out) :
    eligible out = true := by
  obtain ⟨p,made,rfl,_,_⟩ := MixedMono.runBounded_shape env rhs e out hit
  exact mixed_bounded_eligible ready made

#print axioms mixed_eligible
#print axioms mixed_bounded_eligible
end Yulang.Goal.FiniteTree

namespace Yulang.Goal.MixedMono
open Lexical

def runLexicalMemoized (env : Env) (term : Expr) : Option Scheme :=
  match (lexicalEmission env term).result with
  | none => none
  | some pack =>
    let result : Scheme := ⟨bodyWidth env term,pack.bounds,pack.body⟩
    if pack.needs.isEmpty && LexicalWitness.decideEmitted result then some result else none

/-- The cached and the ordinary compiler return exactly the same packet.
The cached executable checks its eligible packet without a legacy retry. -/
@[csimp] theorem runLexical_compile : runLexical = runLexicalMemoized := by
  funext env term
  cases h : (lexicalEmission env term).result with
  | none =>
    have old := (lexicalEmission_original env term).symm.trans h
    simp [runLexical,runLexicalMemoized,old]
  | some p =>
    let s : Scheme := ⟨bodyWidth env term,p.bounds,p.body⟩
    have ready : FiniteTree.eligible s = true := FiniteTree.mixed_eligible h
    have old := (lexicalEmission_original env term).symm.trans h
    simp [runLexical,runLexicalMemoized,old,LexicalWitness.decide_emitted_eq_witness s ready,s]

#print axioms runLexicalMemoized
#print axioms runLexical_compile

end Yulang.Goal.MixedMono

namespace Yulang.Goal.MixedMono
open Lexical

def runEligible (env : Env) (rhs : Scheme) (body : Expr) : Option Scheme :=
  match emit env (bank env body) [.mono (anchor env rhs body)] rhs.parameters body with
  | none => none
  | some pack =>
    let result := build env rhs body pack
    if pack.needs.isEmpty && LexicalWitness.decideEmitted result then some result else none

theorem runEligible_eq (env : Env) (rhs : Scheme) (body : Expr)
    (ready : FiniteTree.eligible rhs = true) :
    runEligible env rhs body = run env rhs body := by
  cases made : emit env (bank env body) [.mono (anchor env rhs body)] rhs.parameters body with
  | none => simp [runEligible,run,made]
  | some packet =>
    have good := FiniteTree.mixed_shared_candidate_eligible env rhs body ready packet made
    simp [runEligible,run,made,LexicalWitness.decide_emitted_eq_witness _ good]

def runBoundedEligible (env : Env) (rhs : Scheme) (body : Expr) : Option Scheme :=
  (emitBounded env rhs body).bind fun pack =>
    let s : Scheme := ⟨boundedWidth env rhs body,pack.bounds,pack.body⟩
    if pack.needs.isEmpty && LexicalWitness.decideEmitted s then some s else none

theorem runBoundedEligible_eq (env : Env) (rhs : Scheme) (body : Expr)
    (ready : FiniteTree.eligible rhs = true) :
    runBoundedEligible env rhs body = runBounded env rhs body := by
  cases made : emitBounded env rhs body with
  | none => simp [runBoundedEligible,runBounded,made]
  | some packet =>
    have good := FiniteTree.mixed_bounded_eligible ready made
    simp [runBoundedEligible,runBounded,made,LexicalWitness.decide_emitted_eq_witness _ good]

end Yulang.Goal.MixedMono
