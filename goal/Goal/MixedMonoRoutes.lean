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
