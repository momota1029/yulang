import Goal.Apply
import Goal.RecordOrder

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.Records

structure Packet where
  parameters : Nat
  bounds : List (Bound (Fin parameters))
  fields : RecordTy (Fin parameters) .producer

abbrev Packet.scheme (p : Packet) : Scheme := ⟨p.parameters,p.bounds,.record p.fields⟩

def empty : Packet := ⟨0,[],.nil⟩

private def rename {α β : Type} (f : α → β) {p : Polarity}
    (t : Ty α p) : Ty β p := t.subst (fun _ i => .param (f i))

private def renameFields {α β : Type} (f : α → β) {p : Polarity}
    (t : RecordTy α p) : RecordTy β p := t.subst (fun _ i => .param (f i))

private theorem rename_then_subst {α β : Type} (f : α → β)
    (a : (p : Polarity) → β → Ty Empty p) {p : Polarity}
    (t : RecordTy α p) :
    (renameFields f t).subst a = t.subst (fun q i => a q (f i)) := by
  have h := Intro.subst_comp (fun _ i => .param (f i)) a (.record t)
  change Ty.record ((renameFields f t).subst a) =
    Ty.record (t.subst (fun q i => a q (f i))) at h
  injection h with _ eq

abbrev extend (label : Nat) (value : Scheme) (rest : Packet) : Packet :=
  let left := Apply.leftIndex (n := value.parameters) rest.parameters
  let right := Apply.rightIndex (m := rest.parameters) value.parameters
  ⟨value.parameters + rest.parameters,
    value.bounds.map (Apply.mapBound left) ++ rest.bounds.map (Apply.mapBound right),
    .cons label (rename left value.body) (renameFields right rest.fields)⟩

theorem empty_has_model : empty.scheme.Instance (.record .nil) := by
  refine ⟨fun _ i => i.elim0, fun i => i.elim0, ?_, rfl⟩
  intro b h
  change b ∈ [] at h
  simp at h

theorem empty_model_eq (t : MonoTy) (model : empty.scheme.Instance t) : t = .record .nil := by
  obtain ⟨_,_,_,eq⟩ := model
  exact eq.symm

/-- The result of extending a record contains one instance of each child
scheme, in source order. In particular hidden duplicate fields have not been
discarded from the premises. -/
theorem extend_unpack (label : Nat) (value : Scheme) (rest : Packet) (t : MonoTy)
    (model : (extend label value rest).scheme.Instance t) :
    ∃ head tail, value.Instance head ∧ rest.scheme.Instance (.record tail) ∧
      t = .record (.cons label head tail) := by
  obtain ⟨assign,compatible,held,rfl⟩ := model
  let left := Apply.leftIndex (n := value.parameters) rest.parameters
  let right := Apply.rightIndex (m := rest.parameters) value.parameters
  let L : (p : Polarity) → Fin value.parameters → Ty Empty p := fun p i => assign p (left i)
  let R : (p : Polarity) → Fin rest.parameters → Ty Empty p := fun p i => assign p (right i)
  have allHeld (b : Bound (Fin (value.parameters + rest.parameters)))
      (h : b ∈ (extend label value rest).bounds) : Apply.Holds assign b := by
    cases b <;> exact held _ h
  have leftOK (b : Bound (Fin value.parameters)) (m : b ∈ value.bounds) : Apply.Holds L b :=
    (Apply.holds_mapBound left assign b).mp
      (allHeld _ (List.mem_append_left _ (List.mem_map_of_mem m)))
  have rightOK (b : Bound (Fin rest.parameters)) (m : b ∈ rest.bounds) : Apply.Holds R b :=
    (Apply.holds_mapBound right assign b).mp
      (allHeld _ (List.mem_append_right _ (List.mem_map_of_mem m)))
  refine ⟨value.body.subst L,rest.fields.subst R,
    ⟨L,fun i => compatible (left i),fun b m => by cases b <;> exact leftOK _ m,rfl⟩,
    ⟨R,fun i => compatible (right i),fun b m => by cases b <;> exact rightOK _ m,rfl⟩,?_⟩
  change Ty.record (.cons label ((rename left value.body).subst assign)
      ((renameFields right rest.fields).subst assign)) =
    Ty.record (.cons label (value.body.subst L) (rest.fields.subst R))
  rw [rename,Apply.subst_rename left assign value.body,rename_then_subst right assign rest.fields]

/-- Conversely the two child models can be joined without agreeing on an
assignment. The shared name of a label does not share type variables. -/
theorem extend_pack (label : Nat) (value : Scheme) (rest : Packet)
    (head : MonoTy) (tail : RecordTy Empty .producer)
    (h : value.Instance head) (r : rest.scheme.Instance (.record tail)) :
    (extend label value rest).scheme.Instance (.record (.cons label head tail)) := by
  obtain ⟨L,goodL,heldL,valueEq⟩ := h
  obtain ⟨R,goodR,heldR,restEq⟩ := r
  change Ty.record (rest.fields.subst R) = Ty.record tail at restEq
  have rowEq : rest.fields.subst R = tail := by
    cases restEq
    rfl
  let a := Apply.joinAssignment L R
  have lread := Apply.join_left L R
  have rread := Apply.join_right L R
  refine ⟨a,?_,?_,?_⟩
  · intro i c k q h
    by_cases before : i.val < value.parameters
    · simp [a,Apply.joinAssignment,before] at h ⊢
      exact goodL ⟨i.val,before⟩ c k q h
    · simp [a,Apply.joinAssignment,before] at h ⊢
      exact goodR ⟨i.val-value.parameters,by
        have all : i.val < value.parameters+rest.parameters := i.isLt
        change i.val - value.parameters < rest.parameters
        omega⟩ c k q h
  · intro b inBounds
    have holds : Apply.Holds a b := by
      rcases List.mem_append.mp inBounds with fromL | fromR
      · obtain ⟨src,has,rfl⟩ := List.mem_map.mp fromL
        apply (Apply.holds_mapBound (Apply.leftIndex rest.parameters) a src).mpr
        rw [lread]
        cases src <;> exact heldL _ has
      · obtain ⟨src,has,rfl⟩ := List.mem_map.mp fromR
        apply (Apply.holds_mapBound (Apply.rightIndex value.parameters) a src).mpr
        rw [rread]
        cases src <;> exact heldR _ has
    cases b <;> exact holds
  · change Ty.record (.cons label ((rename (Apply.leftIndex rest.parameters) value.body).subst a)
        ((renameFields (Apply.rightIndex value.parameters) rest.fields).subst a)) =
      Ty.record (.cons label head tail)
    rw [rename,Apply.subst_rename (Apply.leftIndex rest.parameters) a value.body,
      rename_then_subst (Apply.rightIndex value.parameters) a rest.fields,
      lread,rread,valueEq,rowEq]

def firstField {α : Type} {p : Polarity} : RecordTy α p → Nat → Option (Ty α p)
  | .nil, _ => none
  | .cons key type rest, label => if key=label then some type else firstField rest label

private theorem field_after_subst {α : Type} {p : Polarity} (t : RecordTy α p)
    (a : (p : Polarity) → α → Ty Empty p) (label : Nat) :
    CastExtension.fieldAt (t.subst a) label = (firstField t label).map (Ty.subst a) := by
  apply RecordTy.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun _ f =>
      CastExtension.fieldAt (f.subst a) label = (firstField f label).map (Ty.subst a))
    (t := t)
  all_goals try (intros; exact True.intro)
  case nil => intro _; rfl
  case cons =>
    intro p key field rest _ ih
    by_cases same : key=label
    · simp [RecordTy.subst,CastExtension.fieldAt,firstField,same]
    · simp [RecordTy.subst,CastExtension.fieldAt,firstField,same,ih]

def project (source : Scheme) (label : Nat) : Option Scheme :=
  match source.body with
  | .record fields => (firstField fields label).map (fun field => ⟨source.parameters,source.bounds,field⟩)
  | _ => none

theorem project_shape (source : Scheme) (label : Nat) (out : Scheme)
    (actual : project source label = some out) :
    ∃ fields first, source.body = .record fields ∧ firstField fields label = some first ∧
      out = ⟨source.parameters,source.bounds,first⟩ := by
  unfold project at actual
  split at actual
  · rename_i fields eq
    cases found : firstField fields label with
    | none => simp [found] at actual
    | some field =>
      simp [found] at actual
      exact ⟨fields,field,eq,found,actual.symm⟩
  · contradiction

theorem project_sound (env : Env) (s : Expr) (label : Nat) (source out : Scheme)
    (actual : project source label = some out)
    (inhabited : ∃ ty, source.Instance ty)
    (typed : ∀ t, source.Instance t → Typing env s t) :
    (∃ ty, out.Instance ty) ∧ ∀ ty, out.Instance ty → Typing env (.field s label) ty := by
  obtain ⟨fields,first,shaped,visible,rfl⟩ := project_shape source label out actual
  constructor
  · obtain ⟨_,a,ok,all,_⟩ := inhabited
    exact ⟨first.subst a,a,ok,fun b h => by cases b <;> exact all _ h,rfl⟩
  · rintro t ⟨a,ok,all,rfl⟩
    have sourceType := typed (source.body.subst a) ⟨a,ok,fun b h => by cases b <;> exact all _ h,rfl⟩
    rw [shaped] at sourceType
    have selected : CastExtension.fieldAt (fields.subst a) label = some (first.subst a) := by
      rw [field_after_subst, visible]
      rfl
    exact RecordOrder.project_typed_record env s (fields.subst a) label (first.subst a) sourceType selected

/-- Inversion of record width/subtyping at the named, visible field, using
one-field demands over all cast tables. -/
theorem subtype_of_field {fields : RecordTy Empty .producer} {label : Nat} {a b : MonoTy}
    (selected : CastExtension.fieldAt fields label = some a)
    (comparison : Subtype (.record fields) (.record (.cons label b .nil))) :
    Subtype a b := by
  intro casts demand accepted
  have singleton : Accepts casts (.record (.cons label b .nil))
      (.record (.cons label demand .nil)) := by
    apply (RecordOrder.record_acceptance _ _ _).mpr
    intro used need known
    by_cases same : label = used
    · subst used
      simp [CastExtension.fieldAt] at known
      subst need
      exact ⟨b,by simp [CastExtension.fieldAt],accepted⟩
    · simp [CastExtension.fieldAt,same] at known
  have actual := (RecordOrder.record_acceptance _ _ _).mp (comparison casts _ singleton)
    label demand (by simp [CastExtension.fieldAt])
  obtain ⟨chosen,eq,found⟩ := actual
  rw [selected] at eq
  cases eq
  exact found

theorem project_covers (source out : Scheme) (label : Nat) (target : MonoTy)
    (actual : project source label = some out)
    (cover : ∃ t, source.Instance t ∧ Subtype t (.record (.cons label target .nil))) :
    ∃ t, out.Instance t ∧ Subtype t target := by
  obtain ⟨fields,first,shaped,visible,rfl⟩ := project_shape source label out actual
  obtain ⟨input,⟨a,ok,all,shape⟩,below⟩ := cover
  subst input
  rw [shaped] at below
  have reads : CastExtension.fieldAt (fields.subst a) label = some (first.subst a) := by
    rw [field_after_subst,visible]; rfl
  exact ⟨first.subst a,⟨a,ok,fun b h => by cases b <;> exact all _ h,rfl⟩,subtype_of_field reads below⟩

/-- Keep the entire source packet and add a fresh producer for the field.
This covers fields of results whose syntactic head is a parameter, union,
or bottom. No source-bound solver decision is encoded in the packet. -/
abbrev bounded (source : Scheme) (label : Nat) : Scheme :=
  let dst := Apply.rightIndex source.parameters (0 : Fin 1)
  ⟨source.parameters+1,
    .subtype (source.body.subst (fun _ i => .param (Apply.leftIndex 1 i)))
      (.record (.cons label (.param dst) .nil)) ::
      source.bounds.map (Apply.mapBound (Apply.leftIndex 1)),
    .param dst⟩

theorem bounded_unpack (source : Scheme) (label : Nat) (out : MonoTy)
    (used : (bounded source label).Instance out) :
    ∃ t, source.Instance t ∧ Subtype t (.record (.cons label out .nil)) := by
  obtain ⟨a,coherent,all,rfl⟩ := used
  let low : (p : Polarity) → Fin source.parameters → Ty Empty p :=
    fun p i => a p (Apply.leftIndex 1 i)
  refine ⟨source.body.subst low,⟨low,fun i => coherent (Apply.leftIndex 1 i),?_,rfl⟩,?_⟩
  · intro c hc
    have rest : Apply.Holds a (Apply.mapBound (Apply.leftIndex 1) c) := by
      have picked : Apply.mapBound (Apply.leftIndex 1) c ∈ (bounded source label).bounds :=
        List.mem_cons_of_mem _ (List.mem_map_of_mem hc)
      cases c <;> exact all _ picked
    have inherited := (Apply.holds_mapBound (Apply.leftIndex 1) a c).mp rest
    cases c <;> exact inherited
  · let dst := Apply.rightIndex source.parameters (0 : Fin 1)
    have fresh : Subtype ((source.body.subst (fun _ i => .param (Apply.leftIndex 1 i))).subst a)
        (.record (.cons label (a .producer dst) .nil)) :=
      all _ List.mem_cons_self
    rw [Apply.subst_rename] at fresh
    exact fresh

theorem bounded_pack (source : Scheme) (label : Nat) (t out : MonoTy)
    (instanceIn : source.Instance t) (below : Subtype t (.record (.cons label out .nil))) :
    (bounded source label).Instance out := by
  obtain ⟨a,coherent,all,rfl⟩ := instanceIn
  let extra : (p : Polarity) → Fin 1 → Ty Empty p := fun p _ =>
    match p with | .demand => .never | .producer => out
  let joined := Apply.joinAssignment a extra
  have old := Apply.join_left a extra
  have last : joined .producer (Apply.rightIndex source.parameters (0 : Fin 1)) = out := congrFun (congrFun (Apply.join_right a extra) .producer) (0 : Fin 1)
  refine ⟨joined,?_,?_,last⟩
  · intro i casts k q test
    by_cases lo : i.val < source.parameters
    · simp [joined,Apply.joinAssignment,lo] at test ⊢
      exact coherent _ casts k q test
    · simp [joined,Apply.joinAssignment,lo,extra]
      exact FunctionOrder.neverProbe casts k q
  · intro b used
    have property : Apply.Holds joined b := by
      rcases List.mem_cons.mp used with special | inherited
      · subst b
        change Subtype ((source.body.subst (fun _ i => .param (Apply.leftIndex 1 i))).subst joined)
          (.record (.cons label (joined .producer (Apply.rightIndex source.parameters (0 : Fin 1))) .nil))
        rw [Apply.subst_rename,old,last]
        exact below
      · obtain ⟨origin,mem,rfl⟩ := List.mem_map.mp inherited
        apply (Apply.holds_mapBound (Apply.leftIndex 1) joined origin).mpr
        rw [old]
        cases origin <;> exact all _ mem
    cases b <;> exact property

theorem bounded_sound (env : Env) (e : Expr) (source : Scheme) (label : Nat) (t : MonoTy)
    (sound : ∀ v, source.Instance v → Typing env e v)
    (good : (bounded source label).Instance t) : Typing env (.field e label) t := by
  obtain ⟨actual,inst,bound⟩ := bounded_unpack source label t good
  exact LocalTyping.field (LocalTyping.subsume (sound actual inst) bound)

theorem packet_shape (p : Packet) (t : MonoTy) (actual : p.scheme.Instance t) :
    ∃ fields, t = .record fields := by
  obtain ⟨a,_,_,eq⟩ := actual
  exact ⟨p.fields.subst a,eq.symm⟩


private theorem singleton_covariant (label : Nat) {source target : MonoTy}
    (below : Subtype source target) :
    Subtype (.record (.cons label source .nil)) (.record (.cons label target .nil)) := by
  apply RecordOrder.covariant (RecordOrder.consCovariant label below ?_)
  intro key type impossible
  simp [CastExtension.fieldAt] at impossible

private theorem union_left (a b : MonoTy) : Subtype a (.union a b) := by
  intro c d has
  exact ((Order.accepts_union_iff c a b d).mp has).1

private theorem union_right (a b : MonoTy) : Subtype b (.union a b) := by
  intro c d has
  exact ((Order.accepts_union_iff c a b d).mp has).2

/-- A closed positive source that meets a one-field demand can be viewed as
a one-field positive record, with a payload that meets the original demand.
Bottom and unions are handled without the assumption that the source itself
has a syntactic record head. -/
theorem reveal_demanded_field (source : MonoTy) (label : Nat) (need : Demand)
    (fits : Accepts CastTable.empty source (.record (.cons label need .nil))) :
    ∃ field, Subtype source (.record (.cons label field .nil)) ∧
      Accepts CastTable.empty field need := by
  cases source with
  | param impossible => exact nomatch impossible
  | int => exact False.elim (fits 0 .records True.intro)
  | bool => exact False.elim (fits 0 .records True.intro)
  | unit => exact False.elim (fits 0 .records True.intro)
  | any => exact False.elim (fits 0 .records True.intro)
  | nominal family => exact False.elim (fits 0 .records True.intro)
  | arrow d r => exact False.elim (fits 0 .records True.intro)
  | never => exact ⟨.never, Order.never_is_bottom _, Order.never_accepts_all_demands _ _⟩
  | record fs =>
    obtain ⟨field,selected,accepted⟩ := (RecordOrder.record_acceptance _ _ _).mp fits
      label need (by simp [CastExtension.fieldAt])
    exact ⟨field,RecordOrder.singletonProjection fs label field selected,accepted⟩
  | union l r =>
    obtain ⟨lFits,rFits⟩ := (Order.accepts_union_iff _ _ _ _).mp fits
    obtain ⟨left,lSub,lHas⟩ := reveal_demanded_field l label need lFits
    obtain ⟨right,rSub,rHas⟩ := reveal_demanded_field r label need rFits
    refine ⟨.union left right,?_,(Order.accepts_union_iff _ _ _ _).mpr ⟨lHas,rHas⟩⟩
    exact (Order.union_is_join _ _ _).mpr
      ⟨Order.subtype_trans lSub (singleton_covariant label (union_left left right)),
       Order.subtype_trans rSub (singleton_covariant label (union_right left right))⟩
termination_by sizeOf source


end Yulang.Goal.Records
