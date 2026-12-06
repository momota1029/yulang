import MarkedProvider672

namespace Dots.I134.C672.Binding
open Dots.I134.C672 Dots.I134.C671 Dots.I134.C670 Dots.I137.C669 Dots.I137.C667.Mask
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131

def lead := ("my ".toUTF8.data.toList : Bytes)
def between := (" () = ".toUTF8.data.toList : Bytes)

structure Binding where
  name : Bytes
  sourceBody : Bytes
  body : Body
  deriving DecidableEq, Repr

def Written (raw : Bytes) (binding : Binding) : Prop :=
  raw = lead ++ binding.name ++ between ++ binding.sourceBody ∧
    OrdinaryWord binding.name ∧ bodySyntax binding.sourceBody binding.body

def read (raw : Bytes) : Option Binding := do
  let rest ← strip lead raw
  let (n,tail) ← readWord rest
  let arg ← strip between tail
  let term ← readBareBody arg
  return ⟨n,arg,term⟩

theorem read_exact (raw : Bytes) (binding : Binding) : read raw = some binding ↔ Written raw binding := by
  unfold read
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,strip_exact,bare_body_exact]
  constructor
  · rintro ⟨rest,s,⟨n,tail⟩,head,arg,a,term,h,result⟩
    cases result
    obtain ⟨cut,word,_⟩ := (word_prefix_exact _ _ _).mp head
    change tail = between ++ arg at a
    exact ⟨by rw [s,cut,a]; simp [List.append_assoc],word,h⟩
  · rintro ⟨eq,h,b⟩
    let tail := between ++ binding.sourceBody
    have word : WordPrefix (binding.name ++ tail) binding.name tail :=
      ⟨rfl,h,canonical_ascii_words_only _ h,by intro c t matched; dsimp only [tail] at matched; cases matched; decide⟩
    exact ⟨binding.name ++ tail,by simpa only [tail,List.append_assoc] using eq,
      (binding.name,tail),(word_prefix_exact _ _ _).mpr word,binding.sourceBody,rfl,binding.body,b,rfl⟩

def bindingBodyLoc (base : Nat) (b : Binding) : Range :=
  let lo := base + lead.length + b.name.length + between.length
  ⟨lo,lo+b.sourceBody.length⟩

theorem an_authored_binding_supplies_its_body_bytes (raw : Bytes) (b : Binding)
    (h : Written raw b) :
    originalSlice raw (bindingBodyLoc 0 b) = b.sourceBody := by
  obtain ⟨eq,_,_⟩ := h
  have e := middle_original_slice (lead ++ b.name ++ between) b.sourceBody []
  rw [eq]
  simpa only [bindingBodyLoc,List.append_assoc,List.append_nil,List.length_append,Nat.zero_add,Nat.add_assoc] using e

structure Location where
  sourceBlock : Block
  binding : Binding
  deriving DecidableEq, Repr

def atOne (b : Block) (target : Bytes) : Option Location := do
  let parsed ← read b.text.toUTF8.data.toList
  if parsed.name = target then some ⟨b,parsed⟩ else none

def matchesBinding (blocks : List Block) (target : Bytes) : List Location :=
  blocks.filterMap (fun b => atOne b target)

def bindingQuery (files : List OriginalFile) (path : String) (name : Bytes) :
    Option (Location × Query) := do
  let scope ← readEntry files path
  let [binding] := matchesBinding scope.core name | none
  return (binding,⟨path,bindingBodyLoc binding.sourceBlock.origin.lo binding.binding⟩)

theorem nominated_binding_requires_original_whole_block
    (blocks : List Block) (name : Bytes) (loc : Location) (h : loc ∈ matchesBinding blocks name) :
    loc.sourceBlock ∈ blocks ∧ loc.binding.name = name ∧
      Written loc.sourceBlock.text.toUTF8.data.toList loc.binding := by
  obtain ⟨b,bm,mat⟩ := List.mem_filterMap.mp h
  obtain ⟨parsed,found,result⟩ := Option.bind_eq_some_iff.mp mat
  by_cases same : parsed.name = name
  · have eq : Location.mk b parsed = loc := by simpa [same] using result
    cases eq
    exact ⟨bm,same,(read_exact _ _).mp found⟩
  · simp [same] at result

theorem picked_body_location_is_from_the_lexical_original
    (files : List OriginalFile) (path : String) (name : Bytes)
    (loc : Location) (q : Query) (chosen : bindingQuery files path name = some (loc,q)) :
    ∃ r, EntryReadWritten files path r ∧ IsOriginalBlock r.file loc.sourceBlock ∧
      Written loc.sourceBlock.text.toUTF8.data.toList loc.binding ∧ loc.binding.name = name ∧
      q.consumer = path ∧ q.window = bindingBodyLoc loc.sourceBlock.origin.lo loc.binding := by
  unfold bindingQuery at chosen
  obtain ⟨r,read,selected⟩ := Option.bind_eq_some_iff.mp chosen
  change (match matchesBinding r.core name with
    | [out] => some (out,⟨path,bindingBodyLoc out.sourceBlock.origin.lo out.binding⟩)
    | _ => none) = some (loc,q) at selected
  split at selected
  next found exactOne =>
    cases selected
    have active := nominated_binding_requires_original_whole_block r.core name loc (by simp [exactOne])
    have authored := (direct_entry_exact _ _ _).mp read
    obtain ⟨bs,part,_,core⟩ := authored.2.2.1
    have rawBlock : loc.sourceBlock ∈ bs := by
      have inCore := active.1
      rw [core] at inCore
      exact List.drop_subset _ _ inCore
    have orig := readOriginalBlocks_authentic ((original_blocks_exact _ _).mpr part) rawBlock
    exact ⟨r,authored,orig,active.2.2,active.2.1,rfl,rfl⟩
  next => contradiction

theorem exact_absolute_body_origin (f : OriginalFile) (loc : Location)
    (rawBlock : IsOriginalBlock f loc.sourceBlock)
    (spelling : Written loc.sourceBlock.text.toUTF8.data.toList loc.binding) :
    BodyOriginWritten f.bytes.data.toList
      (bindingBodyLoc loc.sourceBlock.origin.lo loc.binding) loc.binding.body := by
  let raw := f.bytes.data.toList
  let lo := loc.sourceBlock.origin.lo
  let hi := loc.sourceBlock.origin.hi
  let pre := raw.take lo
  let post := raw.drop hi
  obtain ⟨_,strict,bound,eq⟩ := rawBlock
  change lo < hi at strict
  change hi ≤ raw.length at bound
  have tex : (raw.drop lo).take (hi-lo) = loc.sourceBlock.text.toUTF8.data.toList := by
    have eq' := congrArg (fun a : ByteArray => a.data.toList) eq
    simpa only [raw,lo,hi,ByteArray.data_extract,Array.toList_extract,List.extract_eq_take_drop] using eq'
  have z := List.take_append_drop (hi-lo) (raw.drop lo)
  rw [tex,List.drop_drop,Nat.add_sub_of_le (by omega : lo ≤ hi)] at z
  have all : raw = pre ++ loc.sourceBlock.text.toUTF8.data.toList ++ post := by
    have left := List.take_append_drop lo raw
    simpa only [pre,post,List.append_assoc,z] using left.symm
  obtain ⟨shape,_,body⟩ := spelling
  rw [shape] at all
  let beforeBody := pre ++ lead ++ loc.binding.name ++ between
  have exactRaw : raw = beforeBody ++ loc.binding.sourceBody ++ post := by
    simpa only [beforeBody,List.append_assoc] using all
  have preLength : pre.length = lo := by
    simp [pre,List.length_take,Nat.min_eq_left (by omega : lo ≤ raw.length)]
  have prefixLength : beforeBody.length = lo + lead.length + loc.binding.name.length + between.length := by
    simp [beforeBody,preLength,Nat.add_assoc]
  have bodyPositive : 0 < loc.binding.sourceBody.length := by
    cases tag : loc.binding.body with
    | pureTrue => simp [tag,bodySyntax] at body; simp [body]
    | direct0 f o =>
      have orig := qualified_body_has_both_verbatim_names _ _ _ (by simpa [tag] using body)
      simp [orig]; omega
  change BodyOriginWritten raw (bindingBodyLoc lo loc.binding) loc.binding.body
  unfold BodyOriginWritten bindingBodyLoc
  dsimp only
  refine ⟨by omega,?_,?_⟩
  · have total := congrArg List.length exactRaw
    simp only [List.length_append,prefixLength] at total
    omega
  · have slice := middle_original_slice beforeBody loc.binding.sourceBody post
    rw [← exactRaw,prefixLength] at slice
    simpa [slice] using body

def effectOfBinding (files : List OriginalFile) (path : String) (name : Bytes) : Option Marked.Origin := do
  let (loc,q) ← bindingQuery files path name
  match loc.binding.body with
  | .pureTrue => none
  | .direct0 _ _ => Marked.scan files q

theorem pure_authored_binding_never_uses_an_effect_declaration
    (files : List OriginalFile) (path : String) (name : Bytes) (loc : Location) (q : Query)
    (picked : bindingQuery files path name = some (loc,q)) (pure' : loc.binding.body = .pureTrue) :
    effectOfBinding files path name = none := by
  simp [effectOfBinding,picked,pure']

theorem selected_effect_and_authored_function_name_share_the_original_body
    (files : List OriginalFile) (path : String) (name : Bytes) (out : Marked.Origin)
    (run : effectOfBinding files path name = some out) :
    ∃ (r : ReadEntry) (loc : Location) (q : Query), EntryReadWritten files path r ∧ IsOriginalBlock r.file loc.sourceBlock ∧
      loc.binding.name = name ∧ q.consumer = path ∧
      q.window = bindingBodyLoc loc.sourceBlock.origin.lo loc.binding ∧
      loc.binding.body = .direct0 out.names.family out.names.operation ∧ Marked.AuthoredResult files q out := by
  unfold effectOfBinding at run
  obtain ⟨⟨loc,q⟩,pick,e⟩ := Option.bind_eq_some_iff.mp run
  cases h : loc.binding.body with
  | pureTrue => simp [h] at e
  | direct0 f o =>
    have final : Marked.scan files q = some out := by simpa [h] using e
    obtain ⟨r,scope,block,binding,nameEq,pathEq,qSpan⟩ :=
      picked_body_location_is_from_the_lexical_original files path name loc q pick
    have actual := (Marked.scoped_scan_exact _ _ _).mp final
    obtain ⟨r',scope',_,physical,_⟩ := actual
    have same : r = r' := by
      rw [pathEq] at scope'
      exact Option.some.inj (((direct_entry_exact _ _ _).mpr scope).symm.trans
        ((direct_entry_exact _ _ _).mpr scope'))
    subst r'
    have detector := exact_absolute_body_origin r.file loc block binding
    rw [← qSpan] at detector
    have exactKind : loc.binding.body = .direct0 out.names.family out.names.operation :=
      Option.some.inj (((body_origin_exact _ _ _).mpr detector).symm.trans
        ((body_origin_exact _ _ _).mpr physical))
    exact ⟨r,loc,q,scope,block,nameEq,pathEq,qSpan,exactKind,(Marked.scoped_scan_exact _ _ _).mp final⟩

#print axioms read_exact
#print axioms an_authored_binding_supplies_its_body_bytes
#print axioms nominated_binding_requires_original_whole_block
#print axioms picked_body_location_is_from_the_lexical_original
#print axioms exact_absolute_body_origin
#print axioms pure_authored_binding_never_uses_an_effect_declaration
#print axioms selected_effect_and_authored_function_name_share_the_original_body
end Dots.I134.C672.Binding
