import Yulang.GeneralDeclarativeI65I74SurfaceS3NominalWhereOrder579
import Yulang.GeneralDeclarativeI65I74SourceSupplyOrigins502

/-! Authored value-side diagnostic for the same physical boundary.
No nominal classification, applicable mark, or C561 author event is
obtained from the result. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579
open GeneralDeclarativeHead320 (Equation)
open GeneralNominalCenteredHeadMatExpressions (Expr)

structure EnumRead where
  enumSource : Nat
  slot : Nat
  rawOrdinal : Nat
  constructorKey : Nat
  deriving DecidableEq, Repr

/-- This reader joins the actual lexical item owner with its own raw
position. Merely supplying an expression with the same constructor
later in the raw queue cannot authorize it. -/
def readEnumOperand (p : TypedPrefix) : Option EnumRead :=
  match p.call.item with
  | .earlierReturn .. => none
  | .writtenEnum source _ _ =>
    match p.equations[1]? with
    | none => none
    | some row =>
      match row.right with
      | .nominal ctor [] =>
        if row.left = p.call.itemSlot ∧ ctor = key source then some ⟨source,row.left,1,ctor⟩ else none
      | _ => none

private theorem named_source_item_has_original_statements {f : File} {o : Operand} {i : Nat}
    (hm : SourceItem f o (.inl i)) :
    ∃ n tag, o = .variant n tag ∧ EnumAt f i n tag := by
  change Sum.inl i ∈ f.statements.zipIdx.filterMap _ at hm
  obtain ⟨⟨row,j⟩,z,e⟩ := List.mem_filterMap.mp hm
  have hget := List.mem_zipIdx_iff_getElem?.mp z
  cases er : row.value <;> cases eo : o <;> simp only [er,eo] at e <;> try contradiction
  case enum.variant a b n tag =>
    split at e
    · rename_i h
      obtain ⟨rfl,rfl⟩ := h
      have jd : j = i := Sum.inl.inj (Option.some.inj e)
      subst j
      exact ⟨a,b,rfl,by simp [EnumAt,atStmt,hget,er]⟩
    · contradiction
  case recursive.recCall =>
    split at e
    · cases Option.some.inj e
    · contradiction

/-- All authored enum rows in this single written variant have the
same original owner by source-name uniqueness, not by key guessing. -/
private theorem written_enum_row_owner {f : File} {q : Nat} {c : Call}
    {i j : Nat} {n tag : String} (sc : SyntaxScope f)
    (orig : WrittenItem f q c (.writtenEnum i n tag))
    (m : SourceItem f c.item.value (.inl j)) : j = i := by
  obtain ⟨name,t,shape,owner⟩ := named_source_item_has_original_statements m
  simp only [WrittenItem,shape] at orig
  obtain ⟨rfl,rfl,first,_⟩ := orig
  exact Coherence576.written_enum_owner_unique sc owner first

/-- The authored enum evidence at position 1 comes from emission,
retains the same original source ordinal in the tagged stream,
and is not looked up by choosing a matching equation later. -/
theorem written_enum_has_first_original_item_row {f : File} {q : Nat} {c : Call}
    {i : Nat} {n tag : String} (sc : SyntaxScope f)
    (orig : WrittenItem f q c (.writtenEnum i n tag)) :
    (Raw576.equations f q c)[1]? = some (NamedItemRow q i) ∧
      (Raw578.tagged f q c)[1]? = some (NamedItemRow q i,.enumItem i) := by
  have m : SourceItem f c.item.value (.inl i) := by
    cases e : c.item.value <;> simp only [WrittenItem,e] at orig <;> try contradiction
    exact orig.2.2.2
  have any : (NamedItemRow q i,.enumItem i) ∈
      (sourceItems f c.item.value).filterMap (Raw578.itemTag q) :=
    List.mem_filterMap.mpr ⟨.inl i,m,rfl⟩
  have only : ∀ x ∈ (sourceItems f c.item.value).filterMap (Raw578.itemTag q),
      x = (NamedItemRow q i,.enumItem i) := by
    intro x hx
    obtain ⟨a,ha,he⟩ := List.mem_filterMap.mp hx
    cases a with
    | inr j => contradiction
    | inl j =>
      have eq : j = i := written_enum_row_owner sc orig ha
      subst j
      exact (Option.some.inj he).symm
  have ht : (Raw578.tagged f q c)[1]? = some (NamedItemRow q i,.enumItem i) := by
    unfold Raw578.tagged
    cases cat : (sourceItems f c.item.value).filterMap (Raw578.itemTag q) with
    | nil => simp [cat] at any
    | cons hd tl =>
      have eq := only hd (by rw [cat]; exact List.mem_cons_self)
      simp [eq]
  refine ⟨?_,ht⟩
  rw [←Raw578.erase_tags,List.getElem?_map,ht]
  rfl

theorem written_enum_operand_is_read_from_original_lowering {f : File} {q : Nat} {c : Call}
    {i : Nat} {n tag : String} (sc : SyntaxScope f)
    (orig : WrittenItem f q c (.writtenEnum i n tag)) :
    readEnumOperand (Lower576.fromOrigin f q c (.writtenEnum i n tag)) =
      some ⟨i,itemType q,1,key i⟩ := by
  have placed := (written_enum_has_first_original_item_row sc orig).1
  simp [readEnumOperand,Lower576.fromOrigin,Lower576.callTyping,placed,NamedItemRow]

theorem recursive_origin_is_not_enum_authority {p : TypedPrefix} {i k : Nat} {name param : String}
    (origin : p.call.item = .earlierReturn i name param k) : readEnumOperand p = none := by
  simp [readEnumOperand,origin]

/-- Local soundness does not depend on which p made it to the boundary:
a positive result exposes the exact original-origin field and exact
physical equation, with no read-by-search shortcut. -/
theorem enum_receipt_replays {p : TypedPrefix} {r : EnumRead}
    (ok : readEnumOperand p = some r) :
    (∃ n tag, p.call.item = .writtenEnum r.enumSource n tag) ∧
      r.rawOrdinal = 1 ∧ r.slot = p.call.itemSlot ∧ r.constructorKey = key r.enumSource ∧
      p.equations[r.rawOrdinal]? = some ⟨r.slot,.nominal r.constructorKey []⟩ := by
  cases org : p.call.item with
  | earlierReturn => simp [readEnumOperand,org] at ok
  | writtenEnum source name tag =>
    simp only [readEnumOperand,org] at ok
    cases row : p.equations[1]? with
    | none => simp [row] at ok
    | some a =>
      simp only [row] at ok
      split at ok
      · rename_i ctor form
        split at ok
        · rename_i guards
          cases Option.some.inj ok
          have full : a = ⟨a.left,.nominal ctor []⟩ := by cases a; simp_all
          exact ⟨⟨name,tag,rfl⟩,rfl,guards.1,guards.2,row.trans (congrArg some full)⟩
        · contradiction
      · contradiction

/-- In a successful surface lowering, a positive value receipt can
be traced independently both to the original constructor spelling
and to the same raw ordinal in the tagged original event stream. -/
theorem lowered_enum_receipt_traces_original {f : File} {q : Nat} {c : Call} {t : Tape}
    {p : TypedPrefix} {r : EnumRead} (sc : SyntaxScope f) (ht : ExactTape f q c t)
    (lowered : Lower576.lower t = some p) (good : readEnumOperand p = some r) :
    ∃ n tag, WrittenItem f q c (.writtenEnum r.enumSource n tag) ∧
      (Raw578.tagged f q c)[r.rawOrdinal]? =
        some (NamedItemRow q r.enumSource,.enumItem r.enumSource) := by
  rw [Coherence576.lower_exact_tape_read_formula ht] at lowered
  obtain ⟨a,chosen,hp⟩ := Option.map_eq_some_iff.mp lowered
  obtain ⟨⟨n,tag,fromP⟩,once,_,_,_⟩ := enum_receipt_replays good
  have origin : a = .writtenEnum r.enumSource n tag := by
    rw [←hp] at fromP
    exact fromP
  have actual : WrittenItem f q c a := by
    unfold Items576.itemOrigin at chosen
    apply Items576.itemCatalog_exact.mp
    cases e : Items576.itemCatalog f q c with
    | nil => simp [e] at chosen
    | cons x xs =>
      have ex : x = a := by simpa [e] using chosen
      subst x
      exact List.mem_cons_self
  rw [origin] at actual
  refine ⟨n,tag,actual,?_⟩
  rw [once]
  exact (written_enum_has_first_original_item_row sc actual).2

/-- This yields the ordinary source expression read, not a compiled
candidate Pattern or proof of any semantic constructor mode. -/
theorem enum_receipt_exposes_ordinary_expression {p : TypedPrefix} {r : EnumRead}
    (atRow : readEnumOperand p = some r) (normal : GeneralDeclarativeWhere319.State) :
    GeneralDeclarativeInlineTrace331.Read ⟨normal,p.equations⟩ .actual
      (.variable r.slot) (.nominal r.constructorKey []) [] := by
  obtain ⟨_,_,_,_,source⟩ := enum_receipt_replays atRow
  apply GeneralDeclarativeInlineTrace331.Read.expose (owner := r.slot)
      (raw := .nominal r.constructorKey [])
  · intro n bad
    cases bad
  · exact GeneralDeclarativeLowerKnown321.alias_refl _
  · exact List.mem_of_getElem? source
  · exact .nominal .nil

private theorem receipt_has_its_actual_point {p : TypedPrefix} {s : Stage} {w : WhereSeed}
    {slot : Nat} {x : Receipt} (hit : receiptAt p s slot w = some x) :
    x.pointSlot = slot ∧ x.receiverOrdinal = 0 := by
  cases e : s.registry[w.registryOrdinal]? with
  | none => simp [receiptAt,e] at hit
  | some r =>
    by_cases h : r.source = w.source ∧ matchesRole p r.declaration.role = true
    · simp [receiptAt,e,h] at hit
      subst x
      exact ⟨rfl,rfl⟩
    · simp [receiptAt,e,h] at hit

/-- The actual nominal where receipt and the separately observed enum
item refer to the very same slot and to two distinct written
equations. This requires actual S2 lowering; arbitrary supplied raw
lists need not have this alignment. -/
theorem lowered_where_and_enum_read_share_the_original_slot
    {f : File} {q : Nat} {c : Call} {t : Tape} {p : TypedPrefix} {s : Stage}
    {xs : List Receipt} {x : Receipt} {r : EnumRead}
    (ht : ExactTape f q c t) (hp : Lower576.lower t = some p)
    (whereReads : atStages p s = some xs) (part : x ∈ xs)
    (enumReceipt : readEnumOperand p = some r) :
    x.pointSlot = r.slot ∧ r.slot = itemType q ∧ x.receiverOrdinal = 0 ∧ r.rawOrdinal = 1 := by
  rw [Coherence576.lower_exact_tape_read_formula ht] at hp
  obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp hp
  have physical : argument (Lower576.fromOrigin f q c a).call.receiverSlot
      (Lower576.fromOrigin f q c a).call.listCtor (Lower576.fromOrigin f q c a).equations =
        some (itemType q) :=
    argument_from_physical_row (raw := (Lower576.fromOrigin f q c a).equations) (by rfl)
  unfold atStages at whereReads
  rw [physical] at whereReads
  have inList : x ∈ s.whereSeeds.filterMap (receiptAt (Lower576.fromOrigin f q c a) s (itemType q)) :=
    Option.some.inj whereReads ▸ part
  obtain ⟨w,_,loc⟩ := List.mem_filterMap.mp inList
  have pt := receipt_has_its_actual_point loc
  obtain ⟨_,ord,same,_,_⟩ := enum_receipt_replays enumReceipt
  exact ⟨pt.1.trans same.symm,same,pt.2,ord⟩

/-- The same physical argument can supply the old, purely structural
path locator. Its `chase` witness is taken from ordinal zero, not from
some matching downstream formula. It is not G06 or ReadPrecheckedHead. -/
theorem physical_argument_supplies_the_existing_nominal_origin_probe
    {raw : List Equation} {recv ctor slot : Nat}
    (hit : argument recv ctor raw = some slot) :
    SourceSupport502.OriginProbe502 raw (.variable recv)
      [.nominal ctor 0] (.variable slot) := by
  have source := List.mem_of_getElem? (argument_exact.mp hit)
  exact .chase source (.nominal (by rfl) .here)

/-- The shape-only child request is deliberately a projection, not
a key for identifying the parent declaration. Keep the receipt's
source ordinal until the actual elected trace is known. -/
def provisionalChildRequest (x : Receipt) : GeneralDeclarativeI65.Request :=
  ⟨x.childPath,⟨key x.parent.childRoleSource,[⟨x.pointSlot,x.pointSlot,x.pointSlot⟩],[]⟩⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579
