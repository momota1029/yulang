import Goal.FunctionOrder

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.CastExtension

private def fieldAt {p : Polarity} : RecordTy Empty p → Nat → Option (Ty Empty p)
  | .nil, _ => none
  | .cons label type tail, q =>
    if label = q then some type else fieldAt tail q

private theorem fieldAt_size {p : Polarity} (fields : RecordTy Empty p) (label : Nat)
    (type : Ty Empty p) (found : fieldAt fields label = some type) :
    sizeOf type < sizeOf fields := by
  revert label type
  apply RecordTy.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun _ f =>
      ∀ label type, fieldAt f label = some type → sizeOf type < sizeOf f)
    (t := fields)
  all_goals try (intros; exact True.intro)
  case nil => intro mode label type found; simp [fieldAt] at found
  case cons =>
    intro mode key value tail _ ih label type found
    by_cases same : key = label
    · simp [fieldAt,same] at found
      subst type
      simp_wf
      omega
    · have nested := ih label type (by simpa [fieldAt,same] using found)
      simp_wf
      omega

private theorem step_field {p : Polarity} (casts : CastTable)
    (fits : {q : Polarity} → MonoTy → Ty Empty q → Prop)
    (fields : RecordTy Empty p) (label : Nat) (q : Probe) :
    Probe.step casts fits (.record fields) (.field label q) ↔
      ∃ type, fieldAt fields label = some type ∧ Probe.step casts fits type q := by
  apply RecordTy.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun _ f => Probe.step casts fits (.record f) (.field label q) ↔
      ∃ type, fieldAt f label = some type ∧ Probe.step casts fits type q)
    (t := fields)
  all_goals try (intros; exact True.intro)
  case nil =>
    intro mode
    change False ↔ _
    simp [fieldAt]
  case cons =>
    intro mode key type tail _ ih
    change (if key = label then Probe.step casts fits type q
          else Probe.step casts fits (.record tail) (.field label q)) ↔ _
    by_cases same : key = label
    · simp [same,fieldAt]
    · simpa [same,fieldAt] using ih

private theorem holds_field {p : Polarity} (casts : CastTable) (n : Nat)
    (fields : RecordTy Empty p) (label : Nat) (q : Probe) :
    Probe.holdsAt casts n (.record fields) (.field label q) ↔
      ∃ type, fieldAt fields label = some type ∧ Probe.holdsAt casts n type q := by
  cases n <;> exact step_field casts _ fields label q

private theorem producer_union {p q : MonoTy} (casts : CastTable) (n : Nat) (probe : Probe)
    (left : probe.holdsAt casts n p) (right : probe.holdsAt casts n q) :
    probe.holdsAt casts n (.union p q) := by
  cases n <;> cases probe <;> try exact True.intro
  all_goals exact ⟨left,right⟩

private theorem triv {p : Polarity} (casts : CastTable) (k : Nat) (t : Ty Empty p) :
    Probe.holdsAt casts k t .trivial := by
  cases t <;> cases k <;> exact True.intro

private theorem erase_depth_result (source : Demand) (target : MonoTy) (required : MonoTy)
    (wanted : Demand)
    (h : Accepts CastTable.empty (.arrow source target) (.arrow required wanted)) :
    Accepts CastTable.empty required source := by
  intro k q tested
  have atCall := h (k+1) (.call required .trivial) ⟨fun _ fact => fact,triv CastTable.empty (k+1) wanted⟩
  exact atCall.1 q tested

/-- Empty-table satisfaction implies same-table probe inclusion for every
later cast table. This does not say a check performed *with* arbitrary casts
is valid at the empty table. It follows from the fixed polarity restriction:
a producer union checks both branches and a demand intersection keeps both
sets of obligations. -/
private theorem extendsAt (limit : Nat) (producer : MonoTy) (demand : Demand)
    (cap : sizeOf producer + sizeOf demand ≤ limit)
    (emptyAccepts : Accepts CastTable.empty producer demand)
    (casts : CastTable) (k : Nat) (q : Probe) (seen : q.holdsAt casts k demand) :
    q.holdsAt casts k producer := by
  induction limit using Nat.strongRecOn generalizing producer demand casts k q with
  | ind limit ih =>
    have proceed (p : MonoTy) (d : Demand)
        (lower : sizeOf p + sizeOf d < sizeOf producer + sizeOf demand)
        (h : Accepts CastTable.empty p d) (c : CastTable) (i : Nat) (b : Probe)
        (seenD : b.holdsAt c i d) : b.holdsAt c i p :=
      ih (sizeOf p + sizeOf d) (Nat.lt_of_lt_of_le lower cap) p d
        (Nat.le_refl _) h c i b seenD
    cases producer
    case param name => exact nomatch name
    case never => exact FunctionOrder.neverProbe casts k q
    case union p r =>
      have both := (Order.accepts_union_iff _ _ _ _).mp emptyAccepts
      exact producer_union casts k q (proceed p demand (by simp_wf; omega) both.1 casts k q seen)
        (proceed r demand (by simp_wf; omega) both.2 casts k q seen)
    all_goals cases demand
    all_goals try (rename_i name; exact Empty.elim name)
    all_goals try
      (rename_i left right
       have both := (Order.accepts_inter_iff _ _ _ _).mp emptyAccepts
       rcases (Order.demand_inter_probes casts left right k q).mp seen with h | h
       · exact proceed _ left (by simp_wf; omega) both.1 casts k q h
       · exact proceed _ right (by simp_wf; omega) both.2 casts k q h)
    all_goals try first
      | exact False.elim (by simpa [Probe.holdsAt, Probe.step, CastTable.empty] using (emptyAccepts 0 .int (Or.inl rfl)))
      | exact False.elim (by simpa [Probe.holdsAt, Probe.step, CastTable.empty] using (emptyAccepts 0 .bool (Or.inl rfl)))
      | exact False.elim (by simpa [Probe.holdsAt, Probe.step, CastTable.empty] using (emptyAccepts 0 .unit (Or.inl rfl)))
      | exact False.elim (by simpa [Probe.holdsAt, Probe.step, CastTable.empty] using (emptyAccepts 0 .records True.intro))
      | exact False.elim (by simpa [Probe.holdsAt, Probe.step, CastTable.empty] using (emptyAccepts 0 .int True.intro))
      | exact False.elim (by simpa [Probe.holdsAt, Probe.step, CastTable.empty] using (emptyAccepts 0 .bool True.intro))
      | exact False.elim (by simpa [Probe.holdsAt, Probe.step, CastTable.empty] using (emptyAccepts 0 (.call .never .trivial) ⟨True.intro, triv CastTable.empty 0 _⟩))
    case arrow.arrow pIn pOut dIn dOut =>
      have domain := erase_depth_result pIn pOut dIn dOut emptyAccepts
      have result := FunctionOrder.arrow_output CastTable.empty pIn pOut dIn dOut emptyAccepts
      cases k <;> cases q <;> try exact seen
      case zero.call argument test =>
        exact ⟨True.intro, proceed pOut dOut (by simp_wf; omega) result casts 0 test seen.2⟩
      case succ.call k argument test =>
        exact ⟨fun probe needed => seen.1 probe (domain k probe needed),
          proceed pOut dOut (by simp_wf; omega) result casts (k+1) test seen.2⟩
    case record.record pFields dFields =>
      cases q <;> try (cases k <;> exact seen)
      case field label test =>
        obtain ⟨d, dFound, seenOut⟩ := (holds_field _ _ _ _ _).mp seen
        have haveField := emptyAccepts 0 (.field label .trivial)
          ((holds_field _ _ _ _ _).mpr ⟨d,dFound,triv _ _ _⟩)
        obtain ⟨p, pFound, _⟩ := (holds_field _ _ _ _ _).mp haveField
        have inner : Accepts CastTable.empty p d := by
          intro depth probe need
          obtain ⟨other,same,good⟩ := (holds_field _ _ _ _ _).mp
            (emptyAccepts depth (.field label probe)
              ((holds_field _ _ _ _ _).mpr ⟨d,dFound,need⟩))
          rw [pFound] at same
          cases same
          exact good
        have pSmall := fieldAt_size pFields label p pFound
        have dSmall := fieldAt_size dFields label d dFound
        exact (holds_field _ _ _ _ _).mpr
          ⟨p,pFound,proceed p d (by simp_wf; omega) inner casts k test seenOut⟩
    case nominal.nominal src dst =>
      have eq : src = dst := by
        simpa [Probe.holdsAt, Probe.step, CastTable.empty] using (emptyAccepts 0 (.nominal dst) (Or.inl rfl))
      subst dst
      cases k <;> cases q <;> exact seen
    all_goals try (cases k <;> cases q <;> simp_all [Probe.holdsAt, Probe.step]; done)
    all_goals
      rename_i target
      exact False.elim (by simpa [Probe.holdsAt, Probe.step, CastTable.empty] using (emptyAccepts 0 (.nominal target) (Or.inl rfl)))

theorem empty_accepts_extends (producer : MonoTy) (demand : Demand)
    (emptyAccepts : Accepts CastTable.empty producer demand)
    (casts : CastTable) (k : Nat) (q : Probe) (seen : q.holdsAt casts k demand) :
    q.holdsAt casts k producer :=
  extendsAt _ producer demand (Nat.le_refl _) emptyAccepts casts k q seen

theorem empty_accepts_iff_all_same_probes (producer : MonoTy) (demand : Demand) :
    Accepts CastTable.empty producer demand ↔
      ∀ (casts : CastTable) (depth : Nat) (q : Probe), q.holdsAt casts depth demand →
        q.holdsAt casts depth producer :=
  ⟨empty_accepts_extends producer demand, fun all => all CastTable.empty⟩

private def Reads (input : Demand) {p : Polarity} (type : Ty Empty p) : Prop :=
  ∀ (casts : CastTable) (depth : Nat) (q : Probe), q.holdsAt casts depth type →
    q.holdsAt casts depth input

private def BindingReadBack (ctx : List Binding) (expr : Expr) :
    {p : Polarity} → Ty Empty p → Prop
  | .producer, out =>
    match expr with
    | .var i => ∀ d, ctx[i]? = some (.parameter d) →
        ∃ base : MonoTy, Reads d base ∧ Subtype base out
    | _ => True
  | .demand, need =>
    match expr with
    | .var i => ∀ d, ctx[i]? = some (.parameter d) → Reads d need
    | _ => True

private theorem read_parameter {enums : List EnumDecl} {ctx : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (typed : LocalTyping enums ctx e t) :
    BindingReadBack ctx e t := by
  apply LocalTyping.rec (motive_1 := fun scope e {_} ty _ => BindingReadBack scope e ty)
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True) (t := typed)
  all_goals try (intros; exact True.intro)
  case var =>
    intro p scope i bind t known read _
    cases p with
    | producer =>
      intro d lookup
      have same := Option.some.inj (known.symm.trans lookup)
      subst bind
      cases read with
      | parameter direct => exact ⟨t,direct,Order.subtype_refl _⟩
    | demand =>
      intro d lookup
      have same := Option.some.inj (known.symm.trans lookup)
      subst bind
      cases read with
      | parameter direct => exact direct
  case letValue => intro p; cases p <;> intros <;> exact True.intro
  case letMono => intro p; cases p <;> intros <;> exact True.intro
  case field => intro p; cases p <;> intros <;> exact True.intro
  case subsume =>
    intro scope expr base target prior smaller ih
    cases expr <;> try exact True.intro
    intro d found
    obtain ⟨b,read,low⟩ := ih d found
    exact ⟨b,read,Order.subtype_trans low smaller⟩
  case check =>
    intro scope expr source demand prior fits ih
    cases expr <;> try exact True.intro
    intro d found casts depth q onDemand
    obtain ⟨base,read,lower⟩ := ih d found
    have emptyFits := lower CastTable.empty demand fits
    exact read casts depth q (empty_accepts_extends base demand emptyFits casts depth q onDemand)

/-- A local parameter used as a checked argument needs only the direct
demand rule. Going through a produced type, subsumption and an empty-table
check does not introduce a second class of demand solutions. -/
theorem parameter_check_iff (enums : List EnumDecl) (ctx : List Binding) (i : Nat)
    (input demand : Demand) (found : ctx[i]? = some (.parameter input)) :
    LocalTyping enums ctx (.var i) demand ↔
      ∀ (casts : CastTable) (depth : Nat) (q : Probe), q.holdsAt casts depth demand →
        q.holdsAt casts depth input :=
  ⟨fun checked => read_parameter checked input found,
    fun demandProof => LocalTyping.var found (BindingTyping.parameter demandProof)⟩

end Yulang.Goal.CastExtension
