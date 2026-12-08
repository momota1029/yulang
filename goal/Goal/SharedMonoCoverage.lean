import Goal.LexicalCoverage
import Goal.SharedMonoLocality

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.SharedMonoCoverage

open Lexical LexicalLocality SharedMono SharedMonoLocality

def Kept {n : Nat} (base model : Assignment n) (limit : Nat) : Prop :=
  ∀ p i, i.val < limit → model p i = base p i

structure Model {n : Nat} (base a : Assignment n) (limit : Nat) (packet : Packet n)
    (locals : List Demand := []) : Prop where
  compatible : Intro.Compatible a
  bounds : BoundModel a packet.bounds
  kept : Kept base a limit
  needs : ∀ need ∈ packet.needs, Meets a locals need

private theorem keptSplice {n : Nat} {base a b : Assignment n} {limit : Nat} (cut : Nat)
    (h1 : Kept base a limit) (h2 : Kept base b limit) : Kept base (splice a b cut) limit := by
  intro p i inside
  by_cases lower : i.val < cut
  · simpa [splice,lower] using h1 p i inside
  · simpa [splice,lower] using h2 p i inside

private def setView {n : Nat} (a : Assignment n) (key : Fin n) (d : Demand) (v : MonoTy) : Assignment n :=
  fun p i => if i = key then
    match p with | .producer => v | .demand => d
  else a p i

private theorem set_ok {n : Nat} (a : Assignment n) (key : Fin n) (d : Demand) (v : MonoTy)
    (ok : Intro.Compatible a)
    (fit : ∀ (c : CastTable) (k : Nat) (q : Probe), q.holdsAt c k v → q.holdsAt c k d) : Intro.Compatible (setView a key d v) := by
  intro i c k q h
  by_cases same : i = key
  · simpa [setView,same] using fit c k q (by simpa [setView,same] using h)
  · simpa [setView,same] using ok i c k q (by simpa [setView,same] using h)

private theorem set_kept {n : Nat} {base a : Assignment n} {limit : Nat} (key : Fin n)
    (d : Demand) (v : MonoTy) (large : limit≤key.val) (saved : Kept base a limit) :
    Kept base (setView a key d v) limit := by
  intro p i low
  have diff : i ≠ key := fun eq => by rw [eq] at low; omega
  simpa [setView,diff] using saved p i low

private theorem anyFor (d : Demand) (c : CastTable) (k : Nat) (q : Probe)
    (seen : q.holdsAt c k (.any : MonoTy)) : q.holdsAt c k d := by
  cases k <;> cases q <;> simp_all [Probe.holdsAt,Probe.step]

def insertRead {n m : Nat} (base : Assignment n) (a : Assignment m)
    (start : Nat) : Assignment n :=
  fun p i => if fits : start≤i.val ∧ i.val<start+m then
    a p ⟨i.val-start,by omega⟩
  else base p i

theorem insert_ok {n m : Nat} (base : Assignment n) (a : Assignment m) (start : Nat)
    (hbase : Intro.Compatible base) (ha : Intro.Compatible a) :
    Intro.Compatible (insertRead base a start) := by
  intro key c k q seen
  by_cases fits : start≤key.val ∧ key.val<start+m
  · simpa [insertRead,fits] using ha ⟨key.val-start,by omega⟩ c k q (by simpa [insertRead,fits] using seen)
  · simpa [insertRead,fits] using hbase key c k q (by simpa [insertRead,fits] using seen)

theorem insert_kept {n m : Nat} (base : Assignment n) (a : Assignment m) (start limit : Nat)
    (later : limit≤start) : Kept base (insertRead base a start) limit := by
  intro p i hi
  have no : ¬ start≤i.val ∧ i.val<start+m := by omega
  simp [insertRead,no]

private theorem insert_read {n : Nat} (sig : Signature) (base : Assignment n)
    (a : Assignment sig.parameters) (start : Nat) (room : start+sig.parameters≤n) :
    (renamedSignature sig start room).subst (insertRead base a start) = (sig.body.toTy .producer).subst a := by
  let shift : Fin sig.parameters → Fin n := fun i => ⟨start+i.val,by have h := i.isLt; omega⟩
  change ((sig.body.toTy .producer).subst (fun _ i => .param (shift i))).subst (insertRead base a start) = _
  rw [Apply.subst_rename]
  congr 1
  funext p i
  have block : start≤(shift i).val ∧ (shift i).val<start+sig.parameters := by
    have small := i.isLt
    change start≤start+i.val ∧ start+i.val<start+sig.parameters
    omega
  simp [insertRead,block,shift]

private theorem transfer {n : Nat} {base a b : Assignment n} {limit : Nat} {pack : Packet n}
    {locals : List Demand}
    (before : Model base a limit pack locals) (ok : Intro.Compatible b) (saved : Kept base b limit)
    (eq : InterpretEq a b pack) : Model base b limit pack locals := by
  refine ⟨ok,fun c mem => (eq.constraints c mem).mp (before.bounds c mem),saved,?_⟩
  intro needed used
  have same := eq.demands needed used
  have old := before.needs needed used
  unfold Meets at old ⊢
  rw [← same]
  exact old

private theorem root_model {n : Nat} {base a : Assignment n} {limit : Nat} {pack : Packet n}
    (before : Model base a limit pack) (locals : List Demand) :
    Model base a limit pack locals := by
  refine ⟨before.compatible,before.bounds,before.kept,?_⟩
  intro need use
  obtain ⟨v,notThere,_⟩ := before.needs need use
  simp at notThere

def Result {n : Nat} (a : Assignment n) (pack : Packet n) :
    {p : Polarity} → Ty Empty p → Prop
  | .producer, value => Subtype (pack.body.subst a) value
  | .demand, need => Accepts CastTable.empty (pack.body.subst a) need

private def Covered (env : Env) (bank n limit : Nat) (base : Assignment n)
    (reader : Nat → Option (Packet n)) (binding : Binding) (ctx : List Binding) (expr : Expr) :
    {p : Polarity} → Ty Empty p → Prop
  | p, target =>
    ∀ locals : List Demand, ctx = scopeScoped env binding locals →
      ∀ start pack, limit≤start → SharedMono.emitWith env bank reader locals.length start expr = some pack →
      (match p with | .producer => True | .demand => localPath locals.length expr = none) →
      ∃ a, Model base a limit pack locals ∧ Result a pack target

private def CoveredRow (env : Env) (bank n limit : Nat) (base : Assignment n)
    (reader : Nat → Option (Packet n)) (binding : Binding) (ctx : List Binding) (fields : List (Nat × Expr))
    (target : RecordTy Empty .producer) : Prop :=
  ∀ locals : List Demand, ctx = scopeScoped env binding locals →
    ∀ start row, limit≤start → SharedMono.emitRowsWith env bank reader locals.length start fields = some row →
    ∃ a, Model base a limit row.asValue locals ∧ RecordOrder.Pairs (row.shape.subst a) target

def ReadingAgreement {n : Nat} (bank limit : Nat) (base : Assignment n)
    (reader : Nat → Option (Packet n)) : Prop :=
  ∀ a b, Kept base a limit → Kept base b limit → ReadAgreement bank reader a b

def ReadingCoverage {n : Nat} (enums : List EnumDecl) (limit : Nat)
    (base : Assignment n) (reader : Nat → Option (Packet n)) (binding : Binding) : Prop :=
  ∀ {p : Polarity} {type : Ty Empty p}, BindingTyping enums binding type →
    ∀ start packet, limit≤start → reader start = some packet →
      ∃ model, Model base model limit packet ∧ Result model packet type

private theorem projectModel (env : Env) (bank n limit : Nat) (base a : Assignment n)
    (bankEnough : ∀ s ∈ env.locals, s.parameters≤bank) (reader : Nat → Option (Packet n))
    (stable : ReadingAgreement bank limit base reader)
    (source : Expr) (locals : List Demand) (start label : Nat) (widthOk : limit≤start) (room : start<n)
    (prior : Packet n) (found : SharedMono.emitWith env bank reader locals.length (start+1) source = some prior)
    (old : Model base a limit prior locals) (field : MonoTy)
    (lower : Subtype (prior.body.subst a) (.record (.cons label field .nil))) :
    ∃ b, Model base b limit (projection label ⟨start,room⟩ prior) locals ∧
      (projection label ⟨start,room⟩ prior).body.subst b = field := by
  let key : Fin n := ⟨start,room⟩
  let b := setView a key .never field
  have ok := set_ok a key .never field old.compatible (fun c k q _ => FunctionOrder.neverProbe c k q)
  have saved := set_kept key .never field widthOk old.kept
  have same : InterpretEq a b prior := localityWith env bank n bankEnough reader a b
    (stable a b old.kept saved) source locals.length (start+1) prior found (by
      intro p i low high
      have diff : i≠key := fun eq => by rw [eq] at low; change start+1≤start at low; omega
      simp [b,setView,diff])
  have now := transfer old ok saved same
  have out : b .producer key = field := by simp [b,setView]
  refine ⟨b,⟨ok,?_,saved,now.needs⟩,out⟩
  intro bound mem
  rcases List.mem_cons.mp mem with rfl | carried
  · change Subtype (prior.body.subst b) (.record (.cons label (b .producer key) .nil))
    rw [out,← same.result]
    exact lower
  · exact now.bounds _ carried

private theorem applicationModel (env : Env) (bank n limit : Nat) (base left right : Assignment n)
    (bankEnough : ∀ s ∈ env.locals, s.parameters≤bank) (reader : Nat → Option (Packet n))
    (stable : ReadingAgreement bank limit base reader)
    (fn arg : Expr) (locals : List Demand) (start : Nat) (widthOk : limit≤start) (space : start+1<n)
    (fp ap : Packet n)
    (emittedF : SharedMono.emitWith env bank reader locals.length (start+2) fn = some fp)
    (emittedA : SharedMono.emitWith env bank reader locals.length (start+2+slots bank fn) arg = some ap)
    (oldF : Model base left limit fp locals) (oldA : Model base right limit ap locals)
    (d : Demand) (out : MonoTy)
    (headLow : Subtype (fp.body.subst left) (.arrow d out))
    (argFits : Accepts CastTable.empty (ap.body.subst right) d) :
    let input : Fin n := ⟨start,by omega⟩
    let output : Fin n := ⟨start+1,space⟩
    let packet := call fp input output (.accepts ap.body (.param input)::ap.bounds) ap.needs
    ∃ final, Model base final limit packet locals ∧ packet.body.subst final = out := by
  let input : Fin n := ⟨start,by omega⟩
  let output : Fin n := ⟨start+1,space⟩
  let cut := start+2+slots bank fn
  let joined := splice left right cut
  let step := setView joined input d .any
  let final := setView step output .never out
  have joinedOk := splice_compatible left right cut oldF.compatible oldA.compatible
  have stepOk := set_ok joined input d .any joinedOk (anyFor d)
  have finalOk := set_ok step output .never out stepOk (fun c k q _ => FunctionOrder.neverProbe c k q)
  have joinedSafe := keptSplice cut oldF.kept oldA.kept
  have stepSafe := set_kept input d .any widthOk joinedSafe
  have finalSafe := set_kept output .never out (by change limit≤start+1; omega) stepSafe
  have read_eq (p : Polarity) (i : Fin n) (later : start+2≤i.val) : final p i = joined p i := by
    have f : i≠input := fun eq => by rw [eq] at later; change start+2≤start at later; omega
    have g : i≠output := fun eq => by rw [eq] at later; change start+2≤start+1 at later; omega
    simp [final,step,setView,f,g]
  have leftSame : InterpretEq left final fp := localityWith env bank n bankEnough reader _ _
    (stable left final oldF.kept finalSafe) fn locals.length _ fp emittedF (by
      intro p i low high
      change left p i = final p i
      rw [read_eq p i low]
      simp [joined,splice,cut,high])
  have rightSame : InterpretEq right final ap := localityWith env bank n bankEnough reader _ _
    (stable right final oldA.kept finalSafe) arg locals.length _ ap emittedA (by
      intro p i low high
      change right p i = final p i
      rw [read_eq p i (by omega)]
      have over : ¬i.val<cut := Nat.not_lt_of_ge low
      simp [joined,splice,over])
  have inputIs : final .demand input = d := by
    have diff : input ≠ output := by
      intro eq
      have e := congrArg Fin.val eq
      change start=start+1 at e
      omega
    simp [final,step,setView,diff]
  have outputIs : final .producer output = out := by simp [final,setView]
  have keptF := transfer oldF finalOk finalSafe leftSame
  have keptA := transfer oldA finalOk finalSafe rightSame
  refine ⟨final,⟨finalOk,?_,finalSafe,?_⟩,outputIs⟩
  · intro bound mem
    rcases List.mem_cons.mp mem with rfl | other
    · change Subtype (fp.body.subst final) (.arrow (final .demand input) (final .producer output))
      rw [← leftSame.result,inputIs,outputIs]
      exact headLow
    · rcases List.mem_append.mp other with inF | inA
      · exact keptF.bounds _ inF
      · rcases List.mem_cons.mp inA with rfl | older
        · change Accepts CastTable.empty (ap.body.subst final) (final .demand input)
          rw [← rightSame.result,inputIs]
          exact argFits
        · exact keptA.bounds _ older
  · intro need used
    rcases List.mem_append.mp used with inA | inF
    · exact keptA.needs _ inA
    · exact keptF.needs _ inF

private theorem localApplicationModel (env : Env) (bank n limit : Nat)
    (base old : Assignment n) (reader : Nat → Option (Packet n))
    (bankEnough : ∀ x ∈ env.locals, x.parameters≤bank)
    (stable : ReadingAgreement bank limit base reader)
    (fn arg : Expr) (locals : List Demand) (start index : Nat) (widthOk : limit≤start)
    (room : start+1<n) (fp : Packet n)
    (built : SharedMono.emitWith env bank reader locals.length (start+2) fn = some fp)
    (ready : Model base old limit fp locals) (d owner : Demand) (out : MonoTy)
    (sub : Subtype (fp.body.subst old) (.arrow d out))
    (found : locals[index]? = some owner)
    (need : ∀ (c : CastTable) (k : Nat) (q : Probe),
      q.holdsAt c k (FieldDemand.pull arg d) → q.holdsAt c k owner) :
    let ik : Fin n := ⟨start,by omega⟩
    let ok : Fin n := ⟨start+1,room⟩
    let made := call fp ik ok [] [(index,FieldDemand.pull arg (.param ik))]
    ∃ new, Model base new limit made locals ∧ made.body.subst new = out := by
  let ik : Fin n := ⟨start,by omega⟩
  let ok : Fin n := ⟨start+1,room⟩
  let step := setView old ik d .any
  let newer := setView step ok .never out
  have stepOK := set_ok old ik d .any ready.compatible (anyFor d)
  have finalOK := set_ok step ok .never out stepOK (fun c k q _ => FunctionOrder.neverProbe c k q)
  have safe := set_kept ok .never out (by change limit≤start+1; omega)
    (set_kept ik d .any widthOk ready.kept)
  have eq : InterpretEq old newer fp := localityWith env bank n bankEnough reader old newer
    (stable old newer ready.kept safe) fn locals.length (start+2) fp built (by
      intro p i later hi
      have left : i≠ik := fun e => by rw [e] at later; change start+2≤start at later; omega
      have right : i≠ok := fun e => by rw [e] at later; change start+2≤start+1 at later; omega
      simp [newer,step,setView,left,right])
  have retained := transfer ready finalOK safe eq
  have inEq : newer .demand ik=d := by
    have diff : ik≠ok := by
      intro h
      have s := congrArg Fin.val h
      change start=start+1 at s
      omega
    simp [newer,step,setView,diff]
  have outEq : newer .producer ok=out := by simp [newer,setView]
  refine ⟨newer,⟨finalOK,?_,safe,?_⟩,outEq⟩
  · intro b mem
    rcases List.mem_cons.mp mem with rfl | oldBound
    · change Subtype (fp.body.subst newer) (.arrow (newer .demand ik) (newer .producer ok))
      rwa [← eq.result,inEq,outEq]
    · have keep : b ∈ fp.bounds := by simpa using oldBound
      exact retained.bounds b keep
  · intro which mem
    rcases List.mem_cons.mp mem with rfl | oldNeed
    · refine ⟨owner,found,?_⟩
      intro c k q seen
      change q.holdsAt c k ((FieldDemand.pull arg (.param ik)).subst newer) at seen
      rw [FieldDemand.pull_subst] at seen
      change q.holdsAt c k (FieldDemand.pull arg (newer .demand ik)) at seen
      rw [inEq] at seen
      exact need c k q seen
    · exact retained.needs which oldNeed

theorem coversWith {env : Env} (bank n limit : Nat) (base : Assignment n)
    (baseOk : Intro.Compatible base) (reader : Nat → Option (Packet n)) (binding : Binding)
    (bankEnough : ∀ s ∈ env.locals, s.parameters≤bank)
    (stable : ReadingAgreement bank limit base reader)
    (readCovers : ReadingCoverage env.enums limit base reader binding)
    {ctx : List Binding} {expr : Expr} {p : Polarity} {type : Ty Empty p}
    (typed : LocalTyping env.enums ctx expr type) : Covered env bank n limit base reader binding ctx expr type := by
  apply LocalTyping.rec
    (motive_1 := fun scope e {_} t _ => Covered env bank n limit base reader binding scope e t)
    (motive_2 := fun _ {_} _ _ => True)
    (motive_3 := fun scope fs row _ => CoveredRow env bank n limit base reader binding scope fs row)
    (motive_4 := fun _ _ _ _ _ => True) (t := typed)
  all_goals try (intros; exact True.intro)
  case var =>
    intro mode ctx i sourceBinding ty look reads _ locals aligned start pack widthOk built critical
    rw [aligned] at look
    by_cases later : locals.length≤i
    · rw [scopedLookup env binding locals later] at look
      cases relative : i-locals.length with
      | zero =>
        rw [relative] at look
        simp [SharedMono.emitWith,later,relative] at built
        have eq : sourceBinding = binding := (Option.some.inj look).symm
        subst sourceBinding
        obtain ⟨chosen,all,lower⟩ := readCovers reads start pack widthOk built
        exact ⟨chosen,root_model all locals,lower⟩
      | succ index =>
        rw [relative] at look
        cases known : env.locals[index]? with
        | none => simp [scopeWith,known] at look
        | some sig =>
          have same : sourceBinding = .signature sig :=
            (Option.some.inj (look.symm.trans (lookupAmbientWith env binding known)))
          subst sourceBinding
          cases reads with
          | signature instanceAt =>
            by_cases room : start+sig.parameters≤n
            · simp [SharedMono.emitWith,later,relative,known,room] at built
              subst pack
              obtain ⟨original,ok,_,rfl⟩ := instanceAt
              let chosen := insertRead base original start
              refine ⟨chosen,⟨insert_ok base original start baseOk ok,by simp [BoundModel],
                insert_kept base original start limit widthOk,by simp⟩,?_⟩
              change Subtype ((renamedSignature sig start room).subst chosen) _
              rw [insert_read sig base original start room]
              exact Order.subtype_refl _
            · simp [SharedMono.emitWith,later,relative,known,room] at built
    · have bound : i<locals.length := Nat.lt_of_not_ge later
      cases mode with
      | demand => simp [localPath,localIndex,FieldDemand.root,bound] at critical
      | producer =>
        have entry : locals[i]? = some locals[i] := List.getElem?_eq_getElem bound
        have loc := Option.some.inj (look.symm.trans (scopedParameter env binding entry))
        subst sourceBinding
        cases reads with
        | parameter promised =>
          by_cases room : start<n
          · simp [SharedMono.emitWith,later,room] at built
            subst pack
            let key : Fin n := ⟨start,room⟩
            let chosen := setView base key locals[i] ty
            have well := set_ok base key locals[i] ty baseOk (fun c k q h => promised c k q h)
            refine ⟨chosen,⟨well,by simp [BoundModel],set_kept key _ _ widthOk
              (fun _ _ _ => rfl),?_⟩,?_⟩
            · intro used mem
              have same := List.mem_singleton.mp mem
              subst used
              refine ⟨locals[i],entry,?_⟩
              intro c k q ready
              change q.holdsAt c k (chosen .demand key) at ready
              simpa [chosen,setView] using ready
            · change Subtype (chosen .producer key) ty
              simpa [chosen,setView] using Order.subtype_refl ty
          · simp [SharedMono.emitWith,later,room] at built
  case lit =>
    intro ctx value locals aligned start pack widthOk built _
    simp [SharedMono.emitWith] at built
    subst pack
    refine ⟨base,⟨baseOk,by simp [BoundModel],fun _ _ _ => rfl,by simp⟩,?_⟩
    cases value <;> exact Order.subtype_refl _
  case lam =>
    intro ctx input out body _ ih locals aligned start pack widthOk hit _
    cases built : SharedMono.emitWith env bank reader (locals.length+1) start body with
    | none => simp [SharedMono.emitWith,built] at hit
    | some before =>
      simp [SharedMono.emitWith,built] at hit
      subst pack
      have deeper : .parameter input :: ctx = scopeScoped env binding (input::locals) := by
        rw [aligned]
        rfl
      obtain ⟨a,saved,lower⟩ := ih (input::locals) deeper start before widthOk built True.intro
      have old : LexicalCoverage.Model a (input::locals) before := ⟨saved.compatible,saved.bounds,saved.needs⟩
      have left := LexicalCoverage.leaveInput old
      exact ⟨a,⟨left.coherent,left.bounds,saved.kept,left.needs⟩,
        Order.subtype_trans (FunctionOrder.arrow_domain _ (LexicalCoverage.savedMeet old))
          (FunctionOrder.arrow_result lower input)⟩
  case letValue =>
    intro mode ctx rhs r body out _ _ _ _ _
    cases mode <;> intro locals aligned start pack widthOk hit admissible <;> simp [SharedMono.emitWith] at hit
  case letMono =>
    intro mode ctx rhs r body out _ _ _ _
    cases mode <;> intro locals aligned start pack widthOk hit admissible <;> simp [SharedMono.emitWith] at hit
  case ctor =>
    intro ctx family tag decl args _ _ locals aligned start pack widthOk hit _
    simp [SharedMono.emitWith] at hit
  case caseE =>
    intro ctx x input cases out _ _ _ _ _ _ locals aligned start pack widthOk hit _
    simp [SharedMono.emitWith] at hit
  case check =>
    intro ctx e src need _ fits ih locals aligned start pack widthOk hit _
    obtain ⟨a,ready,below⟩ := ih locals aligned start pack widthOk hit True.intro
    exact ⟨a,ready,below CastTable.empty need fits⟩
  case subsume =>
    intro ctx e src out _ low ih locals aligned start pack widthOk hit _
    obtain ⟨a,ready,below⟩ := ih locals aligned start pack widthOk hit True.intro
    exact ⟨a,ready,Order.subtype_trans below low⟩
  case app =>
    intro ctx fn arg d out _ argTyped fIH aIH locals aligned start pack widthOk hit _
    by_cases room : start+1<n
    · let ik : Fin n := ⟨start,by omega⟩
      let ok : Fin n := ⟨start+1,room⟩
      cases foundF : SharedMono.emitWith env bank reader locals.length (start+2) fn with
      | none => simp [SharedMono.emitWith,room,foundF] at hit
      | some fp =>
        obtain ⟨a,fmodel,flow⟩ := fIH locals aligned (start+2) fp (by omega) foundF True.intro
        cases mode : localPath locals.length arg with
        | some index =>
          have shape : call fp ik ok [] [(index,FieldDemand.pull arg (.param ik))] = pack :=
            by simpa [SharedMono.emitWith,room,foundF,mode,ik,ok] using hit
          subst pack
          obtain ⟨origin,within⟩ := localPath_spec mode
          let owner := locals[index]
          have picked : locals[index]? = some owner := List.getElem?_eq_getElem within
          have atCtx : ctx[index]? = some (.parameter owner) := by
            rw [aligned]
            exact scopedParameter env binding picked
          have atRoot := (FieldDemand.check_root_iff env.enums ctx arg d).mp argTyped
          rw [origin] at atRoot
          have seen := (CastExtension.parameter_check_iff env.enums ctx index owner
            (FieldDemand.pull arg d) atCtx).mp atRoot
          obtain ⟨r,verified,eq⟩ := localApplicationModel env bank n limit base a reader bankEnough
            stable fn arg locals start index widthOk room fp foundF fmodel d owner out flow picked seen
          refine ⟨r,verified,?_⟩
          change Subtype ((call fp ik ok [] [(index,FieldDemand.pull arg (.param ik))]).body.subst r) out
          rw [eq]
          exact Order.subtype_refl _
        | none =>
          cases foundA : SharedMono.emitWith env bank reader locals.length (start+2+slots bank fn) arg with
          | none => simp [SharedMono.emitWith,room,foundF,mode,foundA] at hit
          | some ap =>
            have shape : call fp ik ok (.accepts ap.body (.param ik)::ap.bounds) ap.needs = pack :=
              by simpa [SharedMono.emitWith,room,foundF,mode,foundA,ik,ok] using hit
            subst pack
            obtain ⟨b,amodel,aguard⟩ := aIH locals aligned (start+2+slots bank fn) ap (by omega) foundA mode
            obtain ⟨result,ready,resultEq⟩ := applicationModel env bank n limit base a b bankEnough
              reader stable fn arg locals start widthOk room fp ap foundF foundA fmodel amodel d out flow aguard
            refine ⟨result,ready,?_⟩
            change Subtype ((call fp ik ok (.accepts ap.body (.param ik)::ap.bounds) ap.needs).body.subst result) out
            rw [resultEq]
            exact Order.subtype_refl _
    · simp [SharedMono.emitWith,room] at hit
  case field =>
    intro mode ctx source label ty _ ih
    cases mode <;> intro locals aligned start pack widthOk got admissible
    all_goals
      by_cases room : start<n
      · cases found : SharedMono.emitWith env bank reader locals.length (start+1) source with
        | none => simp [SharedMono.emitWith,room,found] at got
        | some prior =>
          simp [SharedMono.emitWith,room,found] at got
          subst pack
          obtain ⟨a,old,low⟩ := ih locals aligned (start+1) prior (by omega) found admissible
          first
          | obtain ⟨b,ready,eq⟩ := projectModel env bank n limit base a bankEnough reader stable
              source locals start label widthOk room prior found old ty low
            refine ⟨b,ready,?_⟩
            change Subtype ((projection label ⟨start,room⟩ prior).body.subst b) ty
            rw [eq]
            exact Order.subtype_refl _
          | obtain ⟨field,sub,fits⟩ := Records.reveal_demanded_field (prior.body.subst a) label ty low
            obtain ⟨b,ready,eq⟩ := projectModel env bank n limit base a bankEnough reader stable
              source locals start label widthOk room prior found old field sub
            refine ⟨b,ready,?_⟩
            change Accepts CastTable.empty ((projection label ⟨start,room⟩ prior).body.subst b) ty
            rwa [eq]
      · simp [SharedMono.emitWith,room] at got
  case record =>
    intro ctx fields ty _ ih locals aligned start pack widthOk got _
    cases read : SharedMono.emitRowsWith env bank reader locals.length start fields with
    | none => simp [SharedMono.emitWith,read] at got
    | some row =>
      simp [SharedMono.emitWith,read] at got
      subst pack
      obtain ⟨a,good,covered⟩ := ih locals aligned start row widthOk read
      exact ⟨a,good,RecordOrder.covariant covered⟩
  case nil =>
    intro ctx locals aligned start row widthOk got
    simp [SharedMono.emitRowsWith] at got
    subst row
    exact ⟨base,⟨baseOk,by simp [rowNil,RowPacket.asValue,BoundModel],fun _ _ _ => rfl,by simp [rowNil,RowPacket.asValue]⟩,
      by simp [rowNil,RecordOrder.Pairs,CastExtension.fieldAt]⟩
  case cons =>
    intro ctx value type fields target label _ _ first rest locals aligned start row widthOk got
    cases head : SharedMono.emitWith env bank reader locals.length start value with
    | none => simp [SharedMono.emitRowsWith,head] at got
    | some piece =>
      cases tail : SharedMono.emitRowsWith env bank reader locals.length (start+slots bank value) fields with
      | none => simp [SharedMono.emitRowsWith,head,tail] at got
      | some remainder =>
        simp [SharedMono.emitRowsWith,head,tail] at got
        subst row
        obtain ⟨a,oldHead,headSub⟩ := first locals aligned start piece widthOk head True.intro
        obtain ⟨b,oldTail,tailPairs⟩ := rest locals aligned (start+slots bank value) remainder (by omega) tail
        let joined := splice a b (start+slots bank value)
        have ok := splice_compatible a b (start+slots bank value) oldHead.compatible oldTail.compatible
        have saved := keptSplice (start+slots bank value) oldHead.kept oldTail.kept
        have slotsEq := splice_adjacent a b start (slots bank value) (slotsRow bank fields)
        have firstEq := localityWith env bank n bankEnough reader a joined
          (stable a joined oldHead.kept saved) value locals.length start piece head slotsEq.1
        have tailEq := rowLocalityWith env bank n bankEnough reader b joined
          (stable b joined oldTail.kept saved) fields locals.length _ remainder tail slotsEq.2
        have keepHead := transfer oldHead ok saved firstEq
        have keepTail := transfer oldTail ok saved tailEq
        have rowEq : remainder.shape.subst b = remainder.shape.subst joined := by
          have eq := tailEq.result
          change Ty.record (remainder.shape.subst b) = Ty.record (remainder.shape.subst joined) at eq
          injection eq
        refine ⟨joined,⟨ok,?_,saved,?_⟩,?_⟩
        · intro bound mem
          rcases List.mem_append.mp mem with h | t
          · exact keepHead.bounds _ h
          · exact keepTail.bounds _ t
        · intro need mem
          rcases List.mem_append.mp mem with h | t
          · exact keepHead.needs _ h
          · exact keepTail.needs _ t
        · change RecordOrder.Pairs (.cons label (piece.body.subst joined) (remainder.shape.subst joined))
            (.cons label type target)
          rw [← firstEq.result,← rowEq]
          exact RecordOrder.consCovariant label headSub tailPairs

theorem lower_scope (env : Env) (body : Expr) (lo hi out : MonoTy) (below : Subtype lo hi)
    (typed : LocalTyping env.enums (scope env hi) body out) :
    LocalTyping env.enums (scope env lo) body out := by
  refine LiteralLet.transport typed (.cons (.direct ?_) (LiteralLet.sameContext _ _))
  intro p ty ctx i got original
  cases original
  exact LocalTyping.subsume (LocalTyping.var got BindingTyping.mono) below

/-- The returned body scheme covers every declarative body type coming from
a fixed RHS instance. Both RHS provenance and all uses of the mono binder
agree on one concrete assignment, even when the body has several reads. -/
theorem run_covers (env : Env) (rhs : Scheme) (body : Expr) (result : Scheme)
    (found : SharedMono.run env rhs body = some result) (host out : MonoTy)
    (val : rhs.Instance host) (typed : LocalTyping env.enums (scope env host) body out) :
    ∃ t, result.Instance t ∧ Subtype t out := by
  obtain ⟨packet,emitted,rfl,good,empty⟩ := run_shape env rhs body result found
  obtain ⟨a,compatible,bounds,rfl⟩ := val
  let extras : Assignment (width env body) := fun _ _ => .any
  let base := Apply.joinAssignment a extras
  have baseOk : Intro.Compatible base := by
    intro j casts k q h
    by_cases first : j.val<rhs.parameters
    · simp [base,Apply.joinAssignment,first] at h ⊢
      exact compatible _ casts k q h
    · simp [base,Apply.joinAssignment,first,extras] at h ⊢
      cases k <;> cases q <;> exact h
  let l := Apply.leftIndex (n := rhs.parameters) (width env body)
  have baseRead : (fun p i => base p (l i)) = a := Apply.join_left a extras
  have anchorBase : (anchor env rhs body).subst base = rhs.body.subst a := by
    change ((rhs.body.subst (fun _ i => .param (l i))).subst base) = _
    rw [Apply.subst_rename,baseRead]
  have stable (b : Assignment (count env rhs body)) (k : Kept base b rhs.parameters) :
      (anchor env rhs body).subst b = (anchor env rhs body).subst base := by
    change ((rhs.body.subst (fun _ i => .param (l i))).subst b) =
      ((rhs.body.subst (fun _ i => .param (l i))).subst base)
    rw [Apply.subst_rename,Apply.subst_rename]
    congr 1
    funext p i
    exact k p (l i) i.isLt
  have reads : ReadingAgreement (Intro.signatureCapacity env.locals) rhs.parameters base
      (monoRead (anchor env rhs body)) := by
    intro a b ha hb
    exact monoAgreement _ _ a b ((stable a ha).trans (stable b hb).symm)
  have atBinder : ReadingCoverage env.enums rhs.parameters base (monoRead (anchor env rhs body))
      (.mono ((anchor env rhs body).subst base)) := by
    intro mode target source start packet later got
    simp [monoRead] at got
    subst packet
    cases source
    exact ⟨base,⟨baseOk,by simp [BoundModel],fun _ _ _ => rfl,by simp⟩,Order.subtype_refl _⟩
  have derived := coversWith (Intro.signatureCapacity env.locals) _ rhs.parameters base baseOk
    (monoRead (anchor env rhs body)) (.mono ((anchor env rhs body).subst base))
    Intro.le_signatureCapacity reads atBinder typed
  obtain ⟨b,ready,low⟩ := derived [] (by change scope env (rhs.body.subst a) = scope env ((anchor env rhs body).subst base); rw [anchorBase]) rhs.parameters packet (Nat.le_refl _) emitted True.intro
  refine ⟨packet.body.subst b,⟨b,ready.compatible,?_,rfl⟩,low⟩
  have readback : (fun p i => b p (l i)) = a := by
    rw [← baseRead]
    funext p i
    exact ready.kept p (l i) i.isLt
  intro bound mem
  have interpreted : Apply.Holds b bound := by
    rcases List.mem_append.mp mem with old | new
    · obtain ⟨origin,has,rfl⟩ := List.mem_map.mp old
      apply (Apply.holds_mapBound l b origin).mpr
      rw [readback]
      cases origin <;> exact bounds _ has
    · exact ready.bounds _ new
  cases bound <;> exact interpreted

end Yulang.Goal.SharedMonoCoverage

