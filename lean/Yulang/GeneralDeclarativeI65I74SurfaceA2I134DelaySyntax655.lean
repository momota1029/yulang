import Yulang.GeneralDeclarativeI65I74SurfaceA2I134UpperAttested655

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

open C653 C654 I125Upper643 I133

structure DemandPair655 where
  provider : WhereAt
  consumer : WhereAt
  binder : String
  provideSlot : String
  consumeSlot : String
  expected : String
  seed : Option String
  deriving DecidableEq, Repr

def providerInput655 (alias : String) (args : List Pat) : Option (Option String) :=
  match args with
  | [.nominal n] => some (some n)
  | [.var n] => if n = alias then some none else none
  | _ => none

def ProviderInputWritten655 (alias : String) (args : List Pat) : Option String → Prop
  | some n => args = [.nominal n]
  | none => args = [.var alias]

theorem provider_input_exact655 (alias : String) (args : List Pat) (n : Option String) :
    providerInput655 alias args = some n ↔ ProviderInputWritten655 alias args n := by
  constructor
  · intro h
    unfold providerInput655 at h
    split at h
    · rename_i name eq
      cases Option.some.inj h
      rfl
    · rename_i name eq
      split at h
      · rename_i same
        cases Option.some.inj h
        simp [ProviderInputWritten655,same]
      · contradiction
    · contradiction
  · cases n with
    | none =>
      intro h
      rw [show args = [.var alias] from h]
      simp [providerInput655]
    | some n =>
      intro h
      rw [show args = [.nominal n] from h]
      rfl

def makeDemandPair655 (p c : WhereAt) : Option DemandPair655 := do
  let some (o,.outVar alias) := p.clause.named | none
  let some (i,.named expect) := c.clause.named | none
  let [.var seen] := c.clause.args | none
  let input ← providerInput655 alias p.clause.args
  if alias = seen then some ⟨p,c,alias,o,i,expect,input⟩ else none

def DemandPairShapes655 (p c : WhereAt) (out : DemandPair655) : Prop :=
  out.provider = p ∧ out.consumer = c ∧
  p.clause.named = some (out.provideSlot,.outVar out.binder) ∧
  c.clause.named = some (out.consumeSlot,.named out.expected) ∧
  c.clause.args = [.var out.binder] ∧ ProviderInputWritten655 out.binder p.clause.args out.seed

theorem make_demand_pair_exact655 (p c : WhereAt) (out : DemandPair655) :
    makeDemandPair655 p c = some out ↔ DemandPairShapes655 p c out := by
  constructor
  · intro h
    unfold makeDemandPair655 at h
    split at h
    · rename_i o binder provides
      split at h
      · rename_i i expected consumes
        split at h
        · rename_i seen args
          obtain ⟨input,rr,rest⟩ := Option.bind_eq_some_iff.mp h
          split at rest
          · rename_i eq
            cases Option.some.inj rest
            exact ⟨rfl,rfl,provides,consumes,args.trans (by rw [eq]),
              (provider_input_exact655 _ _ _).mp rr⟩
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  · rintro ⟨hp,hc,pr,cr,args,inp⟩
    have rr := (provider_input_exact655 _ _ _).mpr inp
    cases out
    dsimp only at hp hc pr cr args rr
    subst p c
    simp [makeDemandPair655,pr,cr,args,rr]

def aliasFresh655 (h : HeadRead) (n : String) : Prop :=
  n ≠ h.head.binder ∧ n ∉ h.head.first.vars

instance (h : HeadRead) (n : String) : Decidable (aliasFresh655 h n) := by
  unfold aliasFresh655; infer_instance

def pairRoleValid655 (rs : List Role2) (p : WhereAt) : Bool :=
  (unique (rolesNamed rs p.clause.role)).any (fun r => fitsClauseRole r p.clause)

def PairRoleWritten655 (rs : List Role2) (w : WhereAt) : Prop :=
  ∃ r, rolesNamed rs w.clause.role = [r] ∧ roleNamesClause r w.clause

theorem pair_role_exact655 (rs : List Role2) (p : WhereAt) :
    pairRoleValid655 rs p = true ↔ PairRoleWritten655 rs p := by
  simp only [pairRoleValid655,PairRoleWritten655,named_role_any_exact,fits_clause_role_exact]

def readDemandPair655 (files : List OriginalFile) (rs : List Role2) (h : HeadRead)
    (ws : List WhereAt) : Option DemandPair655 := do
  let [p,c] := ws | none
  let out ← makeDemandPair655 p c
  let _ ← certifySlice files p.span p.clause.emit
  let _ ← certifySlice files c.span c.clause.emit
  if aliasFresh655 h out.binder ∧ pairRoleValid655 rs p = true ∧ pairRoleValid655 rs c = true then
    some out
  else none

def DemandPairWritten655 (files : List OriginalFile) (rs : List Role2) (h : HeadRead)
    (ws : List WhereAt) (out : DemandPair655) : Prop :=
  ws = [out.provider,out.consumer] ∧ DemandPairShapes655 out.provider out.consumer out ∧
  WindowInOriginal files out.provider.clause.emit.toUTF8 out.provider.span ∧
  WindowInOriginal files out.consumer.clause.emit.toUTF8 out.consumer.span ∧
  aliasFresh655 h out.binder ∧ PairRoleWritten655 rs out.provider ∧
  PairRoleWritten655 rs out.consumer

theorem read_demand_pair_exact655 (files : List OriginalFile) (rs : List Role2) (h : HeadRead)
    (ws : List WhereAt) (out : DemandPair655) :
    readDemandPair655 files rs h ws = some out ↔ DemandPairWritten655 files rs h ws out := by
  constructor
  · intro rd
    unfold readDemandPair655 at rd
    split at rd
    · rename_i p c eq
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at rd
      obtain ⟨plan,hr,l,lr,r,rr,last⟩ := rd
      split at last
      · rename_i good
        cases Option.some.inj last
        have sh := (make_demand_pair_exact655 _ _ _).mp hr
        obtain ⟨lp,lw⟩ := (certify_original_exact _ _ _ _).mp lr
        obtain ⟨rp,rw⟩ := (certify_original_exact _ _ _ _).mp rr
        have copy := sh
        obtain ⟨ph,ch,_,_,_,_⟩ := copy
        cases ph
        cases ch
        exact ⟨rfl,sh,lp ▸ lw,rp ▸ rw,good.1,(pair_role_exact655 _ _).mp good.2.1,
          (pair_role_exact655 _ _).mp good.2.2⟩
      · contradiction
    · contradiction
  · rintro ⟨rfl,sh,lp,rp,fresh,l,r⟩
    simp [readDemandPair655,(make_demand_pair_exact655 _ _ _).mpr sh,
      (certify_original_exact _ _ _ _).mpr ⟨rfl,lp⟩,
      (certify_original_exact _ _ _ _).mpr ⟨rfl,rp⟩,fresh,
      (pair_role_exact655 _ _).mpr l,(pair_role_exact655 _ _).mpr r]

/-- A generated variable in this fragment is never copied from an
ordinary receiver capture. This does not eliminate K2 in other loaded
candidates or in the old ordinary source comparison. -/
theorem delayed_pair_has_no_fabricated_capture655 (files : List OriginalFile) (rs : List Role2)
    (h : HeadRead) (ws : List WhereAt) (out : DemandPair655)
    (auth : DemandPairWritten655 files rs h ws out) (v : Shape) :
    ¬ WhereCycleWritten h v ws := by
  intro ⟨_,row,mem,binder,occurs,cycles⟩
  obtain ⟨same,shape,_,_,fresh,_,_⟩ := auth
  have args := shape.2.2.2.2
  rw [same] at mem
  rcases List.mem_cons.mp mem with hp | hc
  · subst row
    cases seed : out.seed with
    | none =>
      have ps : out.provider.clause.args = [.var out.binder] := by
        simpa only [seed,ProviderInputWritten655] using args.2
      have eq : binder = out.binder := by simpa [ps] using occurs
      rw [eq] at cycles
      exact where_value_cannot_capture_row (h := {h with head := {h.head with binder := out.binder}})
        v fresh.2 cycles
    | some n =>
      have ps : out.provider.clause.args = [.nominal n] := by
        simpa only [seed,ProviderInputWritten655] using args.2
      simp [ps] at occurs
  · have eqAt : row = out.consumer := by simpa using hc
    subst row
    have eq : binder = out.binder := by simpa [args.1] using occurs
    rw [eq] at cycles
    exact where_value_cannot_capture_row (h := {h with head := {h.head with binder := out.binder}})
      v fresh.2 cycles

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
