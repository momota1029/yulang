import Yulang.GeneralDeclarativeI65I74SurfaceA2I119FixtureData622

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

theorem UniqueRoleAt.unique {f : File} {n : String} {a b : Role}
    (ha : UniqueRoleAt f n a) (hb : UniqueRoleAt f n b) : a = b := by
  obtain ⟨hna,i,hi,un⟩ := ha
  obtain ⟨hnb,j,hj,_⟩ := hb
  have h : j=i := by
    have p := un j
    rw [hj] at p
    exact p hnb
  subst j
  exact Row.role.inj (Option.some.inj (hi.symm.trans hj))

theorem method_iff_of_uniqueRoleAt {f : File} {n m : String} {r : Role}
    {d : Imp} (hn : d.role = n) (h : UniqueRoleAt f n r) :
    MethodEligible f d m ↔ r.method = m := by
  subst n
  constructor
  · rintro ⟨r',hr,hm⟩
    rwa [hr.unique h] at hm
  · exact fun hm => ⟨r,h,hm⟩

macro "fixture_all" : tactic =>
  `(tactic| (
    intro j
    rcases j with ⟨v,hv⟩
    change v < 16 at hv
    have hi : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=6 ∨ v=7 ∨ v=8 ∨
        v=9 ∨ v=10 ∨ v=11 ∨ v=12 ∨ v=13 ∨ v=14 ∨ v=15 := by omega
    rcases hi with h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h' <;>
      subst v <;> simp [exFile,leftRole,rightRole,pairRole,finalRole,makeCall,finishCall,exReference,exClaim]))

theorem exLeftRoleAt : UniqueRoleAt exFile "LeftLabel" leftRole :=
  ⟨rfl,⟨4,by decide⟩,rfl,by fixture_all⟩
theorem exRightRoleAt : UniqueRoleAt exFile "RightLabel" rightRole :=
  ⟨rfl,⟨5,by decide⟩,rfl,by fixture_all⟩
theorem exPairRoleAt : UniqueRoleAt exFile "PairLabel" pairRole :=
  ⟨rfl,⟨6,by decide⟩,rfl,by fixture_all⟩
theorem exFinalRoleAt : UniqueRoleAt exFile "FinalLabel" finalRole :=
  ⟨rfl,⟨7,by decide⟩,rfl,by fixture_all⟩

theorem exLeftMethod (m) :
    MethodEligible exFile leftStone m ↔ "left_label" = m :=
  method_iff_of_uniqueRoleAt (f:=exFile) (d:=leftStone) (m:=m) rfl exLeftRoleAt

theorem exLeftSeedMethod (m) :
    MethodEligible exFile leftSeed m ↔ "left_label" = m :=
  method_iff_of_uniqueRoleAt (f:=exFile) (d:=leftSeed) (m:=m) rfl exLeftRoleAt

theorem exRightMethod (m) :
    MethodEligible exFile rightSeed m ↔ "right_label" = m :=
  method_iff_of_uniqueRoleAt (f:=exFile) (d:=rightSeed) (m:=m) rfl exRightRoleAt

theorem exPairMethod (m) :
    MethodEligible exFile pairImpl m ↔ "make_ready" = m :=
  method_iff_of_uniqueRoleAt (f:=exFile) (d:=pairImpl) (m:=m) rfl exPairRoleAt

theorem exFinalAzureMethod (m) :
    MethodEligible exFile finalAzure m ↔ "finish" = m :=
  method_iff_of_uniqueRoleAt (f:=exFile) (d:=finalAzure) (m:=m) rfl exFinalRoleAt

theorem exFinalRoseMethod (m) :
    MethodEligible exFile finalRose m ↔ "finish" = m :=
  method_iff_of_uniqueRoleAt (f:=exFile) (d:=finalRose) (m:=m) rfl exFinalRoleAt

theorem fixture_owner_cases {s : Seat} {n : Need} (h : DeclaredSeat exFile n s) :
    s.owner = 8 ∨ s.owner = 9 ∨ s.owner = 10 ∨ s.owner = 11 ∨ s.owner = 12 ∨ s.owner = 13 := by
  obtain ⟨d,h,_,_⟩ := h
  have bound : s.owner < 16 := (List.getElem?_eq_some_iff.mp h).choose
  have cases : s.owner=0 ∨ s.owner=1 ∨ s.owner=2 ∨ s.owner=3 ∨ s.owner=4 ∨ s.owner=5 ∨
    s.owner=6 ∨ s.owner=7 ∨ s.owner=8 ∨ s.owner=9 ∨ s.owner=10 ∨ s.owner=11 ∨
    s.owner=12 ∨ s.owner=13 ∨ s.owner=14 ∨ s.owner=15 := by omega
  rcases cases with h₀|h₀|h₀|h₀|h₀|h₀|h₀|h₀|h₀|h₀|h₀|h₀|h₀|h₀|h₀|h₀ <;>
    first | (simp [ImpAt,h₀,exFile] at h; done) | omega

theorem fixture_deterministic_positions {s : Seat} {n : Need} (h : DeclaredSeat exFile n s) :
  ∃ d, ((s.owner = 8 ∧ d = leftStone) ∨ (s.owner = 9 ∧ d = leftSeed) ∨
        (s.owner = 10 ∧ d = rightSeed) ∨ (s.owner = 11 ∧ d = pairImpl) ∨
        (s.owner = 12 ∧ d = finalAzure) ∨ (s.owner = 13 ∧ d = finalRose)) ∧
      s.atByte = rowOffset exFile s.owner ∧
      match n with
      | .root method =>
          MethodEligible exFile d method ∧ (s.hit = true ↔ ∃ v, d.head = .listVar v)
      | .child role item => d.role = role ∧ (s.hit = true ↔ d.head = .named item)
      | .next method item =>
          MethodEligible exFile d method ∧ (s.hit = true ↔ d.head = .named item) := by
  have hc := fixture_owner_cases h
  cases n <;> obtain ⟨d,hd,hb,hn⟩ := h <;> refine ⟨d,?_,hb,hn⟩
  all_goals
    rcases hc with h₀|h₀|h₀|h₀|h₀|h₀ <;> simp [ImpAt,h₀,exFile] at hd <;>
      subst d <;> simp [h₀]

theorem bits_false_of_not_true {b : Bool} (h : b ≠ true) : b = false := by
  cases b <;> simp_all

set_option maxHeartbeats 2000000 in
theorem exRootTapeExact : OrderedExact exFile (.root "make_ready") exWire.rootTape := by
  constructor
  · decide
  · intro s
    constructor
    · intro h
      have h' : s = ⟨11,rowOffset exFile 11,true⟩ := by simpa [exWire] using h
      subst s
      exact ⟨pairImpl,rfl,rfl,⟨exPairMethod _ |>.mpr rfl,by simp [pairImpl]⟩⟩
    · intro h
      obtain ⟨d,hd,hb,hm,hit⟩ := fixture_deterministic_positions h
      rcases hd with ⟨hi,rfl⟩|⟨hi,rfl⟩|⟨hi,rfl⟩|⟨hi,rfl⟩|⟨hi,rfl⟩|⟨hi,rfl⟩
      all_goals try simp [exLeftMethod,exLeftSeedMethod,exRightMethod,exFinalAzureMethod,exFinalRoseMethod] at hm
      have ht := hit.mpr ⟨"a",rfl⟩
      cases s
      simp_all [exWire]

set_option maxHeartbeats 2000000 in
theorem exLeftTapeExact : OrderedExact exFile (.child "LeftLabel" "seed") exWire.leftTape := by
  constructor
  · decide
  · intro s
    constructor
    · intro h
      have h' : s = ⟨8,rowOffset exFile 8,false⟩ ∨ s = ⟨9,rowOffset exFile 9,true⟩ := by
        simpa [exWire] using h
      rcases h' with rfl | rfl
      · exact ⟨leftStone,rfl,rfl,rfl,by decide⟩
      · exact ⟨leftSeed,rfl,rfl,rfl,by decide⟩
    · intro h
      obtain ⟨d,hd,hb,hm,hit⟩ := fixture_deterministic_positions h
      rcases hd with ⟨hi,rfl⟩|⟨hi,rfl⟩|⟨hi,rfl⟩|⟨hi,rfl⟩|⟨hi,rfl⟩|⟨hi,rfl⟩
      all_goals try simp [rightSeed,pairImpl,finalAzure,finalRose] at hm
      · have ht : s.hit = false := bits_false_of_not_true (fun hp => by simpa [leftStone] using hit.mp hp)
        cases s
        simp_all [exWire]
      · have ht := hit.mpr (show leftSeed.head = .named "seed" by rfl)
        cases s
        simp_all [exWire]

set_option maxHeartbeats 2000000 in
theorem exRightTapeExact : OrderedExact exFile (.child "RightLabel" "seed") exWire.rightTape := by
  constructor
  · decide
  · intro s
    constructor
    · intro h
      have h' : s = ⟨10,rowOffset exFile 10,true⟩ := by simpa [exWire] using h
      subst s
      exact ⟨rightSeed,rfl,rfl,rfl,by decide⟩
    · intro h
      obtain ⟨d,hd,hb,hm,hit⟩ := fixture_deterministic_positions h
      rcases hd with ⟨hi,rfl⟩|⟨hi,rfl⟩|⟨hi,rfl⟩|⟨hi,rfl⟩|⟨hi,rfl⟩|⟨hi,rfl⟩
      all_goals try simp [leftStone,leftSeed,pairImpl,finalAzure,finalRose] at hm
      have ht := hit.mpr (show rightSeed.head = .named "seed" by rfl)
      cases s
      simp_all [exWire]

set_option maxHeartbeats 2000000 in
theorem exNextTapeExact : OrderedExact exFile (.next "finish" "rose") exWire.nextTape := by
  constructor
  · decide
  · intro s
    constructor
    · intro h
      have h' : s = ⟨12,rowOffset exFile 12,false⟩ ∨ s = ⟨13,rowOffset exFile 13,true⟩ := by
        simpa [exWire] using h
      rcases h' with rfl | rfl
      · exact ⟨finalAzure,rfl,rfl,(exFinalAzureMethod _).mpr rfl,by decide⟩
      · exact ⟨finalRose,rfl,rfl,(exFinalRoseMethod _).mpr rfl,by decide⟩
    · intro h
      obtain ⟨d,hd,hb,hm,hit⟩ := fixture_deterministic_positions h
      rcases hd with ⟨hi,rfl⟩|⟨hi,rfl⟩|⟨hi,rfl⟩|⟨hi,rfl⟩|⟨hi,rfl⟩|⟨hi,rfl⟩
      all_goals try simp [exLeftMethod,exLeftSeedMethod,exRightMethod,exPairMethod] at hm
      · have ht : s.hit = false := bits_false_of_not_true (fun hp => by simpa [finalAzure] using hit.mp hp)
        cases s
        simp_all [exWire]
      · have ht := hit.mpr (show finalRose.head = .named "rose" by rfl)
        cases s
        simp_all [exWire]

theorem wins_of_exact_true {f : File} {n : Need} {ts : List Seat} {i : Nat}
    (h : OrderedExact f n ts) (hi : ∃ s, s ∈ ts ∧ s.owner = i ∧ s.hit = true)
    (un : ∀ s, s ∈ ts → s.hit = true → s.owner = i) : Wins f n i := by
  obtain ⟨s,mem,ho,hit⟩ := hi
  exact ⟨⟨s,(h.2 _).mp mem,ho,hit⟩,fun x at' bh => un x ((h.2 _).mpr at') bh⟩

theorem exRootWins : Wins exFile (.root "make_ready") 11 :=
  wins_of_exact_true exRootTapeExact ⟨⟨11,rowOffset exFile 11,true⟩,by simp [exWire],rfl,rfl⟩ (by simp [exWire])

theorem exLeftWins : Wins exFile (.child "LeftLabel" "seed") 9 :=
  wins_of_exact_true exLeftTapeExact ⟨⟨9,rowOffset exFile 9,true⟩,by simp [exWire],rfl,rfl⟩
    (by intro s h ht; simp [exWire] at h; rcases h with rfl|rfl <;> simp_all)

theorem exRightWins : Wins exFile (.child "RightLabel" "seed") 10 :=
  wins_of_exact_true exRightTapeExact ⟨⟨10,rowOffset exFile 10,true⟩,by simp [exWire],rfl,rfl⟩ (by simp [exWire])

theorem exNextWins : Wins exFile (.next "finish" "rose") 13 :=
  wins_of_exact_true exNextTapeExact ⟨⟨13,rowOffset exFile 13,true⟩,by simp [exWire],rfl,rfl⟩
    (by intro s h ht; simp [exWire] at h; rcases h with rfl|rfl <;> simp_all)


set_option maxRecDepth 8192 in
theorem exAuthoredCompletedRelease :
    AuthoredCompletedRelease622 exFile 15 exClaim exReference := by
  unfold AuthoredCompletedRelease622
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,by (unfold OnlyBinding; fixture_all),
    ⟨rfl,by fixture_all⟩,exRootWins,exLeftWins,exRightWins,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    exPairRoleAt,rfl,rfl,rfl,
    exLeftRoleAt,exRightRoleAt,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    ⟨rfl,by fixture_all⟩,⟨rfl,by fixture_all⟩,?_,⟨rfl,by fixture_all⟩,rfl⟩
  refine ⟨fun v => if v = "x" then some "rose" else none, ?_, rfl, ?_, ?_⟩
  · change (if "x" = "x" then some "rose" else none) = some "rose"
    simp
  · change (if "x" = "x" then some "rose" else none) = some "rose"
    simp
  · intro v h
    have hv : v = "x" := by
      by_cases hv' : v = "x"
      · exact hv'
      · simp [hv'] at h
    subst v
    exact Or.inl rfl

set_option maxRecDepth 8192 in
theorem exOriginalAfterRead : OriginalAfterRead622 exFile exClaim exReference := by
  exact ⟨exNextWins,rfl,exFinalRoleAt,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fixed_target_applies_to_the_actual_release
    (h : ScopedCanonicalSingleReleaseI119) :
    ∃ w, ExactReleaseWire622 exFile exClaim exReference w ∧
      checkOriginal positiveBytes 15 exClaim w = true :=
  (h positiveBytes 15).1 exFile positive_original_canonical exClaim exReference
    exAuthoredCompletedRelease exOriginalAfterRead

theorem positive_wire_has_independent_evidence :
    ExactReleaseWire622 exFile exClaim exReference exWire :=
  ⟨exRootTapeExact,exLeftTapeExact,exRightTapeExact,exNextTapeExact,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
