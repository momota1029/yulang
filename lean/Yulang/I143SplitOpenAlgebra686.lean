import Yulang.I143SplitOptionalParser686

/-! Two independent tables are closed under both binary lattice
operations, provided the inputs satisfy their read dominance. -/
namespace Yulang.I143.C686.SplitOpenAlgebra
open Common (Ty Subtype rowLe)
open CommonFinite (ProbeAt MaskedProbeAt MaskedProbeStep producerLeAt_iff_probe)
open C681.Rectangles (T)
open C682.CovariantChannels (E O)
open C683.WidthTable (profile)
open C684.SplitChannels (mask_inter)
open C684.OptionalOnly (mask_union)
open SplitOpenMeet (surface concrete field_read optional_read probe_blend observe_succ observe_zero)
open SplitOpenCompare (Dominates)
open OpenJoin (common common_exact common_sub)

structure Tables (A : Type) where
  m : List Nat
  c : List Nat
  required : Nat → A
  optional : Nat → A
  nested : ∀ l ∈ m, l ∈ c

def observe (d : Nat) (P : Tables Ty) : Tables T :=
  ⟨P.m,P.c,fun l => Common.observeTy d (P.required l),fun l => Common.observeTy d (P.optional l),P.nested⟩
def flat (P : Tables T) : T := surface P.required P.optional P.m P.c
def regular (P : Tables Ty) : Ty := concrete P.required P.optional P.m P.c

def mergeMeet (combine : A → A → A) (P Q : Tables A) : Tables A :=
  ⟨P.m ++ Q.m,P.c ++ Q.c,SplitOpenMeet.blend combine P.m Q.m P.required Q.required,
    SplitOpenMeet.blend combine P.c Q.c P.optional Q.optional,
    SplitOpenPiece.nextRoster _ _ _ _ P.nested Q.nested⟩

def mergeJoin (combine : A → A → A) (P Q : Tables A) : Tables A :=
  ⟨common P.m Q.m,common P.c Q.c,fun l => combine (P.required l) (Q.required l),
    fun l => combine (P.optional l) (Q.optional l),common_sub _ _ _ _ P.nested Q.nested⟩

def valid (r : Nat) (P : Tables T) : Prop := Dominates r P.m P.required P.optional

theorem meet_valid (P Q : Tables T) (r : Nat) (p : valid r P) (q : valid r Q) :
    valid r (mergeMeet (.inter · ·) P Q) := by
  intro l hit e o known
  have mc := (mergeMeet (.inter · ·) P Q).nested l hit
  apply (probe_blend _ _ _ _ _ _ _ _ mc).mpr
  rcases (probe_blend _ _ _ _ _ _ _ _ hit).mp known with left | right
  · exact Or.inl ⟨P.nested l left.1,p l left.1 e o left.2⟩
  · exact Or.inr ⟨Q.nested l right.1,q l right.1 e o right.2⟩

theorem join_valid (P Q : Tables T) (r : Nat) (p : valid r P) (q : valid r Q) :
    valid r (mergeJoin (.union · ·) P Q) := by
  intro l hit e o seen
  obtain ⟨mP,mQ⟩ := (common_exact P.m Q.m l).mp hit
  have reads := (CommonFinite.probeAt_union _ _ _ _).mp seen
  exact (CommonFinite.probeAt_union _ _ _ _).mpr ⟨p l mP e o reads.1,q l mQ e o reads.2⟩

private theorem shape_same (P : Tables T) (r : Nat) (e : E) (h : List Nat) (o : O)
    (off : OpenJoin.structuralTag o) :
    MaskedProbeAt rowLe r e h (flat P) o ↔ OpenJoin.seesRecord e o := by
  obtain ⟨m,c,p,q,sub⟩ := P
  have refl := OpenJoin.surface_shape p m c r e h o off
  have eq : MaskedProbeAt rowLe r e h (surface p q m c) o ↔
      MaskedProbeAt rowLe r e h (C684.OpenOnly.surface p m c) o := by
    cases r <;> cases o <;> cases m <;> cases c <;>
      simp_all [surface,C684.OpenOnly.surface,C683.WidthTable.flat,OpenJoin.structuralTag,MaskedProbeAt,MaskedProbeStep]
  exact eq.trans refl

theorem mask_meet (P Q : Tables T) (r : Nat) (p : valid r P) (q : valid r Q)
    (e : E) (h : List Nat) (o : O) :
    MaskedProbeAt rowLe r e h (.inter (flat P) (flat Q)) o ↔
      MaskedProbeAt rowLe r e h (flat (mergeMeet (.inter · ·) P Q)) o := by
  let H := mergeMeet (.inter · ·) P Q
  have validH := meet_valid P Q r p q
  cases o
  case field l o =>
    unfold flat
    rw [mask_inter,field_read,field_read,field_read]
    change _ ↔ (l ∈ P.m ++ Q.m ∧ l ∉ h) ∧
      ProbeAt rowLe r e (SplitOpenMeet.blend (.inter · ·) P.m Q.m P.required Q.required l) o
    by_cases hit : l ∈ P.m ++ Q.m
    · rw [probe_blend _ _ _ _ _ _ _ _ hit]
      simp only [hit,true_and]
      grind
    · have ha : l ∉ P.m := fun h => hit (List.mem_append_left _ h)
      have hb : l ∉ Q.m := fun h => hit (List.mem_append_right _ h)
      simp [hit,ha,hb]
  case optional l o =>
    unfold flat
    rw [mask_inter,optional_read _ _ _ _ P.nested _ _ _ _ _ (fun hp => p l hp e o),
      optional_read _ _ _ _ Q.nested _ _ _ _ _ (fun hq => q l hq e o),
      optional_read _ _ _ _ H.nested _ _ _ _ _ (fun hm => validH l hm e o)]
    change _ ↔ profile false (P.c ++ Q.c) l h
      (ProbeAt rowLe r e (SplitOpenMeet.blend (.inter · ·) P.c Q.c P.optional Q.optional l) o) o
    by_cases hit : l ∈ P.c ++ Q.c
    · rw [probe_blend _ _ _ _ _ _ _ _ hit]
      simp [profile,hit]
      grind
    · have hc : l ∉ P.c := fun h => hit (List.mem_append_left _ h)
      have hd : l ∉ Q.c := fun h => hit (List.mem_append_right _ h)
      simp [profile,hit,hc,hd]
  all_goals
    rw [mask_inter,shape_same _ _ _ _ _ (by trivial),shape_same _ _ _ _ _ (by trivial),
      shape_same _ _ _ _ _ (by trivial)]
    simp

theorem mask_join (P Q : Tables T) (r : Nat) (p : valid r P) (q : valid r Q)
    (e : E) (h : List Nat) (o : O) :
    MaskedProbeAt rowLe r e h (.union (flat P) (flat Q)) o ↔
      MaskedProbeAt rowLe r e h (flat (mergeJoin (.union · ·) P Q)) o := by
  let H := mergeJoin (.union · ·) P Q
  have validH := join_valid P Q r p q
  cases o
  case field l o =>
    unfold flat
    rw [mask_union,field_read,field_read,field_read]
    change _ ↔ (l ∈ common P.m Q.m ∧ l ∉ h) ∧
      ProbeAt rowLe r e (.union (P.required l) (Q.required l)) o
    rw [common_exact,CommonFinite.probeAt_union]
    grind
  case optional l o =>
    unfold flat
    rw [mask_union,optional_read _ _ _ _ P.nested _ _ _ _ _ (fun hp => p l hp e o),
      optional_read _ _ _ _ Q.nested _ _ _ _ _ (fun hq => q l hq e o),
      optional_read _ _ _ _ H.nested _ _ _ _ _ (fun hm => validH l hm e o)]
    change _ ↔ profile false (common P.c Q.c) l h
      (ProbeAt rowLe r e (.union (P.optional l) (Q.optional l)) o) o
    rw [CommonFinite.probeAt_union]
    by_cases a : l ∈ P.c <;> by_cases b : l ∈ Q.c <;> by_cases held : l ∈ h <;>
      simp [profile,common_exact,a,b,held] <;> grind
  all_goals
    rw [mask_union,shape_same _ _ _ _ _ (by trivial),shape_same _ _ _ _ _ (by trivial),
      shape_same _ _ _ _ _ (by trivial)]
    simp

def binary (op : Bool) (join meet : A → A → A) : A → A → A :=
  if op then join else meet

def merge (op : Bool) (join meet : A → A → A) (P Q : Tables A) :=
  if op then mergeJoin join P Q else mergeMeet meet P Q

theorem merged_kernel (op : Bool) (P Q : Tables T) (r : Nat) (p : valid r P) (q : valid r Q)
    (e : E) (h : List Nat) (o : O) :
    MaskedProbeAt rowLe r e h (binary op (.union · ·) (.inter · ·) (flat P) (flat Q)) o ↔
      MaskedProbeAt rowLe r e h (flat (merge op (.union · ·) (.inter · ·) P Q)) o := by
  cases op
  · exact mask_meet P Q r p q e h o
  · exact mask_join P Q r p q e h o

def wellFormed (P : Tables Ty) : Prop := ∀ l ∈ P.m, Subtype (P.optional l) (P.required l)

theorem observe_valid (d r : Nat) (P : Tables Ty) (p : wellFormed P) : valid r (observe d P) :=
  SplitOpenEnvelope.from_subtype d r P.m P.required P.optional p

theorem observe_op (d : Nat) (op : Bool) (P Q : Ty) :
    Common.observeTy d (binary op (.union · ·) (.inter · ·) P Q) =
      binary op (.union · ·) (.inter · ·) (Common.observeTy d P) (Common.observeTy d Q) := by
  cases op <;> cases d <;> rfl

theorem observe_merge (d : Nat) (op : Bool) (P Q : Tables Ty) :
    observe d (merge op (.union · ·) (.inter · ·) P Q) =
      merge op (.union · ·) (.inter · ·) (observe d P) (observe d Q) := by
  cases op
  · unfold merge
    simp only [Bool.false_eq_true,ite_false]
    unfold observe mergeMeet
    have step (a b : List Nat) (p q : Nat → Ty) :
        (fun l => Common.observeTy d (SplitOpenMeet.blend (.inter · ·) a b p q l)) =
          SplitOpenMeet.blend (.inter · ·) a b (fun l => Common.observeTy d (p l))
            (fun l => Common.observeTy d (q l)) := by
      funext l
      exact SplitOpenPiece.walk_obs a b p q l d
    rw [step,step]
  · cases d <;> rfl

theorem merged_wellFormed (op : Bool) (P Q : Tables Ty) (p : wellFormed P) (q : wellFormed Q) :
    wellFormed (merge op (.union · ·) (.inter · ·) P Q) := by
  intro l tracked d r
  apply (producerLeAt_iff_probe _ _ _).mpr
  intro e o seen
  have dom : valid r (merge op (.union · ·) (.inter · ·) (observe d P) (observe d Q)) := by
    cases op
    · exact meet_valid _ _ _ (observe_valid d r P p) (observe_valid d r Q q)
    · exact join_valid _ _ _ (observe_valid d r P p) (observe_valid d r Q q)
  rw [← observe_merge] at dom
  exact dom l tracked e o seen

def dry (P : Tables A) : Tables T :=
  ⟨P.m,P.c,fun _ => .bottom,fun _ => .bottom,P.nested⟩

theorem dry_valid (P : Tables A) (r : Nat) : valid r (dry P) := fun _ _ _ _ h => h

theorem dry_comm (P Q : Tables Ty) (op : Bool) (r : Nat) (e : E) (h : List Nat) (o : O) :
    MaskedProbeAt rowLe r e h (flat (merge op (.union · ·) (.inter · ·) (dry P) (dry Q))) o ↔
      MaskedProbeAt rowLe r e h (flat (dry (merge op (.union · ·) (.inter · ·) P Q))) o := by
  have sub := (merge op (.union · ·) (.inter · ·) (dry P) (dry Q)).nested
  have dom : valid r (merge op (.union · ·) (.inter · ·) (dry P) (dry Q)) := by
    cases op
    · exact meet_valid _ _ _ (dry_valid _ _) (dry_valid _ _)
    · exact join_valid _ _ _ (dry_valid _ _) (dry_valid _ _)
  cases op
  · apply SplitOpenMeet.probeCongr _ _ _ _ _ _ sub r e h o (fun l hit t => dom l hit e t)
    all_goals intro l t; by_cases a : l ∈ P.m <;> by_cases b : l ∈ Q.m <;>
      by_cases c : l ∈ P.c <;> by_cases d : l ∈ Q.c <;>
      simp [merge,mergeMeet,dry,SplitOpenMeet.blend,a,b,c,d,CommonFinite.probeAt_inter]
  · apply SplitOpenMeet.probeCongr _ _ _ _ _ _ sub r e h o (fun l hit t => dom l hit e t)
    all_goals intro l t; simp [merge,mergeJoin,dry,CommonFinite.probeAt_union]

theorem concrete_exact (op : Bool) (P Q : Tables Ty) (p : wellFormed P) (q : wellFormed Q) :
    Common.Equivalent (binary op (.union · ·) (.inter · ·) (regular P) (regular Q))
      (regular (merge op (.union · ·) (.inter · ·) P Q)) := by
  have all (d r : Nat) (e : E) (o : O) :
      ProbeAt rowLe r e (Common.observeTy d (binary op (.union · ·) (.inter · ·) (regular P) (regular Q))) o ↔
        ProbeAt rowLe r e (Common.observeTy d (regular (merge op (.union · ·) (.inter · ·) P Q))) o := by
    rw [observe_op]
    cases d with
    | zero =>
      simp only [regular,observe_zero]
      have k := (merged_kernel op (dry P) (dry Q) r (dry_valid _ _) (dry_valid _ _) e [] o).trans
        (dry_comm P Q op r e [] o)
      cases r <;> exact k
    | succ d =>
      have sees (V : Tables Ty) : Common.observeTy (d+1) (regular V) = flat (observe d V) :=
        observe_succ d _ _ _ _
      rw [sees,sees,sees,observe_merge]
      have h := merged_kernel op (observe d P) (observe d Q) r (observe_valid d r P p) (observe_valid d r Q q) e [] o
      cases r <;> exact h
  exact ⟨fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mpr h),
    fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (all d r e o).mp h)⟩

end Yulang.I143.C686.SplitOpenAlgebra
