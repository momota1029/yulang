import Yulang.I143OpenWidthDefault683

/-! Reusable closure of modular envelopes under a finite raw record
spine. The conservative solver can use either of the two witnessed
default routes without guessing payload types or row assignments. -/
namespace Yulang.I143.C683.FlatEnvelope

open Common (Ty Row Subtype rowLe)
open CommonFinite (ProducerLeAt producerLeAt_iff_probe)
open C682.ModularEnvelope (Envelope template)
open C681.Rectangles (T)
open C681.AdaptiveTags (tags)
open C681.RankPackets (branchUnion)
open C681.UnboundedBundles (union_support)
open C679.NoFiniteProbes (tagged)

variable {ι : Type}

private theorem trans_at {A B C : T} {r : Nat}
    (ab : ProducerLeAt rowLe r A B) (bc : ProducerLeAt rowLe r B C) :
    ProducerLeAt rowLe r A C :=
  (producerLeAt_iff_probe _ _ _).mpr (fun e o h =>
    (producerLeAt_iff_probe _ _ _).mp ab e o ((producerLeAt_iff_probe _ _ _).mp bc e o h))

/-- The replacement types must be mutually subtype equivalent at the
existing Common semantics; no equality of syntax is presumed. -/
def transport (p : Envelope ι) (v : (ι → Ty) → Ty) (l u : Ty)
    (body : ∀ e, Common.Equivalent (v e) (p.value e))
    (lo : Common.Equivalent l p.lower) (hi : Common.Equivalent u p.upper) : Envelope ι where
  value := v
  lower := l
  upper := u
  brackets e := ⟨Common.subtype_trans lo.1 (Common.subtype_trans (p.brackets e).1 (body e).2),
    Common.subtype_trans (body e).1 (Common.subtype_trans (p.brackets e).2 hi.2)⟩
  transfer d r Q i fresh := by
    let e : ι → Ty := fun _ => tagged i
    exact ⟨fun h => trans_at ((p.transfer d r Q i fresh).1 (trans_at h ((body e).1 d r))) (lo.2 d r),
      fun h => trans_at (hi.1 d r) ((p.transfer d r Q i fresh).2 (trans_at ((body e).2 d r) h))⟩

def table (ls : List Nat) (fields : Nat → Envelope ι) : Envelope ι where
  value e := C682.FlatRecord.concrete (fun l => (fields l).value e) ls
  lower := C682.FlatRecord.concrete (fun l => (fields l).lower) ls
  upper := C682.FlatRecord.concrete (fun l => (fields l).upper) ls
  brackets e := ⟨C682.FlatRecord.concrete_mono _ _ ls (fun l _ => ((fields l).brackets e).1),
    C682.FlatRecord.concrete_mono _ _ ls (fun l _ => ((fields l).brackets e).2)⟩
  transfer d r Q i fresh := by
    cases d with
    | zero => simp only [C682.FlatRecord.observe_zero]; exact ⟨id,id⟩
    | succ d =>
      simp only [C682.FlatRecord.observe_succ]
      constructor
      · intro h
        obtain ⟨base,body⟩ := (C682.FlatRecord.target _ _ _ _).mp h
        exact (C682.FlatRecord.target _ _ _ _).mpr ⟨base,fun l mem opt =>
          ((fields l).transfer d r _ i
            (fun m => fresh (C682.FieldChannels.view_support l Q opt m))).1 (body l mem opt)⟩
      · intro h
        obtain ⟨base,body⟩ := (C682.FlatRecord.source _ _ _ _).mp h
        exact (C682.FlatRecord.source _ _ _ _).mpr ⟨base,fun l mem opt xs m =>
          ((fields l).transfer d r _ i (fun bad =>
            fresh (union_support xs _ (C682.FieldChannels.supports l Q [] opt xs m) bad))).2
            (body l mem opt xs m)⟩

def topEnvelope : Envelope ι := template (.fixed .top)

private theorem equivalent (xs : List (Nat × Envelope ι)) (f : Envelope ι → Ty) (h : f topEnvelope = .top) :
    Common.Equivalent (RawFlat.concrete (xs.map fun (k,a) => (k,f a)))
      (C682.FlatRecord.concrete (fun k => f (RawFlat.lookup topEnvelope xs k)) (RawFlat.labels xs)) := by
  have eq : RawFlat.lookup (.top : Ty) (xs.map fun (k,a) => (k,f a)) =
      fun k => f (RawFlat.lookup topEnvelope xs k) := by
    funext k
    rw [← h]
    exact RawFlat.lookup_map f topEnvelope xs k
  simpa only [RawFlat.labels_map,eq] using RawFlat.concrete_view (xs.map fun (k,a) => (k,f a))

def raw (xs : List (Nat × Envelope ι)) : Envelope ι :=
  transport (table (RawFlat.labels xs) (RawFlat.lookup topEnvelope xs))
    (fun e => RawFlat.concrete (xs.map fun (l,p) => (l,p.value e)))
    (RawFlat.concrete (xs.map fun (l,p) => (l,p.lower)))
    (RawFlat.concrete (xs.map fun (l,p) => (l,p.upper)))
    (fun e => equivalent xs (fun p => p.value e) rfl)
    (equivalent xs Envelope.lower rfl) (equivalent xs Envelope.upper rfl)

theorem raw_value (xs : List (Nat × Envelope ι)) (e : ι → Ty) :
    (raw xs).value e = RawFlat.concrete (xs.map fun (l,p) => (l,p.value e)) := rfl

theorem raw_lower (xs : List (Nat × Envelope ι)) :
    (raw xs).lower = RawFlat.concrete (xs.map fun (l,p) => (l,p.lower)) := rfl

theorem raw_upper (xs : List (Nat × Envelope ι)) :
    (raw xs).upper = RawFlat.concrete (xs.map fun (l,p) => (l,p.upper)) := rfl

def payload (xs : List (Nat × Envelope ι)) (e : ι → Ty) : List (Nat × Ty) :=
  xs.map fun (l,p) => (l,p.value e)

theorem labels_payload (xs : List (Nat × Envelope ι)) (e : ι → Ty) :
    RawFlat.labels (payload xs e) = RawFlat.labels xs := RawFlat.labels_map (fun p : Envelope ι => p.value e) xs

theorem head_top (l : Nat) (xs : List (Nat × Envelope ι)) (e : ι → Ty) :
    (raw ((l,topEnvelope)::xs)).value e = Common.record l .top ((raw xs).value e) := rfl

def defaultPresent (l : Nat) (xs : List (Nat × Envelope ι)) (h : l ∈ RawFlat.labels xs)
    (fallback : (ι → Ty) → Ty) : Envelope ι :=
  transport (raw xs)
    (fun e => Common.recordDefault l ((raw xs).value e) (fallback e))
    (raw xs).lower (raw xs).upper
    (fun e => OpenWidthDefault.raw_present l (payload xs e)
      (by rw [labels_payload]; exact h) (fallback e))
    ⟨Common.subtype_refl _,Common.subtype_refl _⟩
    ⟨Common.subtype_refl _,Common.subtype_refl _⟩

def defaultMissing (l : Nat) (xs : List (Nat × Envelope ι)) (h : l ∉ RawFlat.labels xs)
    (fallback : (ι → Ty) → Ty) : Envelope ι :=
  let front := raw ((l,topEnvelope)::xs)
  transport front
    (fun e => Common.recordDefault l ((raw xs).value e) (fallback e))
    front.lower front.upper
    (fun e => OpenWidthDefault.raw_absent l (payload xs e)
      (by rw [labels_payload]; exact h) (fallback e))
    ⟨Common.subtype_refl _,Common.subtype_refl _⟩
    ⟨Common.subtype_refl _,Common.subtype_refl _⟩

end Yulang.I143.C683.FlatEnvelope
