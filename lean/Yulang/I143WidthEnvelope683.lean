import Yulang.I143WidthDefault683

/-! Concrete polar envelopes for explicit finite record width, including
closed tails and first-occurrence payloads for repeated labels. -/
namespace Yulang.I143.C683.WidthEnvelope

open Common (Ty Row Subtype rowLe)
open CommonFinite (ProducerLeAt producerLeAt_iff_probe)
open C682.ModularEnvelope (Envelope template)
open C681.Rectangles (T)
open C681.AdaptiveTags (tags)
open C681.RankPackets (branchUnion)
open C681.UnboundedBundles (union_support)

variable {ι : Type} (closed : Bool)

def table (ls : List Nat) (fields : Nat → Envelope ι) : Envelope ι where
  value e := WidthTable.concrete closed (fun l => (fields l).value e) ls
  lower := WidthTable.concrete closed (fun l => (fields l).lower) ls
  upper := WidthTable.concrete closed (fun l => (fields l).upper) ls
  brackets e := ⟨WidthTable.concrete_mono closed _ _ ls (fun l _ => ((fields l).brackets e).1),
    WidthTable.concrete_mono closed _ _ ls (fun l _ => ((fields l).brackets e).2)⟩
  transfer d r Q i fresh := by
    cases d with
    | zero => simp only [WidthTable.observe_zero]; exact ⟨id,id⟩
    | succ d =>
      simp only [WidthTable.observe_succ]
      constructor
      · intro h
        obtain ⟨base,body⟩ := (WidthTable.target closed _ _ _ _).mp h
        exact (WidthTable.target closed _ _ _ _).mpr ⟨base,fun l mem opt =>
          ((fields l).transfer d r _ i
            (fun m => fresh (C682.FieldChannels.view_support l Q opt m))).1 (body l mem opt)⟩
      · intro h
        obtain ⟨base,body⟩ := (WidthTable.source closed _ _ _ _).mp h
        exact (WidthTable.source closed _ _ _ _).mpr ⟨base,fun l mem opt xs m =>
          ((fields l).transfer d r _ i (fun bad =>
            fresh (union_support xs _ (C682.FieldChannels.supports l Q [] opt xs m) bad))).2
            (body l mem opt xs m)⟩

abbrev topEnvelope : Envelope ι := FlatEnvelope.topEnvelope

private theorem equivalent (xs : List (Nat × Envelope ι)) (f : Envelope ι → Ty) (h : f topEnvelope = .top) :
    Common.Equivalent (WidthRaw.concrete closed (xs.map fun (k,a) => (k,f a)))
      (WidthTable.concrete closed (fun k => f (RawFlat.lookup topEnvelope xs k)) (RawFlat.labels xs)) := by
  have eq : RawFlat.lookup (.top : Ty) (xs.map fun (k,a) => (k,f a)) =
      fun k => f (RawFlat.lookup topEnvelope xs k) := by
    funext k
    rw [← h]
    exact RawFlat.lookup_map f topEnvelope xs k
  simpa only [RawFlat.labels_map,eq] using WidthRaw.concrete_view closed (xs.map fun (k,a) => (k,f a))

def raw (xs : List (Nat × Envelope ι)) : Envelope ι :=
  FlatEnvelope.transport (table closed (RawFlat.labels xs) (RawFlat.lookup topEnvelope xs))
    (fun e => WidthRaw.concrete closed (xs.map fun (l,p) => (l,p.value e)))
    (WidthRaw.concrete closed (xs.map fun (l,p) => (l,p.lower)))
    (WidthRaw.concrete closed (xs.map fun (l,p) => (l,p.upper)))
    (fun e => equivalent closed xs (fun p => p.value e) rfl)
    (equivalent closed xs Envelope.lower rfl) (equivalent closed xs Envelope.upper rfl)

theorem raw_value (xs : List (Nat × Envelope ι)) (e : ι → Ty) :
    (raw closed xs).value e = WidthRaw.concrete closed (xs.map fun (l,p) => (l,p.value e)) := rfl

theorem raw_lower (xs : List (Nat × Envelope ι)) :
    (raw closed xs).lower = WidthRaw.concrete closed (xs.map fun (l,p) => (l,p.lower)) := rfl

theorem raw_upper (xs : List (Nat × Envelope ι)) :
    (raw closed xs).upper = WidthRaw.concrete closed (xs.map fun (l,p) => (l,p.upper)) := rfl

end Yulang.I143.C683.WidthEnvelope
