import DeclaredOperation671

namespace Dots.I134.C672
open Dots.I134.C671 Dots.I134.C670 Dots.I137.C669 Dots.I137.C667.Mask

structure File where
  path : String
  bytes : Bytes
  deriving DecidableEq, Repr

structure Query where
  consumer : String
  window : Range

structure Result where
  consumer : File
  provider : File
  name : PlainAct
  deriving DecidableEq, Repr

def filesAt (files : List File) (path : String) : List File :=
  files.filter (fun file => file.path == path)

def matchingDecls (files : List File) (d : PlainAct) : List File :=
  files.filter (fun file => readAct file.bytes == some d)

def bundleRead (files : List File) (q : Query) : Option Result := do
  let [b] := filesAt files q.consumer | none
  let .direct0 f o ← fromOriginal b.bytes q.window | none
  let name : PlainAct := ⟨f,o⟩
  let [provider] := matchingDecls files name | none
  let [_] := filesAt files provider.path | none
  return ⟨b,provider,name⟩

theorem matching_membership (files : List File) (file : File) (d : PlainAct) :
    file ∈ matchingDecls files d ↔ file ∈ files ∧ CanonicalAct file.bytes d := by
  simp [matchingDecls, reads_exact_canonical_act]

instance (raw : Bytes) (d : PlainAct) : Decidable (CanonicalAct raw d) :=
  decidable_of_iff (readAct raw = some d) (reads_exact_canonical_act raw d)

def canonicalDeclarations (files : List File) (d : PlainAct) : List File :=
  files.filter (fun file => decide (CanonicalAct file.bytes d))

theorem canonical_matches (files : List File) (d : PlainAct) :
    canonicalDeclarations files d = matchingDecls files d := by
  unfold canonicalDeclarations matchingDecls
  congr 1
  funext f
  by_cases h : readAct f.bytes = some d <;> simp [← reads_exact_canonical_act, h]

def BundleWritten (files : List File) (q : Query) (out : Result) : Prop :=
  filesAt files q.consumer = [out.consumer] ∧
  BodyOriginWritten out.consumer.bytes q.window (.direct0 out.name.family out.name.operation) ∧
  canonicalDeclarations files out.name = [out.provider] ∧
  filesAt files out.provider.path = [out.provider]

theorem bundle_read_exact (files : List File) (q : Query) (out : Result) :
    bundleRead files q = some out ↔ BundleWritten files q out := by
  constructor
  · intro h
    unfold bundleRead at h
    split at h
    next b bEq =>
      obtain ⟨value,hBody,continuation⟩ := Option.bind_eq_some_iff.mp h
      cases value with
      | pureTrue => contradiction
      | direct0 f o =>
        change (match matchingDecls files ⟨f,o⟩ with
          | [a] => (match filesAt files a.path with
            | [_] => some ⟨b,a,⟨f,o⟩⟩
            | _ => none)
          | _ => none) = some out at continuation
        split at continuation
        next a aEq =>
          split at continuation
          next orig origEq =>
            cases continuation
            have aMem : a ∈ files := ((matching_membership files a ⟨f,o⟩).mp (by simp [aEq])).1
            have e : a ∈ filesAt files a.path := by
              simp [filesAt,aMem]
            have same : a = orig := by simpa [origEq] using e
            exact ⟨bEq,(body_origin_exact _ _ _).mp hBody,by simpa only [canonical_matches] using aEq,
              by simpa [same] using origEq⟩
          next => contradiction
        next => contradiction
    next => contradiction
  · intro h
    obtain ⟨b,r,⟨f,o⟩⟩ := out
    obtain ⟨bEq,bW,aEq,oEq⟩ := h
    have bodyEq := (body_origin_exact _ _ _).mpr bW
    simp [bundleRead,bEq,bodyEq,canonical_matches] at aEq ⊢
    simp [aEq,oEq]

theorem bundle_keeps_exact_original_provider (files : List File) (q : Query) (out : Result)
    (h : bundleRead files q = some out) :
    out.provider ∈ files ∧ CanonicalAct out.provider.bytes out.name ∧
    ∀ alt ∈ files, CanonicalAct alt.bytes out.name → alt = out.provider := by
  obtain ⟨_,_,only,_⟩ := (bundle_read_exact _ _ _).mp h
  have p : out.provider ∈ matchingDecls files out.name := by simp [← canonical_matches,only]
  obtain ⟨mem,canonical⟩ := (matching_membership _ _ _).mp p
  refine ⟨mem,canonical,?_⟩
  intro alt hm hc
  have m := (matching_membership files alt out.name).mpr ⟨hm,hc⟩
  simpa [← canonical_matches,only] using m

theorem exact_original_provider_names (files : List File) (q : Query) (out : Result)
    (h : bundleRead files q = some out) :
    originalSlice out.provider.bytes ⟨start.length,start.length+out.name.family.length⟩ = out.name.family ∧
    originalSlice out.provider.bytes ⟨start.length+out.name.family.length+middle.length,
      start.length+out.name.family.length+middle.length+out.name.operation.length⟩ = out.name.operation :=
  original_declaration_retains_both_name_windows _ _ (bundle_keeps_exact_original_provider _ _ _ h).2.1

end Dots.I134.C672

#print axioms Dots.I134.C672.matching_membership
#print axioms Dots.I134.C672.canonical_matches
#print axioms Dots.I134.C672.bundle_read_exact
#print axioms Dots.I134.C672.bundle_keeps_exact_original_provider
#print axioms Dots.I134.C672.exact_original_provider_names
