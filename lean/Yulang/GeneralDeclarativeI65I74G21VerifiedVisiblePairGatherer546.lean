import Init

/-! A fuelled reordering of already written entries, not a completeness check
for unmatched input. The pairing function supplies the interpretation of a pair. -/
namespace Yulang.G21OriginalKind535.SharedPlace546

def firstPartner {α : Type} (fits : α → Bool) : List α → Option (α × List α)
  | [] => none
  | x::xs =>
    if fits x then some (x,xs)
    else (firstPartner fits xs).map (fun a => (a.1,x::a.2))

theorem a_chosen_partner_and_remaining_entries_have_exactly_the_original_members
    {α : Type} (fits : α → Bool) (xs : List α) {pair : α × List α}
    (read : firstPartner fits xs = some pair) : ∀ a, a ∈ xs ↔ a ∈ pair.1::pair.2 := by
  induction xs generalizing pair with
  | nil => cases read
  | cons x xs ih =>
    by_cases h : fits x = true
    · have eq : (x,xs) = pair := by simpa [firstPartner,h] using read
      cases eq
      exact fun _ => Iff.rfl
    · have opt : (firstPartner fits xs).map (fun a => (a.1,x::a.2)) = some pair := by
        simpa [firstPartner,h] using read
      obtain ⟨p,got,done⟩ := Option.map_eq_some_iff.mp opt
      subst pair
      intro a
      simp only [List.mem_cons,ih got a,or_left_comm]

def gatherPairs {α : Type} (order : α → α → Option (α × α)) :
    Nat → List α → Option (List α)
  | _, [] => some []
  | 0, _::_ => none
  | n+1, a::as => do
    let (b,rest) ← firstPartner (fun b => (order a b).isSome) as
    let (first,second) ← order a b
    let rest' ← gatherPairs order n rest
    pure (first :: second :: rest')

theorem gathering_only_reorders_actual_written_entries
    {α : Type} (order : α → α → Option (α × α))
    (valid : ∀ a b a' b', order a b = some (a',b') → ∀ v, v ∈ [a,b] ↔ v ∈ [a',b'])
    (n : Nat) (xs ys : List α) (built : gatherPairs order n xs = some ys) :
    ∀ v, v ∈ xs ↔ v ∈ ys := by
  induction n generalizing xs ys with
  | zero =>
    cases xs with
    | nil => cases Option.some.inj built; intro v; rfl
    | cons _ _ => cases built
  | succ n ih =>
    cases xs with
    | nil => cases Option.some.inj built; intro v; rfl
    | cons a as =>
      unfold gatherPairs at built
      obtain ⟨⟨b,rest⟩,pick,next⟩ := Option.bind_eq_some_iff.mp built
      obtain ⟨⟨a',b'⟩,orderOk,tail⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨more,builtRest,done⟩ := Option.bind_eq_some_iff.mp tail
      cases Option.some.inj done
      intro v
      have h := a_chosen_partner_and_remaining_entries_have_exactly_the_original_members _ as pick v
      change v ∈ as ↔ v ∈ b::rest at h
      have p := valid a b a' b' orderOk v
      have q := ih rest more builtRest v
      simp only [List.mem_cons,List.not_mem_nil,or_false] at p
      simp only [List.mem_cons,h,← or_assoc,p,q]

end Yulang.G21OriginalKind535.SharedPlace546
