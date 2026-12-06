import DocCompose666
open Dots.I137.C666
open DashOwner DocJudge

def check (tag : String) (b : Bool) : IO Unit :=
  if b then IO.println ("PASS " ++ tag) else throw <| IO.userError tag

def main : IO Unit := do
  let pos : Position := .lineStart 2
  let original := "---\t \r\n雪".toList
  check "canonical block opener accepts horizontal suffix then CRLF and commits three bytes"
    (decide (full original 50 pos = some ⟨.blockOpen,50,53⟩))
  check "when one hyphen is already owned, same range needs only two trailing marker bytes"
    (decide (byParts ['-'] "--\t \r\n雪".toList 50 pos = some ⟨⟨.blockOpen,50,53⟩,2⟩))
  check "two hyphens at the same-line statement marker use the line form"
    (decide (full "-- 注".toList 9 .sameLine = some ⟨.line,9,11⟩))
  check "failed strict triple never falls back to a line document"
    (["--- note\n","---\r","---","----\n"].all (fun s => (full s.toList 50 pos).isNone))
  check "non-statement context rejects even a strict opening marker"
    ((full original 50 .nonStatement).isNone)
  let c : Context := ⟨.nud,none,120,true,some 2,2,false⟩
  check "exact canonical indentation and strict judge preserve the doc marker"
    (documentMarker (withJudge c original) original && !ordinaryDash (withJudge c original) original)
  check "wrong indentation permits ordinary dash rather than borrowing canonical owner"
    (ordinaryDash (withJudge {c with indent := some 3} original) original)
  check "moving both inline absolute positions is not moving only the observation cursor"
    (let s := "-- doc".toList
     !ordinaryDash (translate 1 atLimit) s && ordinaryDash {atLimit with origin := 41} s)
