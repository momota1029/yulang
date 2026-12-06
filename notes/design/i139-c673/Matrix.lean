import Yulang.I139DeclaredAstRelayAllRows673

namespace Dots.I139.C673.IndependentMatrix
open Dots.I139.C673

def bit (n k : Nat) : Bool := (n / 2^k) % 2 == 1

/-- A separately constructed AST, with independently varied source features.
    Neither fixture definitions nor generated rows are used. -/
def fromMask (mask : Nat) : Ast :=
  let hasReceiver := bit mask 0
  let showReceiver := bit mask 1
  let duplicateReceiver := bit mask 2
  let duplicateField := bit mask 3
  let correctFormal := bit mask 4
  let declaredArgumentBinder := bit mask 5
  let hasOperation := bit mask 6
  let perform := bit mask 7
  let pureExpected := bit mask 8
  let addUnrelated := bit mask 9
  let rd : ReceiverDecl :=
    ⟨"service", "Packet", if pureExpected then .empty else .named "'expected"⟩
  let fd : FieldDecl :=
    ⟨"apply", true, .monoUnitBool (if correctFormal then "'q" else "'wrong")⟩
  let fields : List FieldDecl :=
    (if addUnrelated then [⟨"unusedField",true,.other⟩] else []) ++
      (if duplicateField then [fd,fd] else [fd])
  let receiverTree : ModuleTree :=
    .moduleNode "visibleToCall" showReceiver
      (if hasReceiver then
        .beside (.leaf true (.receiver rd))
          (if duplicateReceiver then .leaf true (.receiver rd) else .empty)
       else .empty)
  let argumentTree : ModuleTree :=
    .moduleNode "packets" true (.leaf true (.nominal ⟨"Packet",⟨"'q"⟩,fields⟩))
  let ops : ModuleTree := .moduleNode "knownEffects" true
    (.leaf true (.family ⟨82,[⟨"noise",hasOperation,.monoPureUnitBool⟩]⟩))
  ⟨.beside receiverTree (.beside argumentTree ops),
    [⟨"'expected"⟩,⟨"'actual"⟩,⟨"'untouched"⟩],
    ⟨"service","apply",⟨"Packet",
      if declaredArgumentBinder then "'actual" else "'phantom",
      if perform then .perform 82 "noise" else .truth⟩⟩⟩

/-- Truth table against the source-level description, not helper output.
    Bit 9 is deliberately semantically inert. -/
def expectedAcceptance (mask : Nat) : Bool :=
  bit mask 0 && bit mask 1 && !bit mask 2 && !bit mask 3 &&
  bit mask 4 && bit mask 5 && (!bit mask 7 || (bit mask 6 && !bit mask 8))

def agrees (mask : Nat) : Bool :=
  !(run (fromMask mask)).isEmpty == expectedAcceptance mask

#eval (List.range 1024).filter (fun mask => !agrees mask)
#eval ((List.range 1024).filter fun mask => !(run (fromMask mask)).isEmpty).length

end Dots.I139.C673.IndependentMatrix
