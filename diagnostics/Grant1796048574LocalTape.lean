import PEqualNP.Defs
namespace LocalTape8953
open PEqualNP.CircuitLowerBounds
def board : Circuit := ⟨[⟨.or,[2,3]⟩,⟨.and,[0,7]⟩,⟨.or,[4,5]⟩,⟨.or,[0,9]⟩,
                          ⟨.and,[1,10]⟩,⟨.or,[8,11]⟩,⟨.or,[6,12]⟩],13⟩
def ins (b : Fin 128) : List Bool := List.ofFn (fun i : Fin 7 => b.val.testBit i.val)
def tgt (b : Fin 128) : Bool :=
  let x := b.val.testBit
  x 6 || (x 0 && x 1) || (x 0 && (x 2 || x 3)) || (x 1 && (x 4 || x 5))
def row (b : Fin 32) : List Bool := [false,false] ++
  List.ofFn (fun i : Fin 5 => b.val.testBit i.val)
def aliasAt (j : Nat) : Bool :=
  ((List.range (7+j)) ++ [14]).any fun k =>
    (List.finRange 32).all fun b =>
      (board.wires (row b)).getD (7+j) false == (board.wires (row b)).getD k false
theorem checkFull : ∀ b, board.eval (ins b) = tgt b := by decide +kernel
theorem fiveAliases : (List.range 7).filter aliasAt = [1,3,4,5,6] := by decide +kernel
end LocalTape8953
