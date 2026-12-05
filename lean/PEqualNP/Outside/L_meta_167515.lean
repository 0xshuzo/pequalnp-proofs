import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167515_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [7, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_167515_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_167515 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14762180406587228245 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_167515_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167515_aux.wit], by decide, by decide +kernel⟩
