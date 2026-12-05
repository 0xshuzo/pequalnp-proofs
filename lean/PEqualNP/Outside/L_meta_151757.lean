import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151757_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [0]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [9, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_151757_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_151757 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8574984534393618432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_151757_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151757_aux.wit], by decide, by decide +kernel⟩
