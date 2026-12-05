import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151611_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [4, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_151611_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_151611 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17433434161610227712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_151611_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151611_aux.wit], by decide, by decide +kernel⟩
