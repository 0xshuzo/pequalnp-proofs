import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142544_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.not, [9]⟩], 10⟩
end PEqualNP.Outside.L_meta_142544_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_142544 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (280740537368405 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_142544_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_142544_aux.wit], by decide, by decide +kernel⟩
