import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141747_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [8]⟩], 9⟩
end PEqualNP.Outside.L_meta_141747_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_141747 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4919150517701334357 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_141747_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141747_aux.wit], by decide, by decide +kernel⟩
