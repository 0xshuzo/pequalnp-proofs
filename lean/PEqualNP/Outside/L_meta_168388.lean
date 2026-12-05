import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168388_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [7, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_168388_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_168388 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872316969373097951 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_168388_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168388_aux.wit], by decide, by decide +kernel⟩
