import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142179_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 8]⟩, ⟨.not, [9]⟩], 10⟩
end PEqualNP.Outside.L_meta_142179_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_142179 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (54043195541028864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_142179_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_142179_aux.wit], by decide, by decide +kernel⟩
