import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166196_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [9, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_166196_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_166196 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12320346690567536640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_166196_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166196_aux.wit], by decide, by decide +kernel⟩
