import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166202_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.not, [5]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [3]⟩, ⟨.and, [10, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_166202_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_166202 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1030793134335 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_166202_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166202_aux.wit], by decide, by decide +kernel⟩
