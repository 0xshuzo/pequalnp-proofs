import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154384_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_154384_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_154384 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8646911280273162239 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_154384_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_154384_aux.wit], by decide, by decide +kernel⟩
