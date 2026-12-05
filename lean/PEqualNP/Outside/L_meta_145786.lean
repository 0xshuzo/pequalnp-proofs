import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145786_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_145786_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_145786 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9607678634631714 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_145786_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_145786_aux.wit], by decide, by decide +kernel⟩
