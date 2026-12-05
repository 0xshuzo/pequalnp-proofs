import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142543_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [6, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_142543_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_142543 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3616953451574067200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_142543_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_142543_aux.wit], by decide, by decide +kernel⟩
