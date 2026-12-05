import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139332_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [8, 7]⟩], 9⟩
end PEqualNP.Outside.L_meta_139332_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_139332 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8070573679429316608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_139332_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139332_aux.wit], by decide, by decide +kernel⟩
