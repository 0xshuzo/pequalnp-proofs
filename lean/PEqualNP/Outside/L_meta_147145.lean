import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147145_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.not, [2]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [6, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_147145_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_147145 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11577253439230443520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_147145_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147145_aux.wit], by decide, by decide +kernel⟩
