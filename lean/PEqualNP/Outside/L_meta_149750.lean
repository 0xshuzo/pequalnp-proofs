import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149750_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [0]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [10, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_149750_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_149750 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8463764900243920213 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_149750_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149750_aux.wit], by decide, by decide +kernel⟩
