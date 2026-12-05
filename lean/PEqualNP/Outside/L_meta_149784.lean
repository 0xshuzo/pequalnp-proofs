import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149784_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [9]⟩], 10⟩
end PEqualNP.Outside.L_meta_149784_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_149784 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4294954959 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_149784_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149784_aux.wit], by decide, by decide +kernel⟩
