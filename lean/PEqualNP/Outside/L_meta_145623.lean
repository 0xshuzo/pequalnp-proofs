import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145623_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [1, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_145623_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_145623 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987215726352846028 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_145623_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_145623_aux.wit], by decide, by decide +kernel⟩
