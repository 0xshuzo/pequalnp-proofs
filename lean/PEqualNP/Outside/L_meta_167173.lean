import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167173_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_167173_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_167173 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361588495187968000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_167173_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167173_aux.wit], by decide, by decide +kernel⟩
