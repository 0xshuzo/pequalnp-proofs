import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151277_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_151277_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_151277 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574251045289660175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_151277_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151277_aux.wit], by decide, by decide +kernel⟩
