import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153988_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [8, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_153988_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_153988 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17370930293347782929 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_153988_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_153988_aux.wit], by decide, by decide +kernel⟩
