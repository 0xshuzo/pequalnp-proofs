import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170618_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [10, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_170618_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_170618 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13907115648262140144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_170618_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170618_aux.wit], by decide, by decide +kernel⟩
