import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152337_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.not, [2]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [4, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_152337_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_152337 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462602758258688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_152337_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152337_aux.wit], by decide, by decide +kernel⟩
