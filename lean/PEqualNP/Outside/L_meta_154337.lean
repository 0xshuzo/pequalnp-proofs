import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154337_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [4, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_154337_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_154337 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446612686364968960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_154337_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_154337_aux.wit], by decide, by decide +kernel⟩
