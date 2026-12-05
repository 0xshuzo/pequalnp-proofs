import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147498_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [10, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_147498_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_147498 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462594437873663 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_147498_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147498_aux.wit], by decide, by decide +kernel⟩
