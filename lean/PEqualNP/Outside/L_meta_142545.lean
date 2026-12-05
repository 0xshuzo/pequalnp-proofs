import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142545_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [4, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_142545_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_142545 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445055228143206400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_142545_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_142545_aux.wit], by decide, by decide +kernel⟩
