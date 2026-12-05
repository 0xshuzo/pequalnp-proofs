import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145624_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_145624_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_145624 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4921383587163161676 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_145624_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_145624_aux.wit], by decide, by decide +kernel⟩
