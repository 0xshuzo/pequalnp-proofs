import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149827_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [3, 9]⟩, ⟨.not, [10]⟩], 11⟩
end PEqualNP.Outside.L_meta_149827_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_149827 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777217650084095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_149827_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149827_aux.wit], by decide, by decide +kernel⟩
