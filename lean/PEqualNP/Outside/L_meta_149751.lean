import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149751_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [10]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 12]⟩], 13⟩
end PEqualNP.Outside.L_meta_149751_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_149751 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6917352418585829215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_149751_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149751_aux.wit], by decide, by decide +kernel⟩
