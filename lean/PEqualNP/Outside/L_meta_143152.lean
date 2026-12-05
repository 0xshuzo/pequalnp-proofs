import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143152_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [6, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_143152_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_143152 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388628849657992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_143152_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_143152_aux.wit], by decide, by decide +kernel⟩
