import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167410_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [5, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_167410_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_167410 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069750068223 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_167410_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167410_aux.wit], by decide, by decide +kernel⟩
