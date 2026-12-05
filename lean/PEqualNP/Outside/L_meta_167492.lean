import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167492_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [9, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_167492_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_167492 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771750482581897408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_167492_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167492_aux.wit], by decide, by decide +kernel⟩
