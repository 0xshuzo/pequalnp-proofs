import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167993_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [3]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [10, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_167993_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_167993 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446725382011813888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_167993_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167993_aux.wit], by decide, by decide +kernel⟩
