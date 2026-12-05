import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150048_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [7, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_150048_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_150048 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742974197927680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_150048_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150048_aux.wit], by decide, by decide +kernel⟩
