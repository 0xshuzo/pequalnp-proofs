import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154840_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.not, [1]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [7, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_154840_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_154840 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3617008641920676659 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_154840_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_154840_aux.wit], by decide, by decide +kernel⟩
