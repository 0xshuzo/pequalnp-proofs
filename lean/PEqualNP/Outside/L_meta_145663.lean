import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145663_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [6, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_145663_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_145663 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742991377793023 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_145663_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_145663_aux.wit], by decide, by decide +kernel⟩
