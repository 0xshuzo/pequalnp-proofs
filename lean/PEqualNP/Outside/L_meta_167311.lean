import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167311_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [6, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_167311_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_167311 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3688504376909902384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_167311_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167311_aux.wit], by decide, by decide +kernel⟩
