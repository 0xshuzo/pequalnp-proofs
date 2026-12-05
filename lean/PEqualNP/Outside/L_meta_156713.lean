import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156713_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.not, [5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [8, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_156713_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_156713 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4244438016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_156713_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156713_aux.wit], by decide, by decide +kernel⟩
