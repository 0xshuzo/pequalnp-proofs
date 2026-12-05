import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168352_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.or, [4, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [9, 7]⟩], 10⟩
end PEqualNP.Outside.L_meta_168352_aux

open PEqualNP.Outside.L_meta_168352_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_168352 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650245870758570 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
