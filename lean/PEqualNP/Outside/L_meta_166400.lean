import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166400_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 10]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 12]⟩], 13⟩
end PEqualNP.Outside.L_meta_166400_aux

open PEqualNP.Outside.L_meta_166400_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_166400 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868082073858146355 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
