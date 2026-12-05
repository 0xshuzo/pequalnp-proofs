import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_163963_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_163963_aux

open PEqualNP.Outside.L_meta_163963_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_163963 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (52780584726528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
