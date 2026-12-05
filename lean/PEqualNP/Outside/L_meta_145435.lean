import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145435_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_145435_aux

open PEqualNP.Outside.L_meta_145435_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_145435 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17433997107268812799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
