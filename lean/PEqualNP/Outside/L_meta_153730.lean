import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153730_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_153730_aux

open PEqualNP.Outside.L_meta_153730_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_153730 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868294004855834760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
