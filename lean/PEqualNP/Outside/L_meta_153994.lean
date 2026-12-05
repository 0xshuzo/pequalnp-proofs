import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153994_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [9, 12]⟩], 13⟩
end PEqualNP.Outside.L_meta_153994_aux

open PEqualNP.Outside.L_meta_153994_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_153994 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18378064183418683392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
