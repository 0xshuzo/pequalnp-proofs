import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155025_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [7, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_155025_aux

open PEqualNP.Outside.L_meta_155025_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_155025 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13902876967317860592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
