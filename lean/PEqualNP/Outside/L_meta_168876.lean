import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168876

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 3]⟩,
    ⟨.and, [8, 9]⟩, ⟨.and, [4, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168876

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_168876 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (505529058290040832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_168876.witness, PEqualNP.Outside.L_meta_168876.basis, by decide, by decide +kernel⟩
