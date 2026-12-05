import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_161918

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [2, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [1, 5]⟩,
    ⟨.or, [8, 9]⟩, ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_161918

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_161918 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3342643 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_161918.witness, PEqualNP.Outside.L_meta_161918.basis, by decide, by decide +kernel⟩
