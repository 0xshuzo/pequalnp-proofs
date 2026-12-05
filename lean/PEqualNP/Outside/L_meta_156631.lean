import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156631

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [1]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [2, 8]⟩,
    ⟨.or, [4, 5]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156631

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156631 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578658688182255616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_156631.witness, PEqualNP.Outside.L_meta_156631.basis, by decide, by decide +kernel⟩
