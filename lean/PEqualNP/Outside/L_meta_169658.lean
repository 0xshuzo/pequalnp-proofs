import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169658

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [3]⟩,
    ⟨.and, [2, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169658

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_169658 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446594505768400887 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_169658.witness, PEqualNP.Outside.L_meta_169658.basis, by decide, by decide +kernel⟩
