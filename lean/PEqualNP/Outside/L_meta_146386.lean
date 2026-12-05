import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146386

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [2, 3]⟩, ⟨.not, [1]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [7, 8]⟩,
    ⟨.or, [5, 9]⟩, ⟨.or, [6, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146386

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146386 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073494851632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_146386.witness, PEqualNP.Outside.L_meta_146386.basis, by decide, by decide +kernel⟩
