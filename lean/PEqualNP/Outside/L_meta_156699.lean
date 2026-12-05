import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156699

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [0]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [1, 3]⟩, ⟨.not, [8]⟩,
    ⟨.or, [5, 9]⟩, ⟨.or, [7, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156699

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156699 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070764318835 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_156699.witness, PEqualNP.Outside.L_meta_156699.basis, by decide, by decide +kernel⟩
