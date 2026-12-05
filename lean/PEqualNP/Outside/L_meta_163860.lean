import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_163860

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [1]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [7, 8]⟩,
    ⟨.and, [4, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_163860

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_163860 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12943345332076412928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_163860.witness, PEqualNP.Outside.L_meta_163860.basis, by decide, by decide +kernel⟩
