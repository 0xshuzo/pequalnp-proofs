import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151947

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [2, 0]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [9, 6]⟩], 11⟩

theorem witFan : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem witSize : wit.size ≤ 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witEval : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) =
    (11574430965512053667 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_151947

theorem PEqualNP.Outside.L_meta_151947 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574430965512053667 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_151947.wit, PEqualNP.Outside.L_meta_151947.witFan, PEqualNP.Outside.L_meta_151947.witSize, PEqualNP.Outside.L_meta_151947.witEval⟩
