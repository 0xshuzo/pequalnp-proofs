import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144683

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.not, [8]⟩], 9⟩

theorem witFan : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem witSize : wit.size ≤ 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witEval : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) =
    (1248923529866728789 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_144683

theorem PEqualNP.Outside.L_meta_144683 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1248923529866728789 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨PEqualNP.Outside.L_meta_144683.wit, PEqualNP.Outside.L_meta_144683.witFan, PEqualNP.Outside.L_meta_144683.witSize, PEqualNP.Outside.L_meta_144683.witEval⟩
