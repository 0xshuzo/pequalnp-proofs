import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141836

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [6, 8]⟩], 9⟩

theorem witFan : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem witSize : wit.size ≤ 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witEval : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) =
    (187647121162240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_141836

theorem PEqualNP.Outside.L_meta_141836 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (187647121162240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨PEqualNP.Outside.L_meta_141836.wit, PEqualNP.Outside.L_meta_141836.witFan, PEqualNP.Outside.L_meta_141836.witSize, PEqualNP.Outside.L_meta_141836.witEval⟩
