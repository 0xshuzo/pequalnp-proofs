import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142553

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [1, 4]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [7, 8]⟩], 9⟩

theorem witFan : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem witSize : wit.size ≤ 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witEval : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) =
    (18432387754677239808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_142553

theorem PEqualNP.Outside.L_meta_142553 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432387754677239808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨PEqualNP.Outside.L_meta_142553.wit, PEqualNP.Outside.L_meta_142553.witFan, PEqualNP.Outside.L_meta_142553.witSize, PEqualNP.Outside.L_meta_142553.witEval⟩
