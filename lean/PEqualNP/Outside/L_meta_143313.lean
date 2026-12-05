import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143313

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [9, 1]⟩], 10⟩

theorem witFan : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem witSize : wit.size ≤ 5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witEval : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) =
    (15982374357897628876 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_143313

theorem PEqualNP.Outside.L_meta_143313 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15982374357897628876 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_143313.wit, PEqualNP.Outside.L_meta_143313.witFan, PEqualNP.Outside.L_meta_143313.witSize, PEqualNP.Outside.L_meta_143313.witEval⟩
