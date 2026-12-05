import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158868_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wCirc : Circuit :=
  ⟨[⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [6, 4]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.and, [9, 7]⟩, ⟨GateOp.or, [10, 5]⟩, ⟨GateOp.and, [11, 8]⟩], 12⟩

theorem wCirc_computes : ∀ x : Fin 6 → Bool,
    wCirc.eval (List.ofFn x) = (18446744004990140400 : ℕ).testBit (tableIndex x) := by
  intro x
  decide +kernel +revert

theorem wCirc_fanIn : FanInTwo wCirc := by
  intro g hg
  simp only [wCirc, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨?_, by simp⟩; simp
  · refine ⟨?_, by simp⟩; simp
  · refine ⟨?_, by simp⟩; simp
  · refine ⟨?_, by simp⟩; simp
  · refine ⟨?_, by simp⟩; simp
  · refine ⟨?_, by simp⟩; simp
  · refine ⟨?_, by simp⟩; simp

theorem wCirc_size : wCirc.size ≤ 7 := by
  simp [wCirc, Circuit.size]

end PEqualNP.Outside.L_meta_158868_aux

theorem PEqualNP.Outside.L_meta_158868 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744004990140400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_158868_aux.wCirc, PEqualNP.Outside.L_meta_158868_aux.wCirc_fanIn, PEqualNP.Outside.L_meta_158868_aux.wCirc_size, ?_⟩
  intro x
  exact PEqualNP.Outside.L_meta_158868_aux.wCirc_computes x
