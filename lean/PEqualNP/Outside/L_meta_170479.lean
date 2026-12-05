import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170479_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wCirc : Circuit :=
  ⟨[⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.and, [7, 3]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.and, [2, 9]⟩, ⟨GateOp.and, [10, 8]⟩, ⟨GateOp.and, [4, 10]⟩, ⟨GateOp.or, [11, 12]⟩], 13⟩

theorem wCirc_computes : ∀ x : Fin 6 → Bool,
    wCirc.eval (List.ofFn x) = (67553995231592448 : ℕ).testBit (tableIndex x) := by
  intro x
  decide +kernel +revert

theorem wCirc_fanIn : FanInTwo wCirc := by
  intro g hg
  simp only [wCirc, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨?_, by simp⟩; simp
  · refine ⟨?_, by simp⟩; simp
  · refine ⟨?_, by simp⟩; simp
  · refine ⟨?_, by simp⟩; simp
  · refine ⟨?_, by simp⟩; simp
  · refine ⟨?_, by simp⟩; simp
  · refine ⟨?_, by simp⟩; simp
  · refine ⟨?_, by simp⟩; simp

theorem wCirc_size : wCirc.size ≤ 8 := by
  simp [wCirc, Circuit.size]

end PEqualNP.Outside.L_meta_170479_aux

theorem PEqualNP.Outside.L_meta_170479 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67553995231592448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_170479_aux.wCirc, PEqualNP.Outside.L_meta_170479_aux.wCirc_fanIn, PEqualNP.Outside.L_meta_170479_aux.wCirc_size, ?_⟩
  intro x
  exact PEqualNP.Outside.L_meta_170479_aux.wCirc_computes x
