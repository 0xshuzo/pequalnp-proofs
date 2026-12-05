import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147653_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wCirc : Circuit :=
  ⟨[⟨GateOp.not, [1]⟩, ⟨GateOp.and, [6, 5]⟩, ⟨GateOp.or, [2, 7]⟩,
    ⟨GateOp.and, [5, 8]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.or, [10, 9]⟩], 11⟩

theorem wCirc_computes : ∀ x : Fin 6 → Bool,
    wCirc.eval (List.ofFn x) = (17868022688276370773 : ℕ).testBit (tableIndex x) := by
  intro x
  decide +kernel +revert

theorem wCirc_fanIn : FanInTwo wCirc := by
  intro g hg
  simp only [wCirc, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨?_, by simp⟩; simp
  · refine ⟨?_, by simp⟩; simp
  · refine ⟨?_, by simp⟩; simp
  · refine ⟨?_, by simp⟩; simp
  · refine ⟨?_, by simp⟩; simp
  · refine ⟨?_, by simp⟩; simp

theorem wCirc_size : wCirc.size ≤ 6 := by
  simp [wCirc, Circuit.size]

end PEqualNP.Outside.L_meta_147653_aux

theorem PEqualNP.Outside.L_meta_147653 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17868022688276370773 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_147653_aux.wCirc,
    PEqualNP.Outside.L_meta_147653_aux.wCirc_fanIn,
    PEqualNP.Outside.L_meta_147653_aux.wCirc_size, ?_⟩
  intro x
  exact PEqualNP.Outside.L_meta_147653_aux.wCirc_computes x
