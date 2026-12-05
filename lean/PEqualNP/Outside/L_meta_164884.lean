import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164884_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wCirc : Circuit :=
  ⟨[⟨GateOp.and, [0, 4]⟩, ⟨GateOp.not, [5]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [5, 8]⟩, ⟨GateOp.and, [3, 1]⟩, ⟨GateOp.or, [10, 9]⟩, ⟨GateOp.not, [11]⟩], 12⟩

theorem wCirc_computes : ∀ x : Fin 6 → Bool,
    wCirc.eval (List.ofFn x) = (1248961642847220735 : ℕ).testBit (tableIndex x) := by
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

end PEqualNP.Outside.L_meta_164884_aux

theorem PEqualNP.Outside.L_meta_164884 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1248961642847220735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_164884_aux.wCirc, PEqualNP.Outside.L_meta_164884_aux.wCirc_fanIn, PEqualNP.Outside.L_meta_164884_aux.wCirc_size, ?_⟩
  intro x
  exact PEqualNP.Outside.L_meta_164884_aux.wCirc_computes x
