import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159387_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159387_aux

theorem PEqualNP.Outside.L_meta_159387 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (949992542134275375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159387_aux.witness, PEqualNP.Outside.L_meta_159387_aux.basis, by decide, ?_⟩
  decide +kernel
