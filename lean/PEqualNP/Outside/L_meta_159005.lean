import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159005_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [2]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.and, [11, 8]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159005_aux

theorem PEqualNP.Outside.L_meta_159005 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (796867818372927247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159005_aux.witness, PEqualNP.Outside.L_meta_159005_aux.basis, by decide, ?_⟩
  decide +kernel
