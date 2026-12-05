import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159247_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 8]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159247_aux

theorem PEqualNP.Outside.L_meta_159247 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17655798293751791360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159247_aux.witness, PEqualNP.Outside.L_meta_159247_aux.basis, by decide, ?_⟩
  decide +kernel
