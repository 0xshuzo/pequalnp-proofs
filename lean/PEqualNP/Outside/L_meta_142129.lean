import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142129_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142129_aux

theorem PEqualNP.Outside.L_meta_142129 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787213827130347600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_142129_aux.witness, PEqualNP.Outside.L_meta_142129_aux.basis, by decide, ?_⟩
  decide +kernel
