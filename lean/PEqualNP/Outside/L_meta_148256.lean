import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148256_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148256_aux

theorem PEqualNP.Outside.L_meta_148256 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17723165736256685124 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148256_aux.witness, PEqualNP.Outside.L_meta_148256_aux.basis, by decide, ?_⟩
  decide +kernel
