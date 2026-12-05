import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149082_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149082_aux

theorem PEqualNP.Outside.L_meta_149082 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18428994386663633088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_149082_aux.witness, PEqualNP.Outside.L_meta_149082_aux.basis, by decide, ?_⟩
  decide +kernel
