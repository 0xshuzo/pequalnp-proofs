import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149333_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [4, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149333_aux

theorem PEqualNP.Outside.L_meta_149333 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148820867678142464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149333_aux.witness, PEqualNP.Outside.L_meta_149333_aux.basis, by decide, ?_⟩
  decide +kernel
