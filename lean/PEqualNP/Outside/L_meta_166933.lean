import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166933_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166933_aux

theorem PEqualNP.Outside.L_meta_166933 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216874351353044992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_166933_aux.witness, PEqualNP.Outside.L_meta_166933_aux.basis, by decide, ?_⟩
  decide +kernel
