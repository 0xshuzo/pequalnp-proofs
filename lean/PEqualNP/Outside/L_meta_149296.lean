import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149296_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149296_aux

theorem PEqualNP.Outside.L_meta_149296 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374401641718676720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149296_aux.witness, PEqualNP.Outside.L_meta_149296_aux.basis, by decide, ?_⟩
  decide +kernel
