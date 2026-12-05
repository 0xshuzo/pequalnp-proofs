import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139662_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 1]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [9, 2]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139662_aux

theorem PEqualNP.Outside.L_meta_139662 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16204128072107073696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_139662_aux.witness, PEqualNP.Outside.L_meta_139662_aux.basis, by decide, ?_⟩
  decide +kernel
