import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165073_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [11, 7]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165073_aux

theorem PEqualNP.Outside.L_meta_165073 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987158556329495552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_165073_aux.witness, PEqualNP.Outside.L_meta_165073_aux.basis, by decide, ?_⟩
  decide +kernel
