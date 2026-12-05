import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159444_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [10, 5]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159444_aux

theorem PEqualNP.Outside.L_meta_159444 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073624664624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159444_aux.witness, PEqualNP.Outside.L_meta_159444_aux.basis, by decide, ?_⟩
  decide +kernel
