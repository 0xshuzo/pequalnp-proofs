import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159147_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [10, 1]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159147_aux

theorem PEqualNP.Outside.L_meta_159147 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9857478860965989580 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159147_aux.witness, PEqualNP.Outside.L_meta_159147_aux.basis, by decide, ?_⟩
  decide +kernel
