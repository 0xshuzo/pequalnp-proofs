import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168630_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [10, 3]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168630_aux

theorem PEqualNP.Outside.L_meta_168630 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374910783264915456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_168630_aux.witness, PEqualNP.Outside.L_meta_168630_aux.basis, by decide, ?_⟩
  decide +kernel
