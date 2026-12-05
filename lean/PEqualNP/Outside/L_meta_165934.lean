import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165934_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165934_aux

theorem PEqualNP.Outside.L_meta_165934 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6151729441003623765 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_165934_aux.witness, PEqualNP.Outside.L_meta_165934_aux.basis, by decide, ?_⟩
  decide +kernel
