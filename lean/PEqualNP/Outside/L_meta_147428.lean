import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147428_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 1]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147428_aux

theorem PEqualNP.Outside.L_meta_147428 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16131893865241116671 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147428_aux.witness, PEqualNP.Outside.L_meta_147428_aux.basis, by decide, ?_⟩
  decide +kernel
