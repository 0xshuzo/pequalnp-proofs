import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165082_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.or, [7, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165082_aux

theorem PEqualNP.Outside.L_meta_165082 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17942340913447567359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_165082_aux.witness, PEqualNP.Outside.L_meta_165082_aux.basis, by decide, ?_⟩
  decide +kernel
