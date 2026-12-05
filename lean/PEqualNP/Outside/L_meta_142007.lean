import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142007_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 2]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142007_aux

theorem PEqualNP.Outside.L_meta_142007 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336677350768640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_142007_aux.witness, PEqualNP.Outside.L_meta_142007_aux.basis, by decide, ?_⟩
  decide +kernel
