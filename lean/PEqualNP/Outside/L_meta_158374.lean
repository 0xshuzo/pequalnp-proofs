import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158374_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158374_aux

theorem PEqualNP.Outside.L_meta_158374 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940309880991645696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_158374_aux.witness, PEqualNP.Outside.L_meta_158374_aux.basis, by decide, ?_⟩
  decide +kernel
