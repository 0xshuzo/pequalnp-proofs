import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158982_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [9, 4]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158982_aux

theorem PEqualNP.Outside.L_meta_158982 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838113390285750272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_158982_aux.witness, PEqualNP.Outside.L_meta_158982_aux.basis, by decide, ?_⟩
  decide +kernel
