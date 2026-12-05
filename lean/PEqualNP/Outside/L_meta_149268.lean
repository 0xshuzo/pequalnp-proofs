import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149268_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149268_aux

theorem PEqualNP.Outside.L_meta_149268 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084767255950262272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_149268_aux.witness, PEqualNP.Outside.L_meta_149268_aux.basis, by decide, ?_⟩
  decide +kernel
