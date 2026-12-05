import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149224_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [9, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149224_aux

theorem PEqualNP.Outside.L_meta_149224 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459584640634065169 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_149224_aux.witness, PEqualNP.Outside.L_meta_149224_aux.basis, by decide, ?_⟩
  decide +kernel
