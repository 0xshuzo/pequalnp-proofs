import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157735_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 0]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157735_aux

theorem PEqualNP.Outside.L_meta_157735 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2461817710676943530 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_157735_aux.witness, PEqualNP.Outside.L_meta_157735_aux.basis, by decide, ?_⟩
  decide +kernel
