import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158430_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158430_aux

theorem PEqualNP.Outside.L_meta_158430 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13834987682243018752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158430_aux.witness, PEqualNP.Outside.L_meta_158430_aux.basis, by decide, ?_⟩
  decide +kernel
