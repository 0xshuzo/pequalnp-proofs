import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158631_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158631_aux

theorem PEqualNP.Outside.L_meta_158631 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (211655988346880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158631_aux.witness, PEqualNP.Outside.L_meta_158631_aux.basis, by decide, ?_⟩
  decide +kernel
