import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165597_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [10, 8]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165597_aux

theorem PEqualNP.Outside.L_meta_165597 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361564214676725920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_165597_aux.witness, PEqualNP.Outside.L_meta_165597_aux.basis, by decide, ?_⟩
  decide +kernel
