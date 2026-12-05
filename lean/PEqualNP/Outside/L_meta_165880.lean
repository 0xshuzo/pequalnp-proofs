import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165880_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.or, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165880_aux

theorem PEqualNP.Outside.L_meta_165880 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16561141252095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_165880_aux.witness, PEqualNP.Outside.L_meta_165880_aux.basis, by decide, ?_⟩
  decide +kernel
