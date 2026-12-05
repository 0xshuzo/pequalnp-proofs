import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159371_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159371_aux

theorem PEqualNP.Outside.L_meta_159371 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57702370225684479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159371_aux.witness, PEqualNP.Outside.L_meta_159371_aux.basis, by decide, ?_⟩
  decide +kernel
