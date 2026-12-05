import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149213_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.or, [4, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149213_aux

theorem PEqualNP.Outside.L_meta_149213 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446725382011857663 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149213_aux.witness, PEqualNP.Outside.L_meta_149213_aux.basis, by decide, ?_⟩
  decide +kernel
