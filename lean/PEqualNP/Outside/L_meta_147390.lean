import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147390_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.and, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147390_aux

theorem PEqualNP.Outside.L_meta_147390 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2694902000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147390_aux.witness, PEqualNP.Outside.L_meta_147390_aux.basis, by decide, ?_⟩
  decide +kernel
