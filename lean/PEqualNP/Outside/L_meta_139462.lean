import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139462_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.and, [6, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139462_aux

theorem PEqualNP.Outside.L_meta_139462 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459528493099253794 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_139462_aux.witness, PEqualNP.Outside.L_meta_139462_aux.basis, by decide, ?_⟩
  decide +kernel
