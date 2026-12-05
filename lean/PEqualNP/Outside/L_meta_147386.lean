import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147386_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.or, [3, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147386_aux

theorem PEqualNP.Outside.L_meta_147386 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18413247456264323071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147386_aux.witness, PEqualNP.Outside.L_meta_147386_aux.basis, by decide, ?_⟩
  decide +kernel
