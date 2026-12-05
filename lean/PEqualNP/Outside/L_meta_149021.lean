import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149021_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149021_aux

theorem PEqualNP.Outside.L_meta_149021 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (30719 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149021_aux.witness, PEqualNP.Outside.L_meta_149021_aux.basis, by decide, ?_⟩
  decide +kernel
