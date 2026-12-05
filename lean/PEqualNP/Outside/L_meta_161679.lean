import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_161679_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 7]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_161679_aux

theorem PEqualNP.Outside.L_meta_161679 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395474574999615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_161679_aux.witness, PEqualNP.Outside.L_meta_161679_aux.basis, by decide, ?_⟩
  decide +kernel
