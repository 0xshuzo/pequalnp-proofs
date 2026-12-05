import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140185_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [3, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140185_aux

theorem PEqualNP.Outside.L_meta_140185 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15924971275877897472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140185_aux.witness, PEqualNP.Outside.L_meta_140185_aux.basis, by decide, ?_⟩
  decide +kernel
