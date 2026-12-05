import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140317_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140317_aux

theorem PEqualNP.Outside.L_meta_140317 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3674993371885220608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_140317_aux.witness, PEqualNP.Outside.L_meta_140317_aux.basis, by decide, ?_⟩
  decide +kernel
