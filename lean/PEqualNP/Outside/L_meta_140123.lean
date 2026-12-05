import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140123_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140123_aux

theorem PEqualNP.Outside.L_meta_140123 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (65865144565628928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_140123_aux.witness, PEqualNP.Outside.L_meta_140123_aux.basis, by decide, ?_⟩
  decide +kernel
