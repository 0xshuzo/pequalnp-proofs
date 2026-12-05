import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166999_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166999_aux

theorem PEqualNP.Outside.L_meta_166999 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472556784205496319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_166999_aux.witness, PEqualNP.Outside.L_meta_166999_aux.basis, by decide, ?_⟩
  decide +kernel
