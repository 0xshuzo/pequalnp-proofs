import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139857_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [8, 1]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139857_aux

theorem PEqualNP.Outside.L_meta_139857 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699973779589745732 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_139857_aux.witness, PEqualNP.Outside.L_meta_139857_aux.basis, by decide, ?_⟩
  decide +kernel
