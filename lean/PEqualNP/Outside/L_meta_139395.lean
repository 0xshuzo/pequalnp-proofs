import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139395_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [9, 4]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139395_aux

theorem PEqualNP.Outside.L_meta_139395 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2449958197289549824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_139395_aux.witness, PEqualNP.Outside.L_meta_139395_aux.basis, by decide, ?_⟩
  decide +kernel
