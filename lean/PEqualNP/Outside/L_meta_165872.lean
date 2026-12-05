import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165872_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.or, [10, 3]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165872_aux

theorem PEqualNP.Outside.L_meta_165872 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18406492056822284032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_165872_aux.witness, PEqualNP.Outside.L_meta_165872_aux.basis, by decide, ?_⟩
  decide +kernel
