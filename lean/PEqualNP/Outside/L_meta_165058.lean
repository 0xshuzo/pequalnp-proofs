import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165058_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165058_aux

theorem PEqualNP.Outside.L_meta_165058 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249790990742672895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_165058_aux.witness, PEqualNP.Outside.L_meta_165058_aux.basis, by decide, ?_⟩
  decide +kernel
