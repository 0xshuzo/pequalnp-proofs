import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158448_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [12, 10]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158448_aux

theorem PEqualNP.Outside.L_meta_158448 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746994889838034943 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_158448_aux.witness, PEqualNP.Outside.L_meta_158448_aux.basis, by decide, ?_⟩
  decide +kernel
