import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159117_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [11, 2]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159117_aux

theorem PEqualNP.Outside.L_meta_159117 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17726157073621709040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159117_aux.witness, PEqualNP.Outside.L_meta_159117_aux.basis, by decide, ?_⟩
  decide +kernel
