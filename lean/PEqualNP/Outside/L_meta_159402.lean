import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159402_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159402_aux

theorem PEqualNP.Outside.L_meta_159402 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1688845566345215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_159402_aux.witness, PEqualNP.Outside.L_meta_159402_aux.basis, by decide, ?_⟩
  decide +kernel
