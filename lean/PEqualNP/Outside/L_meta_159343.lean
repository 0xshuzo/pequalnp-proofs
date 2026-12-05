import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159343_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159343_aux

theorem PEqualNP.Outside.L_meta_159343 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398892594374657092 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_159343_aux.witness, PEqualNP.Outside.L_meta_159343_aux.basis, by decide, ?_⟩
  decide +kernel
