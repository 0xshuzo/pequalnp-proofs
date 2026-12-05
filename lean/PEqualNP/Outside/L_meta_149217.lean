import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149217_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [1, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149217_aux

theorem PEqualNP.Outside.L_meta_149217 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (292062232644 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149217_aux.witness, PEqualNP.Outside.L_meta_149217_aux.basis, by decide, ?_⟩
  decide +kernel
