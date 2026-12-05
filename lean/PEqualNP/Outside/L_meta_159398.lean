import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159398_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159398_aux

theorem PEqualNP.Outside.L_meta_159398 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6076481798577061888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_159398_aux.witness, PEqualNP.Outside.L_meta_159398_aux.basis, by decide, ?_⟩
  decide +kernel
