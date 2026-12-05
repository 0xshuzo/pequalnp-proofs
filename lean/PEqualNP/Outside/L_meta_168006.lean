import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168006_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.and, [10, 8]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168006_aux

theorem PEqualNP.Outside.L_meta_168006 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578572587225579520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_168006_aux.witness, PEqualNP.Outside.L_meta_168006_aux.basis, by decide, ?_⟩
  decide +kernel
