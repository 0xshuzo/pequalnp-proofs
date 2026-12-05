import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159489_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.or, [10, 8]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159489_aux

theorem PEqualNP.Outside.L_meta_159489 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442516430024932090 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159489_aux.witness, PEqualNP.Outside.L_meta_159489_aux.basis, by decide, ?_⟩
  decide +kernel
