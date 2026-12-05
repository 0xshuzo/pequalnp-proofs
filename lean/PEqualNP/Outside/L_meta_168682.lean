import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168682_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.and, [11, 3]⟩,
    ⟨.and, [12, 0]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168682_aux

theorem PEqualNP.Outside.L_meta_168682 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249828369843093504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_168682_aux.witness, PEqualNP.Outside.L_meta_168682_aux.basis, by decide, ?_⟩
  decide +kernel
