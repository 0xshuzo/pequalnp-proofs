import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158487_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158487_aux

theorem PEqualNP.Outside.L_meta_158487 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8970181431921507452 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_158487_aux.witness, PEqualNP.Outside.L_meta_158487_aux.basis, by decide, ?_⟩
  decide +kernel
