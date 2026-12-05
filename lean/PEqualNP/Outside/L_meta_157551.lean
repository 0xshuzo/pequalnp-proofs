import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157551_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [9, 0]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157551_aux

theorem PEqualNP.Outside.L_meta_157551 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374685378728340138 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_157551_aux.witness, PEqualNP.Outside.L_meta_157551_aux.basis, by decide, ?_⟩
  decide +kernel
