import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166852_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 3]⟩,
    ⟨.or, [11, 1]⟩,
    ⟨.and, [12, 10]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166852_aux

theorem PEqualNP.Outside.L_meta_166852 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (219553831959921420 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_166852_aux.witness, PEqualNP.Outside.L_meta_166852_aux.basis, by decide, ?_⟩
  decide +kernel
