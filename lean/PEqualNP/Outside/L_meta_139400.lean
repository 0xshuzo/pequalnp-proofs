import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139400_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139400_aux

theorem PEqualNP.Outside.L_meta_139400 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374386093937061580 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_139400_aux.witness, PEqualNP.Outside.L_meta_139400_aux.basis, by decide, ?_⟩
  decide +kernel
