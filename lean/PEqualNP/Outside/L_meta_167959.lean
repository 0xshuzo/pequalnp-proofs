import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167959_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167959_aux

theorem PEqualNP.Outside.L_meta_167959 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23926468527862783 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_167959_aux.witness, PEqualNP.Outside.L_meta_167959_aux.basis, by decide, ?_⟩
  decide +kernel
