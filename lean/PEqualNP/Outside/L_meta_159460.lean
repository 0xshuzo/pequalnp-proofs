import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159460_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159460_aux

theorem PEqualNP.Outside.L_meta_159460 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17348147020308742092 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_159460_aux.witness, PEqualNP.Outside.L_meta_159460_aux.basis, by decide, ?_⟩
  decide +kernel
