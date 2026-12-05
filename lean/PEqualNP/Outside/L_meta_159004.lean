import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159004_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159004_aux

theorem PEqualNP.Outside.L_meta_159004 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4933487195848131703 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_159004_aux.witness, PEqualNP.Outside.L_meta_159004_aux.basis, by decide, ?_⟩
  decide +kernel
