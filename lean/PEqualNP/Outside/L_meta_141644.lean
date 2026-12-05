import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141644_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [2, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141644_aux

theorem PEqualNP.Outside.L_meta_141644 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (88308569927920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_141644_aux.witness, PEqualNP.Outside.L_meta_141644_aux.basis, by decide, ?_⟩
  decide +kernel
