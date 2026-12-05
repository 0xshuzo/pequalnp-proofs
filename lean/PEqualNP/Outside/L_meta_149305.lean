import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149305_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [0, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149305_aux

theorem PEqualNP.Outside.L_meta_149305 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297922913975861179 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_149305_aux.witness, PEqualNP.Outside.L_meta_149305_aux.basis, by decide, ?_⟩
  decide +kernel
