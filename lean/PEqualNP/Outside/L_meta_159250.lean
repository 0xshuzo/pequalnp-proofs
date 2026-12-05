import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159250_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.and, [9, 3]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159250_aux

theorem PEqualNP.Outside.L_meta_159250 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249931726083620864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_159250_aux.witness, PEqualNP.Outside.L_meta_159250_aux.basis, by decide, ?_⟩
  decide +kernel
