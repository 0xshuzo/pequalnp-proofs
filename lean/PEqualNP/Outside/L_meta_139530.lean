import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139530_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [8, 2]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139530_aux

theorem PEqualNP.Outside.L_meta_139530 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15055763287015739632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_139530_aux.witness, PEqualNP.Outside.L_meta_139530_aux.basis, by decide, ?_⟩
  decide +kernel
