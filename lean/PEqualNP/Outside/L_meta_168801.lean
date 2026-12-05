import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168801_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168801_aux

theorem PEqualNP.Outside.L_meta_168801 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18062425181588725760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_168801_aux.witness, PEqualNP.Outside.L_meta_168801_aux.basis, by decide, ?_⟩
  decide +kernel
