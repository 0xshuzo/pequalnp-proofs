import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154276_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154276_aux

theorem PEqualNP.Outside.L_meta_154276 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18392436170744074047 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_154276_aux.witness, PEqualNP.Outside.L_meta_154276_aux.basis, by decide, ?_⟩
  decide +kernel
