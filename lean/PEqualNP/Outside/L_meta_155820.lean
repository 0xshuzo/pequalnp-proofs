import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155820_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩, ⟨.not, [2]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [6, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155820_aux

theorem PEqualNP.Outside.L_meta_155820 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388630852927471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_155820_aux.witness, PEqualNP.Outside.L_meta_155820_aux.basis, by decide, ?_⟩
  decide +kernel
