import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155780_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155780_aux

theorem PEqualNP.Outside.L_meta_155780 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073441177651 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_155780_aux.witness, PEqualNP.Outside.L_meta_155780_aux.basis, by decide, ?_⟩
  decide +kernel
