import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152223_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152223_aux

theorem PEqualNP.Outside.L_meta_152223 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8138004530700746752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_152223_aux.witness, PEqualNP.Outside.L_meta_152223_aux.basis, by decide, ?_⟩
  decide +kernel
