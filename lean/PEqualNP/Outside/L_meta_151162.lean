import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151162_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [1]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [5]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [8, 9]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151162_aux

theorem PEqualNP.Outside.L_meta_151162 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3674937300229292031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_151162_aux.witness, PEqualNP.Outside.L_meta_151162_aux.basis, by decide, ?_⟩
  decide +kernel
