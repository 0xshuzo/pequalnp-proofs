import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142529

def C0 : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [1]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [8]⟩], 9⟩

theorem fit : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142529

theorem PEqualNP.Outside.L_meta_142529 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3486502863 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_142529.C0, PEqualNP.Outside.L_meta_142529.fit, by decide, by decide +kernel⟩
