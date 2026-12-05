import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142528

def C0 : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [0, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [8]⟩], 9⟩

theorem fit : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142528

theorem PEqualNP.Outside.L_meta_142528 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281472124583935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_142528.C0, PEqualNP.Outside.L_meta_142528.fit, by decide, by decide +kernel⟩
