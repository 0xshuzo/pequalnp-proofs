import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166663_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [10, 8]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166663_aux

theorem PEqualNP.Outside.L_meta_166663 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17217167573065312938 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_166663_aux.C0, PEqualNP.Outside.L_meta_166663_aux.fan, by decide, by decide +kernel⟩
