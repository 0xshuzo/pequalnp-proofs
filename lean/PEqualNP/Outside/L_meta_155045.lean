import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155045_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.not, [3]⟩, ⟨.not, [2]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [7, 10]⟩, ⟨.and, [6, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155045_aux

theorem PEqualNP.Outside.L_meta_155045 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14355223812440064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_155045_aux.C0, PEqualNP.Outside.L_meta_155045_aux.fan, by decide, by decide +kernel⟩
