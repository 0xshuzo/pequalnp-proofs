import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151741_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.and, [1, 0]⟩, ⟨.not, [3]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151741_aux

theorem PEqualNP.Outside.L_meta_151741 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9866974245667375308 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_151741_aux.C0, PEqualNP.Outside.L_meta_151741_aux.fan, by decide, by decide +kernel⟩
