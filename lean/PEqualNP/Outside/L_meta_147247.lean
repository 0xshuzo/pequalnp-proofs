import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147247_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.not, [3]⟩, ⟨.not, [1]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [11, 4]⟩, ⟨.or, [10, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147247_aux

theorem PEqualNP.Outside.L_meta_147247 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17293879743438926847 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9) := by
  exact ⟨PEqualNP.Outside.L_meta_147247_aux.C0, PEqualNP.Outside.L_meta_147247_aux.fan, by decide, by decide +kernel⟩
