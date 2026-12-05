import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151176_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [5]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151176_aux

theorem PEqualNP.Outside.L_meta_151176 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18393901841231380479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_151176_aux.C0, PEqualNP.Outside.L_meta_151176_aux.fan, by decide, by decide +kernel⟩
