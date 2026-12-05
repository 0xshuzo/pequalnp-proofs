import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151977_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 8]⟩, ⟨.not, [3]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [6, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151977_aux

theorem PEqualNP.Outside.L_meta_151977 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57420896067661824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_151977_aux.C0, PEqualNP.Outside.L_meta_151977_aux.fan, by decide, by decide +kernel⟩
