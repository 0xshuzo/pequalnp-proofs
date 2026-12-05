import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155542_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [1]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155542_aux

theorem PEqualNP.Outside.L_meta_155542 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557377906082250752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_155542_aux.C0, PEqualNP.Outside.L_meta_155542_aux.fan, by decide, by decide +kernel⟩
