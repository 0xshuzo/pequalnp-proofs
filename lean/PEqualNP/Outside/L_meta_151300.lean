import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151300_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [2, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151300_aux

theorem PEqualNP.Outside.L_meta_151300 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641481390391295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_151300_aux.C0, PEqualNP.Outside.L_meta_151300_aux.fan, by decide, by decide +kernel⟩
