import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158583_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158583_aux

theorem PEqualNP.Outside.L_meta_158583 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1105070024383922005 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_158583_aux.C0, PEqualNP.Outside.L_meta_158583_aux.fan, by decide, by decide +kernel⟩
