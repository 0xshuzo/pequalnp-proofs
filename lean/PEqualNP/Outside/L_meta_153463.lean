import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153463_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [10, 1]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153463_aux

theorem PEqualNP.Outside.L_meta_153463 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (578725797796249600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_153463_aux.C0, PEqualNP.Outside.L_meta_153463_aux.fan, by decide, by decide +kernel⟩
