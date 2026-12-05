import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153589_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.not, [5]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [11, 8]⟩, ⟨.not, [12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153589_aux

theorem PEqualNP.Outside.L_meta_153589 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152657617646456831 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_153589_aux.C0, PEqualNP.Outside.L_meta_153589_aux.fan, by decide, by decide +kernel⟩
