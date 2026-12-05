import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165718_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.not, [0]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [9, 4]⟩, ⟨.not, [1]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165718_aux

theorem PEqualNP.Outside.L_meta_165718 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8607279607830491955 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165718_aux.C0, PEqualNP.Outside.L_meta_165718_aux.fan, by decide, by decide +kernel⟩
