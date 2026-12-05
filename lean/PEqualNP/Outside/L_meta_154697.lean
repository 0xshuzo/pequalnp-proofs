import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154697_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.and, [1, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [10, 8]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154697_aux

theorem PEqualNP.Outside.L_meta_154697 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8574928457304113152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_154697_aux.C0, PEqualNP.Outside.L_meta_154697_aux.fan, by decide, by decide +kernel⟩
