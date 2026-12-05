import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168851_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168851_aux

theorem PEqualNP.Outside.L_meta_168851 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148837424774905855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_168851_aux.C0, PEqualNP.Outside.L_meta_168851_aux.fan, by decide, by decide +kernel⟩
