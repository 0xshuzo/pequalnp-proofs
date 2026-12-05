import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155782_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [7, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155782_aux

theorem PEqualNP.Outside.L_meta_155782 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14612502982425184778 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_155782_aux.C0, PEqualNP.Outside.L_meta_155782_aux.fan, by decide, by decide +kernel⟩
