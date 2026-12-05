import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159052_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [5, 3]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [7, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159052_aux

theorem PEqualNP.Outside.L_meta_159052 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13488486699615924272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_159052_aux.C0, PEqualNP.Outside.L_meta_159052_aux.fan, by decide, by decide +kernel⟩
