import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158219_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [7, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158219_aux

theorem PEqualNP.Outside.L_meta_158219 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085086035472281840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_158219_aux.C0, PEqualNP.Outside.L_meta_158219_aux.fan, by decide, by decide +kernel⟩
