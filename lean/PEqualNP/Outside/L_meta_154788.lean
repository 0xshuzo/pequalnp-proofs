import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154788_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.not, [3]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 0]⟩, ⟨.not, [1]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154788_aux

theorem PEqualNP.Outside.L_meta_154788 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2464350951099802146 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_154788_aux.C0, PEqualNP.Outside.L_meta_154788_aux.fan, by decide, by decide +kernel⟩
