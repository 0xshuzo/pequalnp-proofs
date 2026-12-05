import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167977_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [7, 2]⟩, ⟨.not, [4]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [5]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167977_aux

theorem PEqualNP.Outside.L_meta_167977 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (32768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_167977_aux.C0, PEqualNP.Outside.L_meta_167977_aux.fan, by decide, by decide +kernel⟩
