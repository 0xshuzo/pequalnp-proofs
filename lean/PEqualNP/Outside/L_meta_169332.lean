import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169332_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [6, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169332_aux

theorem PEqualNP.Outside.L_meta_169332 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757431766189665792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_169332_aux.C0, PEqualNP.Outside.L_meta_169332_aux.fan, by decide, by decide +kernel⟩
