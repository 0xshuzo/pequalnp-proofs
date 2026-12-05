import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169533_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [11, 5]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169533_aux

theorem PEqualNP.Outside.L_meta_169533 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069420810240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_169533_aux.C0, PEqualNP.Outside.L_meta_169533_aux.fan, by decide, by decide +kernel⟩
