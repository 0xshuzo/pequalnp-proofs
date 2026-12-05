import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148766_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [7]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [11, 3]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148766_aux

theorem PEqualNP.Outside.L_meta_148766 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8574909769884696320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_148766_aux.C0, PEqualNP.Outside.L_meta_148766_aux.fan, by decide, by decide +kernel⟩
