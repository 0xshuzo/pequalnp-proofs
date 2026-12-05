import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170423_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [10, 7]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170423_aux

theorem PEqualNP.Outside.L_meta_170423 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (730150011135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_170423_aux.C0, PEqualNP.Outside.L_meta_170423_aux.fan, by decide, by decide +kernel⟩
