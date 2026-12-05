import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146963_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [12, 11]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146963_aux

theorem PEqualNP.Outside.L_meta_146963 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321567838521131178 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_146963_aux.C0, PEqualNP.Outside.L_meta_146963_aux.fan, by decide, by decide +kernel⟩
