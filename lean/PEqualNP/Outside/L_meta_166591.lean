import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166591_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [0]⟩, ⟨.or, [2, 8]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166591_aux

theorem PEqualNP.Outside.L_meta_166591 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3544884818459620853 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_166591_aux.C0, PEqualNP.Outside.L_meta_166591_aux.fan, by decide, by decide +kernel⟩
