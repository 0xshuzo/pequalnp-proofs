import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166590_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [6, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166590_aux

theorem PEqualNP.Outside.L_meta_166590 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1098613601401368816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_166590_aux.C0, PEqualNP.Outside.L_meta_166590_aux.fan, by decide, by decide +kernel⟩
