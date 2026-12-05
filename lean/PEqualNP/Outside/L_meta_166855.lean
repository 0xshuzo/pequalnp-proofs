import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166855_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [3, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166855_aux

theorem PEqualNP.Outside.L_meta_166855 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249977907702713344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_166855_aux.C0, PEqualNP.Outside.L_meta_166855_aux.fan, by decide, by decide +kernel⟩
