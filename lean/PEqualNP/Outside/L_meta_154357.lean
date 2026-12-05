import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154357_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [1]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154357_aux

theorem PEqualNP.Outside.L_meta_154357 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608480550551254899 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_154357_aux.C0, PEqualNP.Outside.L_meta_154357_aux.fan, by decide, by decide +kernel⟩
