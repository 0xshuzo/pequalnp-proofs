import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150106_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [4, 1]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150106_aux

theorem PEqualNP.Outside.L_meta_150106 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6076570103104688208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_150106_aux.C0, PEqualNP.Outside.L_meta_150106_aux.fan, by decide, by decide +kernel⟩
