import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139722_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.not, [3]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [2, 8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139722_aux

theorem PEqualNP.Outside.L_meta_139722 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17363048877497118965 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨PEqualNP.Outside.L_meta_139722_aux.C0, PEqualNP.Outside.L_meta_139722_aux.fan, by decide, by decide +kernel⟩
