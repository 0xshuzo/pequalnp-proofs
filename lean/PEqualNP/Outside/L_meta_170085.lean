import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170085_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [7, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170085_aux

theorem PEqualNP.Outside.L_meta_170085 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14747787580330772616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_170085_aux.C0, PEqualNP.Outside.L_meta_170085_aux.fan, by decide, by decide +kernel⟩
