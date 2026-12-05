import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168556_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.not, [6]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [2, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168556_aux

theorem PEqualNP.Outside.L_meta_168556 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3512861314567434240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_168556_aux.C0, PEqualNP.Outside.L_meta_168556_aux.fan, by decide, by decide +kernel⟩
