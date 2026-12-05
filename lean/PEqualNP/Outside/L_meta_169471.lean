import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169471_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [11, 0]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169471_aux

theorem PEqualNP.Outside.L_meta_169471 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909585770986797738 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_169471_aux.C0, PEqualNP.Outside.L_meta_169471_aux.fan, by decide, by decide +kernel⟩
