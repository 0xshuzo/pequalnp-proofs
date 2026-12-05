import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153967_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.not, [3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [1]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153967_aux

theorem PEqualNP.Outside.L_meta_153967 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17870270075592766451 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_153967_aux.C0, PEqualNP.Outside.L_meta_153967_aux.fan, by decide, by decide +kernel⟩
