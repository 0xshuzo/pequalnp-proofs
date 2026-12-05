import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158195_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [10]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158195_aux

theorem PEqualNP.Outside.L_meta_158195 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17506092235009032192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158195_aux.C0, PEqualNP.Outside.L_meta_158195_aux.fan, by decide, by decide +kernel⟩
