import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158084_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.not, [3]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [10, 5]⟩, ⟨.or, [11, 9]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158084_aux

theorem PEqualNP.Outside.L_meta_158084 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13898320518381043872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158084_aux.C0, PEqualNP.Outside.L_meta_158084_aux.fan, by decide, by decide +kernel⟩
