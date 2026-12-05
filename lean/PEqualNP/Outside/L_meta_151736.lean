import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151736_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151736_aux

theorem PEqualNP.Outside.L_meta_151736 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757381734974619648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_151736_aux.C0, PEqualNP.Outside.L_meta_151736_aux.fan, by decide, by decide +kernel⟩
