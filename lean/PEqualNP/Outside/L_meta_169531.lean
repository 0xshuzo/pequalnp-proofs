import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169531_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [1]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169531_aux

theorem PEqualNP.Outside.L_meta_169531 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3692727394071740415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_169531_aux.C0, PEqualNP.Outside.L_meta_169531_aux.fan, by decide, by decide +kernel⟩
