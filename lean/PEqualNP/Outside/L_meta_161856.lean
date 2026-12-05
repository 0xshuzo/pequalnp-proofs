import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_161856_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_161856_aux

theorem PEqualNP.Outside.L_meta_161856 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18428448204518260736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_161856_aux.C0, PEqualNP.Outside.L_meta_161856_aux.fan, by decide, by decide +kernel⟩
