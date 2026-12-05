import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158588_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [5, 9]⟩, ⟨.not, [11]⟩, ⟨.or, [10, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158588_aux

theorem PEqualNP.Outside.L_meta_158588 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835269162588389375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_158588_aux.C0, PEqualNP.Outside.L_meta_158588_aux.fan, by decide, by decide +kernel⟩
