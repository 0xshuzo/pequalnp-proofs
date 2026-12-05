import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158722_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158722_aux

theorem PEqualNP.Outside.L_meta_158722 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3692726566002045747 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_158722_aux.C0, PEqualNP.Outside.L_meta_158722_aux.fan, by decide, by decide +kernel⟩
