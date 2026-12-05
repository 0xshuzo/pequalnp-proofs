import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150331_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [2]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150331_aux

theorem PEqualNP.Outside.L_meta_150331 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085097077833140747 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_150331_aux.C0, PEqualNP.Outside.L_meta_150331_aux.fan, by decide, by decide +kernel⟩
