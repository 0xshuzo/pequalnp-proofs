import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153744_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153744_aux

theorem PEqualNP.Outside.L_meta_153744 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442240478376165375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_153744_aux.C0, PEqualNP.Outside.L_meta_153744_aux.fan, by decide, by decide +kernel⟩
