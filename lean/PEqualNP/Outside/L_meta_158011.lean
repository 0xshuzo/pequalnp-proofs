import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158011_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [4, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158011_aux

theorem PEqualNP.Outside.L_meta_158011 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17652984643495657472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_158011_aux.C0, PEqualNP.Outside.L_meta_158011_aux.fan, by decide, by decide +kernel⟩
