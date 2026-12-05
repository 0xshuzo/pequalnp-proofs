import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146535_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.not, [3]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [7, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146535_aux

theorem PEqualNP.Outside.L_meta_146535 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4683533602539913471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146535_aux.C0, PEqualNP.Outside.L_meta_146535_aux.fan, by decide, by decide +kernel⟩
