import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146220_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146220_aux

theorem PEqualNP.Outside.L_meta_146220 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1081145316826218495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_146220_aux.C0, PEqualNP.Outside.L_meta_146220_aux.fan, by decide, by decide +kernel⟩
