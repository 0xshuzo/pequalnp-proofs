import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150744_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 3]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150744_aux

theorem PEqualNP.Outside.L_meta_150744 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (504410855098552064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_150744_aux.C0, PEqualNP.Outside.L_meta_150744_aux.fan, by decide, by decide +kernel⟩
