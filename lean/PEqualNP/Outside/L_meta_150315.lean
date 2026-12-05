import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150315_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.or, [4, 1]⟩, ⟨.not, [2]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150315_aux

theorem PEqualNP.Outside.L_meta_150315 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1407392063750148 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_150315_aux.C0, PEqualNP.Outside.L_meta_150315_aux.fan, by decide, by decide +kernel⟩
