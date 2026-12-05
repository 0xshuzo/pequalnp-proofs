import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150966_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.not, [5]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [6, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150966_aux

theorem PEqualNP.Outside.L_meta_150966 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1084241610541895436 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_150966_aux.C0, PEqualNP.Outside.L_meta_150966_aux.fan, by decide, by decide +kernel⟩
