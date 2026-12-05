import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154825_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [10, 8]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154825_aux

theorem PEqualNP.Outside.L_meta_154825 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818626243063534 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_154825_aux.C0, PEqualNP.Outside.L_meta_154825_aux.fan, by decide, by decide +kernel⟩
