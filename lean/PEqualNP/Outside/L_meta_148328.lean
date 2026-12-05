import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148328_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [10, 4]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148328_aux

theorem PEqualNP.Outside.L_meta_148328 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18408182006178381824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148328_aux.C0, PEqualNP.Outside.L_meta_148328_aux.fan, by decide, by decide +kernel⟩
