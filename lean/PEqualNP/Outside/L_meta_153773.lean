import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153773_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153773_aux

theorem PEqualNP.Outside.L_meta_153773 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073638312896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_153773_aux.C0, PEqualNP.Outside.L_meta_153773_aux.fan, by decide, by decide +kernel⟩
