import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_163732_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [5, 2]⟩, ⟨.not, [4]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [7]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [8, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_163732_aux

theorem PEqualNP.Outside.L_meta_163732 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073456906739 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_163732_aux.C0, PEqualNP.Outside.L_meta_163732_aux.fan, by decide, by decide +kernel⟩
