import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150906_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [12, 4]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150906_aux

theorem PEqualNP.Outside.L_meta_150906 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446728680546759167 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_150906_aux.C0, PEqualNP.Outside.L_meta_150906_aux.fan, by decide, by decide +kernel⟩
