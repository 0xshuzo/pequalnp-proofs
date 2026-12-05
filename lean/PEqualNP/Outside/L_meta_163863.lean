import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_163863_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [11, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_163863_aux

theorem PEqualNP.Outside.L_meta_163863 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743343565108565 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_163863_aux.C0, PEqualNP.Outside.L_meta_163863_aux.fan, by decide, by decide +kernel⟩
