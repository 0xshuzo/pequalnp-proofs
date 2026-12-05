import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_163541_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [11, 4]⟩, ⟨.or, [12, 10]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_163541_aux

theorem PEqualNP.Outside.L_meta_163541 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974203846885072735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_163541_aux.C0, PEqualNP.Outside.L_meta_163541_aux.fan, by decide, by decide +kernel⟩
