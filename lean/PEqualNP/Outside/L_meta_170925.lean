import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170925_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [11]⟩, ⟨.not, [12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170925_aux

theorem PEqualNP.Outside.L_meta_170925 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521906108235760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_170925_aux.C0, PEqualNP.Outside.L_meta_170925_aux.fan, by decide, by decide +kernel⟩
