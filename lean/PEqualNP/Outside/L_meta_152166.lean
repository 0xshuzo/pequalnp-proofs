import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152166_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.not, [5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [7, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 3]⟩, ⟨.and, [12, 8]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152166_aux

theorem PEqualNP.Outside.L_meta_152166 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15924972227347406080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_152166_aux.C0, PEqualNP.Outside.L_meta_152166_aux.fan, by decide, by decide +kernel⟩
