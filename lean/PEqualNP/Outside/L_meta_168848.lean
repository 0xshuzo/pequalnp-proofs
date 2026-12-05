import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168848_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [2]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [1, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168848_aux

theorem PEqualNP.Outside.L_meta_168848 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868294004923206796 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_168848_aux.C0, PEqualNP.Outside.L_meta_168848_aux.fan, by decide, by decide +kernel⟩
