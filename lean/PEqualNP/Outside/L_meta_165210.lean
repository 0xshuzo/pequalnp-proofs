import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165210_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 0]⟩, ⟨.and, [10, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [12, 11]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165210_aux

theorem PEqualNP.Outside.L_meta_165210 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (506531327563501455 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_165210_aux.C0, PEqualNP.Outside.L_meta_165210_aux.fan, by decide, by decide +kernel⟩

