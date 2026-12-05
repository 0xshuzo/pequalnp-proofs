import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170429_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [11, 6]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170429_aux

theorem PEqualNP.Outside.L_meta_170429 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148913518710445124 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_170429_aux.C0, PEqualNP.Outside.L_meta_170429_aux.fan, by decide, by decide +kernel⟩

