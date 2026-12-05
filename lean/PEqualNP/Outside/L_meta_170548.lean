import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170548_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.not, [3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170548_aux

theorem PEqualNP.Outside.L_meta_170548 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13901185909038706414 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_170548_aux.C0, PEqualNP.Outside.L_meta_170548_aux.fan, by decide, by decide +kernel⟩
