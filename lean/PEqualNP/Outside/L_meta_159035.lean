import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159035_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [5]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159035_aux

theorem PEqualNP.Outside.L_meta_159035 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (293015927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_159035_aux.C0, PEqualNP.Outside.L_meta_159035_aux.fan, by decide, by decide +kernel⟩
