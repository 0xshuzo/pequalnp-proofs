import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146168_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.not, [5]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [6, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146168_aux

theorem PEqualNP.Outside.L_meta_146168 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (576469548564875786 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_146168_aux.C0, PEqualNP.Outside.L_meta_146168_aux.fan, by decide, by decide +kernel⟩
