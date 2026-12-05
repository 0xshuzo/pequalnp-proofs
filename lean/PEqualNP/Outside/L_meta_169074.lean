import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169074_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [10, 0]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169074_aux

theorem PEqualNP.Outside.L_meta_169074 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18157383382357507071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_169074_aux.C0, PEqualNP.Outside.L_meta_169074_aux.fan, by decide, by decide +kernel⟩
