import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165643_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [4, 8]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [12, 10]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165643_aux

theorem PEqualNP.Outside.L_meta_165643 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689573991287353584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_165643_aux.C0, PEqualNP.Outside.L_meta_165643_aux.fan, by decide, by decide +kernel⟩

