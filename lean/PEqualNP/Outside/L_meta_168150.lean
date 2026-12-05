import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168150_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [3]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168150_aux

theorem PEqualNP.Outside.L_meta_168150 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12317063431439974382 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_168150_aux.C0, PEqualNP.Outside.L_meta_168150_aux.fan, by decide, by decide +kernel⟩
