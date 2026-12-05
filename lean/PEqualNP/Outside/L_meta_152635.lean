import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152635_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.not, [3]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152635_aux

theorem PEqualNP.Outside.L_meta_152635 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12320910682756000508 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_152635_aux.C0, PEqualNP.Outside.L_meta_152635_aux.fan, by decide, by decide +kernel⟩
