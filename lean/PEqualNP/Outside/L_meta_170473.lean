import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170473_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [10, 0]⟩, ⟨.or, [11, 5]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170473_aux

theorem PEqualNP.Outside.L_meta_170473 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072266885634 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_170473_aux.C0, PEqualNP.Outside.L_meta_170473_aux.fan, by decide, by decide +kernel⟩
