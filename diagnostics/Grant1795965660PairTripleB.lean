import PEqualNP.Defs

namespace PEqualNP.Outside.PairTriple18818

private theorem arithmetic : ∀ a b q : Fin 7, a.val+b.val+q.val ≤ 6 →
    2 ≤ a.val+b.val → a.val*b.val+q.val*2 ≤ 9 := by
  decide +kernel

theorem packing_obstruction (f h a b q : Nat)
    (codes : f+h = 13)
    (packing : (Fin f ⊕ (Fin h × Fin 2)) → Fin 16)
    (packing_injective : Function.Injective packing)
    (route : Fin f → ((Fin a × Fin b) ⊕ (Fin q × Fin 2)))
    (route_injective : Function.Injective route)
    (uniquePair : a+b ≤ 1 → f ≤ 4) (auxiliaries : a+b+q ≤ 6) : False := by
  have pack := Fintype.card_le_of_injective packing packing_injective
  have parents := Fintype.card_le_of_injective route route_injective
  simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_prod] at pack parents
  by_cases small : a+b ≤ 1
  · have := uniquePair small
    omega
  · have num := arithmetic ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨q, by omega⟩ auxiliaries (by change 2 ≤ a + b; omega)
    change a*b+q*2 ≤ 9 at num
    omega

end PEqualNP.Outside.PairTriple18818
