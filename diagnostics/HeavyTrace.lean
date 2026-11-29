import Mathlib

namespace HeavyTrace
variable {P L : Type*}
/-- Every marked row sees the same incidence status on all marked
columns of any one marked row, if one-way conflicts have been excluded. -/
theorem identical (H I : P → L → Prop)
    (symmetry : ∀ {p r l j}, H p l → H r j → (I p j ↔ I r l))
    {p r : P} {l t : L} (u : H p l) (v : H p t) (active : ∃ j, H r j) :
    I r l ↔ I r t := by
  obtain ⟨j,h⟩ := active
  exact (symmetry u h).symm.trans (symmetry v h)

theorem highRectangle (H I : P → L → Prop)
    (compatible : ∀ {p r l j}, H p l → H r j → ¬I p j) :
    ∀ p, (∃ l,H p l) → ∀ j,(∃ r,H r j) → ¬ I p j := by
  rintro p ⟨l,h⟩ j ⟨r,e⟩
  exact compatible h e

/-- In any subgraph of a 3 × 2 block, at most one edge can be left over
after paying for the occupied vertices, independently at every fee threshold. -/
theorem blockFee {r c e : ℕ} (hr : r ≤ 3) (hc : c ≤ 2) (he : e ≤ r*c) :
    e ≤ r+c+1 := by
  interval_cases r <;> interval_cases c <;> omega

end HeavyTrace
