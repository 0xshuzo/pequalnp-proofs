import Mathlib

namespace MatchingRectangleFloor

/-- A rectangle covering two forced-answer entries can be crossed in the
other column. This makes all m² ordered row/image pairs have distinct names. -/
theorem square (m d : ℕ)
    (leaf : Equiv.Perm (Fin m) → Finset (Fin m) × Finset (Fin m) → Fin (2 ^ d))
    (ans : Fin (2 ^ d) → Fin m)
    (rect : ∀ π₁ π₂ p₁ p₂, p₁.1.card + p₁.2.card = m + 1 →
      p₂.1.card + p₂.2.card = m + 1 → leaf π₁ p₁ = leaf π₂ p₂ →
      leaf π₁ p₂ = leaf π₁ p₁)
    (answer : ∀ π p, p.1.card + p.2.card = m + 1 →
      ans (leaf π p) ∈ p.1 ∧ π (ans (leaf π p)) ∈ p.2) : m * m ≤ 2 ^ d := by
  classical
  let col (c : Fin m) : Finset (Fin m) × Finset (Fin m) := (Finset.univ, {c})
  have good (c : Fin m) : (col c).1.card + (col c).2.card = m + 1 := by simp [col]
  let key := fun z : Fin m × Fin m => leaf (Equiv.swap z.1 z.2) (col z.2)
  have image_eq (π : Equiv.Perm (Fin m)) (c : Fin m) : π (ans (leaf π (col c))) = c := by
    exact Finset.mem_singleton.mp (answer π (col c) (good c)).2
  have ans_eq (r c : Fin m) : ans (key (r,c)) = r := by
    apply (Equiv.swap r c).injective
    change Equiv.swap r c (ans (leaf (Equiv.swap r c) (col c))) = Equiv.swap r c r
    rw [image_eq, Equiv.swap_apply_left]
  have inj : Function.Injective key := by
    rintro ⟨r,c⟩ ⟨s,e⟩ h
    have rs : r = s := (ans_eq r c).symm.trans ((congrArg ans h).trans (ans_eq s e))
    have cross := rect (Equiv.swap r c) (Equiv.swap s e) (col c) (col e) (good c) (good e) h
    have q := image_eq (Equiv.swap r c) e
    rw [cross, image_eq] at q
    exact Prod.ext rs q
  simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective key inj

/-- The proposed numerical inequality follows over this entire finite range.
The large-m, large-d regime requires an exponential rectangle lower bound. -/
theorem moderate (m d : ℕ) (sq : m*m ≤ 2^d) (range : m ≤ 128600 ∨ d ≤ 33) :
    m ≤ 3400*d + 13000 := by
  by_cases lo : d ≤ 26
  · have h : 2^d ≤ (2:ℕ)^26 := Nat.pow_le_pow_right (by decide) lo
    norm_num at h
    by_contra fail
    have t : 13000 < m := by omega
    have prod := Nat.mul_le_mul t.le t.le
    norm_num at prod
    omega
  by_cases mid : d ≤ 33
  · have h : 2^d ≤ (2:ℕ)^33 := Nat.pow_le_pow_right (by decide) mid
    norm_num at h
    by_contra fail
    have t : 104800 < m := by omega
    have prod := Nat.mul_le_mul t.le t.le
    norm_num at prod
    omega
  omega

end MatchingRectangleFloor
