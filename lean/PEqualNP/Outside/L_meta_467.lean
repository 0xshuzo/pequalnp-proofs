import Mathlib.Tactic.Ring
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_467

lemma decode {m K u v p z : ℕ} (hK : 0 < K) (hv : v < m) (hp1 : 1 ≤ p) (hp2 : p ≤ K)
    (hz : z + 1 = m + K * (u * m + v) + p) :
    m ≤ z ∧ (z - m) / K = u * m + v ∧ (z - m) % K = p - 1 ∧
      (u * m + v) / m = u ∧ (u * m + v) % m = v := by
  have hm : 0 < m := by omega
  have hmz : m ≤ z := by
    generalize K * (u * m + v) = T at hz
    omega
  have h1 : (z - m) / K = u * m + v ∧ (z - m) % K = p - 1 := by
    rw [Nat.div_mod_unique hK]
    constructor
    · generalize K * (u * m + v) = T at hz ⊢
      omega
    · omega
  have h2 : (u * m + v) / m = u ∧ (u * m + v) % m = v := by
    rw [Nat.div_mod_unique hm]
    exact ⟨by ring, hv⟩
  exact ⟨hmz, h1.1, h1.2, h2.1, h2.2⟩

lemma internal_lt {m k : ℕ} (u v : Fin m) {i : ℕ} (hi : i < 2 * k) :
    m + 2 * k * (u.val * m + v.val) + i < m + 2 * k * (m * m) := by
  have hu : u.val + 1 ≤ m := u.isLt
  have hv : v.val < m := v.isLt
  have huv : u.val * m + v.val + 1 ≤ m * m := by
    calc
      u.val * m + v.val + 1 ≤ u.val * m + m := by omega
      _ = (u.val + 1) * m := by ring
      _ ≤ m * m := Nat.mul_le_mul_right m hu
  calc
    m + 2 * k * (u.val * m + v.val) + i <
        m + 2 * k * (u.val * m + v.val) + 2 * k := by omega
    _ = m + 2 * k * (u.val * m + v.val + 1) := by ring
    _ ≤ m + 2 * k * (m * m) := Nat.add_le_add_left (Nat.mul_le_mul_left _ huv) _

lemma mul_add_inj {d a b i j : ℕ} (hi : i < d) (hj : j < d)
    (h : d * a + i = d * b + j) : a = b ∧ i = j := by
  have hab : a = b := by
    rcases lt_trichotomy a b with hab | hab | hba
    · have hmul := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hab)
      simp only [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at hmul
      omega
    · exact hab
    · have hmul := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hba)
      simp only [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at hmul
      omega
  subst b
  exact ⟨rfl, Nat.add_left_cancel h⟩

theorem lift_cover :
    ∀ (m k : ℕ) (H : SimpleGraph (Fin m)) (Q : Fin m → Fin m → ℕ → Fin (m + 2 * k * (m * m)) → Prop) (S : SimpleGraph (Fin (m + 2 * k * (m * m)))), 1 ≤ k → (∀ (u v : Fin m) (p : ℕ) (x : Fin (m + 2 * k * (m * m))), Q u v p x ↔ (p = 0 ∧ x.val = u.val) ∨ (p = 2 * k + 1 ∧ x.val = v.val) ∨ (1 ≤ p ∧ p ≤ 2 * k ∧ x.val + 1 = m + 2 * k * (u.val * m + v.val) + p)) → (∀ x y : Fin (m + 2 * k * (m * m)), S.Adj x y ↔ ∃ u v : Fin m, u < v ∧ H.Adj u v ∧ ∃ p : ℕ, p ≤ 2 * k ∧ ((Q u v p x ∧ Q u v (p + 1) y) ∨ (Q u v p y ∧ Q u v (p + 1) x))) → ∀ (T : Finset (Fin m)) (T' : Finset (Fin (m + 2 * k * (m * m)))), (∀ u v : Fin m, H.Adj u v → u ∈ T ∨ v ∈ T) → (∀ x : Fin (m + 2 * k * (m * m)), x ∈ T' ↔ (∃ u ∈ T, x.val = u.val) ∨ ∃ u v : Fin m, ∃ i : ℕ, i < 2 * k ∧ u < v ∧ H.Adj u v ∧ x.val = m + 2 * k * (u.val * m + v.val) + i ∧ (i % 2 = 1 ↔ u ∈ T)) → ∀ x y : Fin (m + 2 * k * (m * m)), S.Adj x y → x ∈ T' ∨ y ∈ T' := by
  intro m k H Q S hk hQ hS T T' hcover hT' x y hxy
  have half : ∀ {u v : Fin m} {p : ℕ} {a b : Fin (m + 2 * k * (m * m))},
      u < v → H.Adj u v → p ≤ 2 * k → Q u v p a → Q u v (p + 1) b →
      a ∈ T' ∨ b ∈ T' := by
    intro u v p a b huv hadj hp ha hb
    by_cases hp0 : p = 0
    · subst hp0
      rcases (hQ u v 0 a).1 ha with ⟨_, ha_val⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
      · by_cases hu : u ∈ T
        · exact Or.inl ((hT' a).2 (Or.inl ⟨u, hu, ha_val⟩))
        · rcases (hQ u v 1 b).1 hb with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, _, hb_val⟩
          · omega
          · omega
          · refine Or.inr ((hT' b).2 (Or.inr ⟨u, v, 0, by omega, huv, hadj, by omega, ?_⟩))
            simp [hu]
      · omega
      · omega
    · by_cases hptop : p = 2 * k
      · subst hptop
        rcases (hQ u v (2 * k) a).1 ha with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, _, ha_val⟩
        · omega
        · omega
        · rcases (hQ u v (2 * k + 1) b).1 hb with ⟨hbad, _⟩ | ⟨_, hb_val⟩ | ⟨_, hbad, _⟩
          · omega
          · rcases hcover u v hadj with hu | hv
            · refine Or.inl ((hT' a).2 (Or.inr ⟨u, v, 2 * k - 1, by omega, huv, hadj, by omega, ?_⟩))
              have hodd : (2 * k - 1) % 2 = 1 := by omega
              simp [hodd, hu]
            · exact Or.inr ((hT' b).2 (Or.inl ⟨v, hv, hb_val⟩))
          · omega
      · rcases (hQ u v p a).1 ha with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, _, ha_val⟩
        · omega
        · omega
        · rcases (hQ u v (p + 1) b).1 hb with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, _, hb_val⟩
          · omega
          · omega
          · by_cases hu : u ∈ T
            · by_cases hpodd : p % 2 = 1
              · refine Or.inr ((hT' b).2 (Or.inr ⟨u, v, p, by omega, huv, hadj, by omega, ?_⟩))
                simp [hpodd, hu]
              · refine Or.inl ((hT' a).2 (Or.inr ⟨u, v, p - 1, by omega, huv, hadj, by omega, ?_⟩))
                have hprev : (p - 1) % 2 = 1 := by omega
                simp [hprev, hu]
            · by_cases hpodd : p % 2 = 1
              · refine Or.inl ((hT' a).2 (Or.inr ⟨u, v, p - 1, by omega, huv, hadj, by omega, ?_⟩))
                have hprev : (p - 1) % 2 ≠ 1 := by omega
                simp [hprev, hu]
              · refine Or.inr ((hT' b).2 (Or.inr ⟨u, v, p, by omega, huv, hadj, by omega, ?_⟩))
                simp [hpodd, hu]
  obtain ⟨u, v, huv, hadj, p, hp, h⟩ := (hS x y).1 hxy
  rcases h with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · exact half huv hadj hp hx hy
  · exact (half huv hadj hp hy hx).symm

end PEqualNP.Outside.L_meta_467

theorem PEqualNP.Outside.L_meta_467 :
    ∀ (m k : ℕ) (H : SimpleGraph (Fin m)) (Q : Fin m → Fin m → ℕ → Fin (m + 2 * k * (m * m)) → Prop) (S : SimpleGraph (Fin (m + 2 * k * (m * m)))), 1 ≤ k → (∀ (u v : Fin m) (p : ℕ) (x : Fin (m + 2 * k * (m * m))), Q u v p x ↔ (p = 0 ∧ x.val = u.val) ∨ (p = 2 * k + 1 ∧ x.val = v.val) ∨ (1 ≤ p ∧ p ≤ 2 * k ∧ x.val + 1 = m + 2 * k * (u.val * m + v.val) + p)) → (∀ x y : Fin (m + 2 * k * (m * m)), S.Adj x y ↔ ∃ u v : Fin m, u < v ∧ H.Adj u v ∧ ∃ p : ℕ, p ≤ 2 * k ∧ ((Q u v p x ∧ Q u v (p + 1) y) ∨ (Q u v p y ∧ Q u v (p + 1) x))) → ∀ (T : Finset (Fin m)) (T' : Finset (Fin (m + 2 * k * (m * m)))), (∀ u v : Fin m, H.Adj u v → u ∈ T ∨ v ∈ T) → (∀ x : Fin (m + 2 * k * (m * m)), x ∈ T' ↔ (∃ u ∈ T, x.val = u.val) ∨ ∃ u v : Fin m, ∃ i : ℕ, i < 2 * k ∧ u < v ∧ H.Adj u v ∧ x.val = m + 2 * k * (u.val * m + v.val) + i ∧ (i % 2 = 1 ↔ u ∈ T)) → ∀ x y : Fin (m + 2 * k * (m * m)), S.Adj x y → x ∈ T' ∨ y ∈ T' :=
  PEqualNP.Outside.L_meta_467.lift_cover
