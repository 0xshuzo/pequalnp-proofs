import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25057

theorem adj_symm (m u v : ℕ) : PEqualNP.UniformTemplate.adj m u v = PEqualNP.UniformTemplate.adj m v u := by
  unfold PEqualNP.UniformTemplate.adj PEqualNP.UniformTemplate.pairIdx
  rw [min_comm u v, max_comm u v, bne_comm]

theorem adj_irrefl (m u : ℕ) : PEqualNP.UniformTemplate.adj m u u = false := by
  simp [PEqualNP.UniformTemplate.adj]

theorem k4_of_low (n m : ℕ) (k : ℕ → Bool)
    (hk : ∀ u v : ℕ, u < n → v < n → u ≠ v →
      (k u = true → k v = true → PEqualNP.UniformTemplate.adj m u v = true) ∧
      (k u = false → k v = false → PEqualNP.UniformTemplate.adj m u v = false))
    (x a b c : ℕ) (hx : x < n) (hcb : c < b) (hba : b < a) (han : a < n)
    (hxa : PEqualNP.UniformTemplate.adj m x a = true) (hxb : PEqualNP.UniformTemplate.adj m x b = true) (hxc : PEqualNP.UniformTemplate.adj m x c = true)
    (hkx : k x = false) :
    ∃ a b c d : ℕ, d < c ∧ c < b ∧ b < a ∧ a < n ∧ PEqualNP.UniformTemplate.adj m a b = true ∧ PEqualNP.UniformTemplate.adj m a c = true ∧
      PEqualNP.UniformTemplate.adj m a d = true ∧ PEqualNP.UniformTemplate.adj m b c = true ∧ PEqualNP.UniformTemplate.adj m b d = true ∧ PEqualNP.UniformTemplate.adj m c d = true := by
  have hxa' : x ≠ a := by rintro rfl; simp [adj_irrefl] at hxa
  have hxb' : x ≠ b := by rintro rfl; simp [adj_irrefl] at hxb
  have hxc' : x ≠ c := by rintro rfl; simp [adj_irrefl] at hxc
  have hka : k a = true := by
    by_contra h
    have := (hk x a hx han hxa').2 hkx (by simpa using h)
    simp [hxa] at this
  have hkb : k b = true := by
    by_contra h
    have := (hk x b hx (by omega) hxb').2 hkx (by simpa using h)
    simp [hxb] at this
  have hkc : k c = true := by
    by_contra h
    have := (hk x c hx (by omega) hxc').2 hkx (by simpa using h)
    simp [hxc] at this
  have hab : PEqualNP.UniformTemplate.adj m a b = true := (hk a b han (by omega) (by omega)).1 hka hkb
  have hac : PEqualNP.UniformTemplate.adj m a c = true := (hk a c han (by omega) (by omega)).1 hka hkc
  have hbc : PEqualNP.UniformTemplate.adj m b c = true := (hk b c (by omega) (by omega) (by omega)).1 hkb hkc
  have hax : PEqualNP.UniformTemplate.adj m a x = true := by rw [adj_symm]; exact hxa
  have hbx : PEqualNP.UniformTemplate.adj m b x = true := by rw [adj_symm]; exact hxb
  have hcx : PEqualNP.UniformTemplate.adj m c x = true := by rw [adj_symm]; exact hxc
  rcases lt_or_gt_of_ne hxa' with h1 | h1
  · rcases lt_or_gt_of_ne hxb' with h2 | h2
    · rcases lt_or_gt_of_ne hxc' with h3 | h3
      · exact ⟨a, b, c, x, h3, hcb, hba, han, hab, hac, hax, hbc, hbx, hcx⟩
      · exact ⟨a, b, x, c, h3, h2, hba, han, hab, hax, hac, hbx, hbc, hxc⟩
    · exact ⟨a, x, b, c, hcb, h2, h1, han, hax, hab, hac, hxb, hxc, hbc⟩
  · exact ⟨x, a, b, c, hcb, hba, h1, hx, hxa, hxb, hxc, hab, hac, hbc⟩

end PEqualNP.Outside.L_lib_25057

theorem PEqualNP.Outside.L_lib_25057 : (
  ∀ n m : ℕ, 1 ≤ n →
    (∃ k : ℕ → Bool, ∀ u v : ℕ, u < n → v < n → u ≠ v →
      (k u = true → k v = true → PEqualNP.UniformTemplate.adj m u v = true) ∧
      (k u = false → k v = false → PEqualNP.UniformTemplate.adj m u v = false)) →
    let big : ℕ → Prop := fun x => ∃ a b c : ℕ, c < b ∧ b < a ∧ a < n ∧
      PEqualNP.UniformTemplate.adj m x a = true ∧ PEqualNP.UniformTemplate.adj m x b = true ∧ PEqualNP.UniformTemplate.adj m x c = true
    (∃ a b c d : ℕ, d < c ∧ c < b ∧ b < a ∧ a < n ∧ big a ∧ big b ∧ big c ∧ big d) →
    ∃ a b c d : ℕ, d < c ∧ c < b ∧ b < a ∧ a < n ∧ PEqualNP.UniformTemplate.adj m a b = true ∧ PEqualNP.UniformTemplate.adj m a c = true ∧ PEqualNP.UniformTemplate.adj m a d = true ∧ PEqualNP.UniformTemplate.adj m b c = true ∧ PEqualNP.UniformTemplate.adj m b d = true ∧ PEqualNP.UniformTemplate.adj m c d = true
  ) := by
  intro n m _ hk
  obtain ⟨k, hk⟩ := hk
  dsimp only
  rintro ⟨a, b, c, d, hdc, hcb, hba, han, ha, hb, hc, hd⟩
  have low : ∀ x, x < n → k x = false →
      (∃ a b c : ℕ, c < b ∧ b < a ∧ a < n ∧
        PEqualNP.UniformTemplate.adj m x a = true ∧ PEqualNP.UniformTemplate.adj m x b = true ∧
        PEqualNP.UniformTemplate.adj m x c = true) →
      ∃ a b c d : ℕ, d < c ∧ c < b ∧ b < a ∧ a < n ∧ PEqualNP.UniformTemplate.adj m a b = true ∧
        PEqualNP.UniformTemplate.adj m a c = true ∧ PEqualNP.UniformTemplate.adj m a d = true ∧
        PEqualNP.UniformTemplate.adj m b c = true ∧ PEqualNP.UniformTemplate.adj m b d = true ∧
        PEqualNP.UniformTemplate.adj m c d = true := by
    rintro x hx hkx ⟨p, q, r, hrq, hqp, hpn, hxp, hxq, hxr⟩
    exact PEqualNP.Outside.L_lib_25057.k4_of_low n m k hk x p q r hx hrq hqp hpn hxp hxq hxr hkx
  by_cases h1 : k a = true
  · by_cases h2 : k b = true
    · by_cases h3 : k c = true
      · by_cases h4 : k d = true
        · exact ⟨a, b, c, d, hdc, hcb, hba, han,
            (hk a b han (by omega) (by omega)).1 h1 h2, (hk a c han (by omega) (by omega)).1 h1 h3,
            (hk a d han (by omega) (by omega)).1 h1 h4, (hk b c (by omega) (by omega) (by omega)).1 h2 h3,
            (hk b d (by omega) (by omega) (by omega)).1 h2 h4,
            (hk c d (by omega) (by omega) (by omega)).1 h3 h4⟩
        · exact low d (by omega) (by simpa using h4) hd
      · exact low c (by omega) (by simpa using h3) hc
    · exact low b (by omega) (by simpa using h2) hb
  · exact low a han (by simpa using h1) ha
