import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25399 : (
  ∀ (r nb ne w0 m m' : ℕ) (inc : ℕ → ℕ → ℕ) (c : ℕ → ℕ), 1 ≤ r → w0 < nb →
    (∀ v i : ℕ, v < nb → i < 4 → inc v i < ne) →
    (∀ j : ℕ, j < ne → ((Finset.range nb ×ˢ Finset.range 4).filter (fun p => inc p.1 p.2 = j)).card = 2) →
    (∀ v : ℕ, v < nb → r ≤ ((Finset.range nb).filter (fun u => u ≠ v ∧ ∃ i : ℕ, i < 4 ∧ ∃ i' : ℕ, i' < 4 ∧ inc v i = inc u i')).card) →
    let L := 2 * ne
    let A : (ℕ → ℕ) → ℕ → ℕ → Prop := fun c x y =>
      (x < L ∧ y < L ∧ x / 2 = y / 2 ∧ x ≠ y) ∨
      (x < L ∧ L ≤ y ∧ (y - L) / 8 < nb ∧ ((inc ((y - L) / 8) (2 * ((y - L) / 4 % 2)) = x / 2 ∧ x % 2 = (y - L) / 2 % 2) ∨ (inc ((y - L) / 8) (2 * ((y - L) / 4 % 2) + 1) = x / 2 ∧ x % 2 = (y - L) % 2))) ∨
      (y < L ∧ L ≤ x ∧ (x - L) / 8 < nb ∧ ((inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) = y / 2 ∧ y % 2 = (x - L) / 2 % 2) ∨ (inc ((x - L) / 8) (2 * ((x - L) / 4 % 2) + 1) = y / 2 ∧ y % 2 = (x - L) % 2))) ∨
      (L ≤ x ∧ L ≤ y ∧ (x - L) / 8 = (y - L) / 8 ∧ (x - L) / 8 < nb ∧
        (((x - L) / 4 % 2 = (y - L) / 4 % 2 ∧ (x - L) % 2 = (y - L) % 2 ∧ (x - L) / 2 % 2 ≠ (y - L) / 2 % 2) ∨
         ((x - L) / 4 % 2 ≠ (y - L) / 4 % 2 ∧ ((x - L) / 2 % 2 + (x - L) % 2 + (y - L) / 2 % 2 + (y - L) % 2 + c ((x - L) / 8)) % 2 = 1)))
    (∀ x y : ℕ, x < L + 8 * nb → y < L + 8 * nb → (PEqualNP.UniformTemplate.adj m x y = true ↔ A c x y)) →
    (∀ x y : ℕ, x < L + 8 * nb → y < L + 8 * nb → (PEqualNP.UniformTemplate.adj m' x y = true ↔ A (fun v => c v + (if v = w0 then 1 else 0)) x y)) →
    ∃ Z : ℕ → ℕ → Prop,
      (∀ s t : ℕ, Z s t → s < (L + 8 * nb) ^ r ∧ t < (L + 8 * nb) ^ r) ∧
      (∀ s t : ℕ, Z s t → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
        ((PEqualNP.UniformTemplate.dig (L + 8 * nb) s a = PEqualNP.UniformTemplate.dig (L + 8 * nb) s b ↔ PEqualNP.UniformTemplate.dig (L + 8 * nb) t a = PEqualNP.UniformTemplate.dig (L + 8 * nb) t b) ∧
         PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig (L + 8 * nb) s a) (PEqualNP.UniformTemplate.dig (L + 8 * nb) s b) = PEqualNP.UniformTemplate.adj m' (PEqualNP.UniformTemplate.dig (L + 8 * nb) t a) (PEqualNP.UniformTemplate.dig (L + 8 * nb) t b))) ∧
      (∀ s t : ℕ, Z s t → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < (L + 8 * nb) → ∃ w : ℕ, w < (L + 8 * nb) ∧ Z (PEqualNP.UniformTemplate.setDig (L + 8 * nb) s a v) (PEqualNP.UniformTemplate.setDig (L + 8 * nb) t a w)) ∧
      (∀ s t : ℕ, Z s t → ∀ a w : ℕ, 1 ≤ a → a ≤ r → w < (L + 8 * nb) → ∃ v : ℕ, v < (L + 8 * nb) ∧ Z (PEqualNP.UniformTemplate.setDig (L + 8 * nb) s a v) (PEqualNP.UniformTemplate.setDig (L + 8 * nb) t a w)) ∧
      (∃ s t : ℕ, Z s t)
  ) := by
  intro r nb ne w0 m m' inc c hr hw0 hinc hcard hdeg L A hm hm'
  have hne : 0 < ne := lt_of_le_of_lt (Nat.zero_le _) (hinc w0 0 hw0 (by norm_num))
  have hL : L = 2 * ne := rfl

  have hset : ∀ n t a v : ℕ, 1 ≤ a → a ≤ r → v < n → t < n ^ r →
      PEqualNP.UniformTemplate.setDig n t a v < n ^ r ∧
      ∀ b, 1 ≤ b → PEqualNP.UniformTemplate.dig n (PEqualNP.UniformTemplate.setDig n t a v) b
        = if b = a then v else PEqualNP.UniformTemplate.dig n t b := by
    intro n t a v ha har hv ht
    have hn : 0 < n := by omega
    obtain ⟨p, hp⟩ : ∃ p, p = n ^ (a - 1) := ⟨_, rfl⟩
    have hp0 : 0 < p := hp ▸ pow_pos hn _
    obtain ⟨d, hd⟩ : ∃ d, d = (t / p) % n := ⟨_, rfl⟩
    obtain ⟨lo, hlo⟩ : ∃ lo, lo = t % p := ⟨_, rfl⟩
    obtain ⟨hi, hhi⟩ : ∃ hi, hi = t / p / n := ⟨_, rfl⟩
    have hdn : d < n := hd ▸ Nat.mod_lt _ hn
    have hlop : lo < p := hlo ▸ Nat.mod_lt _ hp0
    have htd : t = lo + p * (d + n * hi) := by
      rw [hd, hhi, Nat.mod_add_div (t / p) n, hlo, Nat.mod_add_div]
    have hs : PEqualNP.UniformTemplate.setDig n t a v = lo + p * (v + n * hi) := by
      have hdig : PEqualNP.UniformTemplate.dig n t a = d := by
        unfold PEqualNP.UniformTemplate.dig; rw [← hp, ← hd]
      unfold PEqualNP.UniformTemplate.setDig
      rw [hdig, ← hp]
      have e1 : p * (d + n * hi) = p * (n * hi) + d * p := by ring
      have e2 : p * (v + n * hi) = p * (n * hi) + v * p := by ring
      omega
    have hrr : n ^ r = (p * n) * n ^ (r - a) := by
      rw [hp, ← pow_succ, ← pow_add]; congr 1; omega
    have hhilt : hi < n ^ (r - a) := by
      rw [hhi, Nat.div_div_eq_div_mul]
      exact Nat.div_lt_of_lt_mul (hrr ▸ ht)
    have hat : ∀ z, z < n → PEqualNP.UniformTemplate.dig n (lo + p * (z + n * hi)) a = z := by
      intro z hz
      unfold PEqualNP.UniformTemplate.dig
      rw [← hp, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt hlop, Nat.zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]
    have hoff : ∀ z z', z < n → z' < n → ∀ b, 1 ≤ b → b ≠ a →
        PEqualNP.UniformTemplate.dig n (lo + p * (z + n * hi)) b
          = PEqualNP.UniformTemplate.dig n (lo + p * (z' + n * hi)) b := by
      intro z z' hz hz' b hb hba
      unfold PEqualNP.UniformTemplate.dig
      rcases lt_or_gt_of_ne hba with h | h
      · obtain ⟨k, hk⟩ : n ^ (b - 1) * n ∣ p := by
          rw [hp, ← pow_succ]; exact pow_dvd_pow _ (by omega)
        have key : ∀ y, (lo + p * y) / n ^ (b - 1) % n = lo % (n ^ (b - 1) * n) / n ^ (b - 1) := by
          intro y
          rw [← Nat.mod_mul_right_div_self, hk, Nat.mul_assoc (n ^ (b - 1) * n), Nat.add_mul_mod_self_left]
        rw [key, key]
      · have hpow : n ^ (b - 1) = p * n * n ^ (b - 1 - a) := by
          rw [hp, ← pow_succ, ← pow_add]; congr 1; omega
        have key : ∀ y, y < n → (lo + p * (y + n * hi)) / (p * n) = hi := by
          intro y hy
          rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt hlop, Nat.zero_add,
            Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hy, Nat.zero_add]
        rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul (lo + p * (z' + n * hi)),
          key z hz, key z' hz']
    refine ⟨?_, ?_⟩
    · rw [hs, hrr]
      have h1 : 1 + v + n * hi ≤ n * (hi + 1) := by rw [Nat.mul_succ]; omega
      have h2 : p * (1 + v + n * hi) ≤ p * (n * n ^ (r - a)) :=
        Nat.mul_le_mul_left p (le_trans h1 (Nat.mul_le_mul_left n hhilt))
      have h3 : p * (1 + v + n * hi) = p + p * (v + n * hi) := by ring
      have h4 : p * (n * n ^ (r - a)) = p * n * n ^ (r - a) := by ring
      omega
    · intro b hb
      rw [hs]
      split
      · next h => rw [h]; exact hat v hv
      · next h =>
        conv_rhs => rw [htd]
        exact hoff v d hv hdn b hb h

  have hrep : ∀ x, x < L + 8 * nb → (∃ e s, e < ne ∧ s < 2 ∧ x = 2 * e + s) ∨
      (∃ q g h l, q < nb ∧ g < 2 ∧ h < 2 ∧ l < 2 ∧ x = L + 8 * q + 4 * g + 2 * h + l) := by
    intro x hx
    by_cases h : x < L
    · exact Or.inl ⟨x / 2, x % 2, by omega, by omega, by omega⟩
    · exact Or.inr ⟨(x - L) / 8, (x - L) / 4 % 2, (x - L) / 2 % 2, (x - L) % 2,
        by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : (ℕ → ℕ) → ℕ → ℕ, φ = fun F x =>
      if x < L then 2 * (x / 2) + (x % 2 + F (x / 2)) % 2
      else L + 8 * ((x - L) / 8) + 4 * ((x - L) / 4 % 2)
        + 2 * (((x - L) / 2 % 2 + F (inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)))) % 2)
        + ((x - L) % 2 + F (inc ((x - L) / 8) (2 * ((x - L) / 4 % 2) + 1))) % 2 := ⟨_, rfl⟩
  have hφl : ∀ F e s, e < ne → s < 2 → φ F (2 * e + s) = 2 * e + (s + F e) % 2 := by
    intro F e s he hs
    have h1 : 2 * e + s < L := by omega
    have h2 : (2 * e + s) / 2 = e := by omega
    have h3 : (2 * e + s) % 2 = s := by omega
    simp only [hφ, if_pos h1, h2, h3]
  have hφg : ∀ F q g h l, g < 2 → h < 2 → l < 2 →
      φ F (L + 8 * q + 4 * g + 2 * h + l) = L + 8 * q + 4 * g
        + 2 * ((h + F (inc q (2 * g))) % 2) + (l + F (inc q (2 * g + 1))) % 2 := by
    intro F q g h l hg hh hl
    have h1 : ¬ L + 8 * q + 4 * g + 2 * h + l < L := by omega
    have d1 : (L + 8 * q + 4 * g + 2 * h + l - L) / 8 = q := by omega
    have d2 : (L + 8 * q + 4 * g + 2 * h + l - L) / 4 % 2 = g := by omega
    have d3 : (L + 8 * q + 4 * g + 2 * h + l - L) / 2 % 2 = h := by omega
    have d4 : (L + 8 * q + 4 * g + 2 * h + l - L) % 2 = l := by omega
    simp only [hφ, if_neg h1, d1, d2, d3, d4]

  have hLL : ∀ (c : ℕ → ℕ) e s e' s', e < ne → s < 2 → e' < ne → s' < 2 →
      (A c (2 * e + s) (2 * e' + s') ↔ e = e' ∧ s ≠ s') := by
    intro c e s e' s' he hs he' hs'
    dsimp only [A]
    constructor
    · rintro (h | h | h | h)
      · omega
      · exfalso; have := h.2.1; omega
      · exfalso; have := h.2.1; omega
      · exfalso; have := h.1; omega
    · intro h; left; omega
  have hLG : ∀ (c : ℕ → ℕ) e s q g h l, e < ne → s < 2 → q < nb → g < 2 → h < 2 → l < 2 →
      (A c (2 * e + s) (L + 8 * q + 4 * g + 2 * h + l) ↔
        (inc q (2 * g) = e ∧ s = h) ∨ (inc q (2 * g + 1) = e ∧ s = l)) ∧
      (A c (L + 8 * q + 4 * g + 2 * h + l) (2 * e + s) ↔
        (inc q (2 * g) = e ∧ s = h) ∨ (inc q (2 * g + 1) = e ∧ s = l)) := by
    intro c e s q g h l he hs hq hg hh hl
    have d1 : (L + 8 * q + 4 * g + 2 * h + l - L) / 8 = q := by omega
    have d2 : (L + 8 * q + 4 * g + 2 * h + l - L) / 4 % 2 = g := by omega
    have d3 : (L + 8 * q + 4 * g + 2 * h + l - L) / 2 % 2 = h := by omega
    have d4 : (L + 8 * q + 4 * g + 2 * h + l - L) % 2 = l := by omega
    have e1 : (2 * e + s) / 2 = e := by omega
    have e2 : (2 * e + s) % 2 = s := by omega
    have hx : 2 * e + s < L := by omega
    have hy : L ≤ L + 8 * q + 4 * g + 2 * h + l := by omega
    have hy' : ¬ L + 8 * q + 4 * g + 2 * h + l < L := by omega
    have hx' : ¬ L ≤ 2 * e + s := by omega
    constructor
    · dsimp only [A]
      simp only [d1, d2, d3, d4, e1, e2, hx, hy, hy', hx', hq, true_and, false_and, and_false, or_false, false_or]
    · dsimp only [A]
      simp only [d1, d2, d3, d4, e1, e2, hx, hy, hy', hx', hq, true_and, false_and, and_false, or_false, false_or]
  have hGG : ∀ (c : ℕ → ℕ) q g h l q' g' h' l', q < nb → g < 2 → h < 2 → l < 2 → g' < 2 → h' < 2 → l' < 2 →
      (A c (L + 8 * q + 4 * g + 2 * h + l) (L + 8 * q' + 4 * g' + 2 * h' + l') ↔
        q = q' ∧ ((g = g' ∧ l = l' ∧ h ≠ h') ∨ (g ≠ g' ∧ (h + l + h' + l' + c q) % 2 = 1))) := by
    intro c q g h l q' g' h' l' hq hg hh hl hg' hh' hl'
    have d1 : (L + 8 * q + 4 * g + 2 * h + l - L) / 8 = q := by omega
    have d2 : (L + 8 * q + 4 * g + 2 * h + l - L) / 4 % 2 = g := by omega
    have d3 : (L + 8 * q + 4 * g + 2 * h + l - L) / 2 % 2 = h := by omega
    have d4 : (L + 8 * q + 4 * g + 2 * h + l - L) % 2 = l := by omega
    have f1 : (L + 8 * q' + 4 * g' + 2 * h' + l' - L) / 8 = q' := by omega
    have f2 : (L + 8 * q' + 4 * g' + 2 * h' + l' - L) / 4 % 2 = g' := by omega
    have f3 : (L + 8 * q' + 4 * g' + 2 * h' + l' - L) / 2 % 2 = h' := by omega
    have f4 : (L + 8 * q' + 4 * g' + 2 * h' + l' - L) % 2 = l' := by omega
    have hx : L ≤ L + 8 * q + 4 * g + 2 * h + l := by omega
    have hy : L ≤ L + 8 * q' + 4 * g' + 2 * h' + l' := by omega
    have hx' : ¬ L + 8 * q + 4 * g + 2 * h + l < L := by omega
    have hy' : ¬ L + 8 * q' + 4 * g' + 2 * h' + l' < L := by omega
    dsimp only [A]
    simp only [d1, d2, d3, d4, f1, f2, f3, f4, hx, hy, hx', hy', hq, true_and, false_and, and_false, or_false, false_or,
      and_true]
  have hφlt : ∀ F x, x < L + 8 * nb → φ F x < L + 8 * nb := by
    intro F x hx
    rcases hrep x hx with ⟨e, s, he, hs, rfl⟩ | ⟨q, g, h, l, hq, hg, hh, hl, rfl⟩
    · rw [hφl F e s he hs]; omega
    · rw [hφg F q g h l hg hh hl]; omega
  have hφblk : ∀ F x w, x < L + 8 * nb →
      ((L ≤ φ F x ∧ (φ F x - L) / 8 = w) ↔ (L ≤ x ∧ (x - L) / 8 = w)) := by
    intro F x w hx
    rcases hrep x hx with ⟨e, s, he, hs, rfl⟩ | ⟨q, g, h, l, hq, hg, hh, hl, rfl⟩
    · rw [hφl F e s he hs]; omega
    · rw [hφg F q g h l hg hh hl]; omega
  have hφinv : ∀ F x, x < L + 8 * nb → φ F (φ F x) = x := by
    intro F x hx
    rcases hrep x hx with ⟨e, s, he, hs, rfl⟩ | ⟨q, g, h, l, hq, hg, hh, hl, rfl⟩
    · rw [hφl F e s he hs, hφl F e _ he (Nat.mod_lt _ two_pos)]; omega
    · rw [hφg F q g h l hg hh hl, hφg F q g _ _ hg (Nat.mod_lt _ two_pos) (Nat.mod_lt _ two_pos)]; omega
  have hpres : ∀ (F c c' : ℕ → ℕ),
      (∀ q, q < nb → c' q % 2 = (c q + (F (inc q 0) + F (inc q 1) + F (inc q 2) + F (inc q 3))) % 2) →
      ∀ x y, x < L + 8 * nb → y < L + 8 * nb → (A c x y ↔ A c' (φ F x) (φ F y)) := by
    intro F c c' hc x y hx hy
    rcases hrep x hx with ⟨e, s, he, hs, rfl⟩ | ⟨q, g, h, l, hq, hg, hh, hl, rfl⟩ <;>
      rcases hrep y hy with ⟨e', s', he', hs', rfl⟩ | ⟨q', g', h', l', hq', hg', hh', hl', rfl⟩
    · rw [hφl F e s he hs, hφl F e' s' he' hs', hLL c e s e' s' he hs he' hs',
        hLL c' e _ e' _ he (Nat.mod_lt _ two_pos) he' (Nat.mod_lt _ two_pos)]
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨rfl, by omega⟩
      · rintro ⟨rfl, h⟩; exact ⟨rfl, by omega⟩
    · rw [hφl F e s he hs, hφg F q' g' h' l' hg' hh' hl', (hLG c e s q' g' h' l' he hs hq' hg' hh' hl').1,
        (hLG c' e _ q' g' _ _ he (Nat.mod_lt _ two_pos) hq' hg' (Nat.mod_lt _ two_pos) (Nat.mod_lt _ two_pos)).1]
      apply or_congr <;> apply and_congr_right <;> intro hj <;> rw [hj] <;> omega
    · rw [hφl F e' s' he' hs', hφg F q g h l hg hh hl, (hLG c e' s' q g h l he' hs' hq hg hh hl).2,
        (hLG c' e' _ q g _ _ he' (Nat.mod_lt _ two_pos) hq hg (Nat.mod_lt _ two_pos) (Nat.mod_lt _ two_pos)).2]
      apply or_congr <;> apply and_congr_right <;> intro hj <;> rw [hj] <;> omega
    · rw [hφg F q g h l hg hh hl, hφg F q' g' h' l' hg' hh' hl', hGG c q g h l q' g' h' l' hq hg hh hl hg' hh' hl',
        hGG c' q g _ _ q' g' _ _ hq hg (Nat.mod_lt _ two_pos) (Nat.mod_lt _ two_pos) hg'
          (Nat.mod_lt _ two_pos) (Nat.mod_lt _ two_pos)]
      apply and_congr_right
      intro hqq
      subst hqq
      apply or_congr
      · apply and_congr_right
        intro hgg
        subst hgg
        apply and_congr <;> omega
      · apply and_congr_right
        intro hgg
        have := hc q hq
        have : (g = 0 ∧ g' = 1) ∨ (g = 1 ∧ g' = 0) := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, show (2 : ℕ) + 1 = 3 from rfl] <;> omega
  have htwist : ∀ w x y, x < L + 8 * nb → y < L + 8 * nb → ¬ (L ≤ x ∧ (x - L) / 8 = w) →
      (A c x y ↔ A (fun q => c q + (if q = w then 1 else 0)) x y) := by
    intro w x y hx hy hw
    rcases hrep x hx with ⟨e, s, he, hs, rfl⟩ | ⟨q, g, h, l, hq, hg, hh, hl, rfl⟩ <;>
      rcases hrep y hy with ⟨e', s', he', hs', rfl⟩ | ⟨q', g', h', l', hq', hg', hh', hl', rfl⟩
    · rw [hLL c e s e' s' he hs he' hs', hLL (fun q => c q + (if q = w then 1 else 0)) e s e' s' he hs he' hs']
    · rw [(hLG c e s q' g' h' l' he hs hq' hg' hh' hl').1, (hLG (fun q => c q + (if q = w then 1 else 0)) e s q' g' h' l' he hs hq' hg' hh' hl').1]
    · rw [(hLG c e' s' q g h l he' hs' hq hg hh hl).2, (hLG (fun q => c q + (if q = w then 1 else 0)) e' s' q g h l he' hs' hq hg hh hl).2]
    · have hqw : q ≠ w := fun h0 => hw ⟨by omega, by omega⟩
      rw [hGG c q g h l q' g' h' l' hq hg hh hl hg' hh' hl', hGG (fun q => c q + (if q = w then 1 else 0)) q g h l q' g' h' l' hq hg hh hl hg' hh' hl']
      simp only [if_neg hqw, Nat.add_zero]

  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ → ℕ → Prop, Z = fun s t => s < (L + 8 * nb) ^ r ∧ t < (L + 8 * nb) ^ r ∧
      ∃ w F, w < nb ∧
        (∀ q, q < nb → (F (inc q 0) + F (inc q 1) + F (inc q 2) + F (inc q 3)) % 2
          = ((if q = w then 1 else 0) + (if q = w0 then 1 else 0)) % 2) ∧
        ∀ b, 1 ≤ b → b ≤ r →
          PEqualNP.UniformTemplate.dig (L + 8 * nb) t b = φ F (PEqualNP.UniformTemplate.dig (L + 8 * nb) s b) ∧
          ¬ (L ≤ PEqualNP.UniformTemplate.dig (L + 8 * nb) s b ∧
              (PEqualNP.UniformTemplate.dig (L + 8 * nb) s b - L) / 8 = w) := ⟨_, rfl⟩
  have hN : 0 < L + 8 * nb := by omega
  have hdlt : ∀ s b, PEqualNP.UniformTemplate.dig (L + 8 * nb) s b < L + 8 * nb := fun s b => Nat.mod_lt _ hN

  have hstep : ∀ s t, Z s t → ∀ a v, 1 ≤ a → a ≤ r → v < L + 8 * nb →
      ∃ w F, w < nb ∧
        (∀ q, q < nb → (F (inc q 0) + F (inc q 1) + F (inc q 2) + F (inc q 3)) % 2
          = ((if q = w then 1 else 0) + (if q = w0 then 1 else 0)) % 2) ∧
        (∀ b, 1 ≤ b → b ≤ r → b ≠ a →
          PEqualNP.UniformTemplate.dig (L + 8 * nb) t b = φ F (PEqualNP.UniformTemplate.dig (L + 8 * nb) s b) ∧
          ¬ (L ≤ PEqualNP.UniformTemplate.dig (L + 8 * nb) s b ∧
              (PEqualNP.UniformTemplate.dig (L + 8 * nb) s b - L) / 8 = w)) ∧
        ¬ (L ≤ v ∧ (v - L) / 8 = w) := by
    intro s t hst a v ha har hv
    rw [hZ] at hst
    obtain ⟨_, _, w, F, hw, hpar, hpeb⟩ := hst
    by_cases hvw : L ≤ v ∧ (v - L) / 8 = w
    swap
    · exact ⟨w, F, hw, hpar, fun b hb hbr _ => hpeb b hb hbr, hvw⟩
    obtain ⟨J, hJ⟩ : ∃ J : ℕ → ℕ, ∀ u, (∃ i, i < 4 ∧ ∃ i', i' < 4 ∧ inc w i = inc u i') →
        ∃ i, i < 4 ∧ ∃ i', i' < 4 ∧ inc w i = J u ∧ inc u i' = J u := by
      have : ∀ u, ∃ j, (∃ i, i < 4 ∧ ∃ i', i' < 4 ∧ inc w i = inc u i') →
          ∃ i, i < 4 ∧ ∃ i', i' < 4 ∧ inc w i = j ∧ inc u i' = j := by
        intro u
        by_cases h : ∃ i, i < 4 ∧ ∃ i', i' < 4 ∧ inc w i = inc u i'
        · obtain ⟨i, hi, i', hi', he⟩ := h
          exact ⟨inc w i, fun _ => ⟨i, hi, i', hi', rfl, he.symm⟩⟩
        · exact ⟨0, fun h' => absurd h' h⟩
      choose J hJ using this
      exact ⟨J, hJ⟩
    have hfree : ∃ u ∈ (Finset.range nb).filter (fun u => u ≠ w ∧ ∃ i : ℕ, i < 4 ∧ ∃ i' : ℕ, i' < 4 ∧ inc w i = inc u i'),
        ∀ b ∈ (Finset.Icc 1 r).erase a,
          ¬ ((L ≤ PEqualNP.UniformTemplate.dig (L + 8 * nb) s b ∧
                (PEqualNP.UniformTemplate.dig (L + 8 * nb) s b - L) / 8 = u) ∨
             (PEqualNP.UniformTemplate.dig (L + 8 * nb) s b < L ∧
                PEqualNP.UniformTemplate.dig (L + 8 * nb) s b / 2 = J u)) := by
      by_contra hcon
      push Not at hcon
      have hchoose : ∀ u, ∃ b, u ∈ (Finset.range nb).filter (fun u => u ≠ w ∧ ∃ i : ℕ, i < 4 ∧ ∃ i' : ℕ, i' < 4 ∧ inc w i = inc u i') →
          b ∈ (Finset.Icc 1 r).erase a ∧
          ((L ≤ PEqualNP.UniformTemplate.dig (L + 8 * nb) s b ∧
                (PEqualNP.UniformTemplate.dig (L + 8 * nb) s b - L) / 8 = u) ∨
             (PEqualNP.UniformTemplate.dig (L + 8 * nb) s b < L ∧
                PEqualNP.UniformTemplate.dig (L + 8 * nb) s b / 2 = J u)) := by
        intro u
        by_cases hu : u ∈ (Finset.range nb).filter (fun u => u ≠ w ∧ ∃ i : ℕ, i < 4 ∧ ∃ i' : ℕ, i' < 4 ∧ inc w i = inc u i')
        · obtain ⟨b, hb, h⟩ := hcon u hu
          exact ⟨b, fun _ => ⟨hb, h⟩⟩
        · exact ⟨0, fun h => absurd h hu⟩
      choose f hf using hchoose
      have hle := Finset.card_le_card_of_injOn f
        (s := (Finset.range nb).filter (fun u => u ≠ w ∧ ∃ i : ℕ, i < 4 ∧ ∃ i' : ℕ, i' < 4 ∧ inc w i = inc u i'))
        (t := (Finset.Icc 1 r).erase a) (fun u hu => (hf u hu).1) (by
          intro u1 h1 u2 h2 heq
          have k1 := (hf u1 h1).2
          have k2 := (hf u2 h2).2
          rw [← heq] at k2
          rcases k1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases k2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
          · exact b1.symm.trans b2
          · omega
          · omega
          · by_contra hne12
            have hjj : J u1 = J u2 := b1.symm.trans b2
            obtain ⟨_, hu1w, hex1⟩ := Finset.mem_filter.mp h1
            obtain ⟨_, hu2w, hex2⟩ := Finset.mem_filter.mp h2
            have hu1 := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
            have hu2 := Finset.mem_range.mp (Finset.mem_filter.mp h2).1
            obtain ⟨i1, hi1, i1', hi1', e1, e1'⟩ := hJ u1 hex1
            obtain ⟨i2, hi2, i2', hi2', e2, e2'⟩ := hJ u2 hex2
            have hjlt : J u1 < ne := e1 ▸ hinc w i1 hw hi1
            have hsub : ({(w, i1), (u1, i1'), (u2, i2')} : Finset (ℕ × ℕ)) ⊆
                (Finset.range nb ×ˢ Finset.range 4).filter (fun p => inc p.1 p.2 = J u1) := by
              intro p hp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl | rfl
              · simp [hw, hi1, e1]
              · simp [hu1, hi1', e1']
              · simp [hu2, hi2', e2', hjj]
            have h3 : ({(w, i1), (u1, i1'), (u2, i2')} : Finset (ℕ × ℕ)).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair]
              · simp [hne12]
              · simp [Ne.symm hu1w, Ne.symm hu2w]
            have := Finset.card_le_card hsub
            rw [h3, hcard _ hjlt] at this
            omega)
      have h1 := hdeg w hw
      have h2 : ((Finset.Icc 1 r).erase a).card = r - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨ha, har⟩), Nat.card_Icc]; omega
      omega
    obtain ⟨u, hu, hgood⟩ := hfree
    obtain ⟨_, huw, hex⟩ := Finset.mem_filter.mp hu
    have hunb := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
    obtain ⟨i, hi, i', hi', hij, hij'⟩ := hJ u hex
    obtain ⟨j, hj⟩ : ∃ j, j = J u := ⟨_, rfl⟩
    rw [← hj] at hij hij'
    have hjne : j < ne := hij ▸ hinc w i hw hi
    have hfil : ({(w, i), (u, i')} : Finset (ℕ × ℕ)) =
        (Finset.range nb ×ˢ Finset.range 4).filter (fun p => inc p.1 p.2 = j) := by
      apply Finset.eq_of_subset_of_card_le
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · simp [hw, hi, hij]
        · simp [hunb, hi', hij']
      · rw [hcard j hjne, Finset.card_pair]
        simp [Ne.symm huw]
    have hslot : ∀ q k, q < nb → k < 4 → (inc q k = j ↔ (q = w ∧ k = i) ∨ (q = u ∧ k = i')) := by
      intro q k hq hk
      have : (q, k) ∈ ({(w, i), (u, i')} : Finset (ℕ × ℕ)) ↔ inc q k = j := by
        rw [hfil]; simp [hq, hk]
      rw [← this]
      simp [Prod.ext_iff]
    have hcount : ∀ q, q < nb →
        (if inc q 0 = j then 1 else 0) + (if inc q 1 = j then 1 else 0) + (if inc q 2 = j then 1 else 0)
          + (if inc q 3 = j then 1 else 0) = (if q = w then 1 else 0) + (if q = u then (1 : ℕ) else 0) := by
      intro q hq
      have h0 := hslot q 0 hq (by norm_num)
      have h1 := hslot q 1 hq (by norm_num)
      have h2 := hslot q 2 hq (by norm_num)
      have h3 := hslot q 3 hq (by norm_num)
      by_cases hqw : q = w
      · have hqu : q ≠ u := fun h => huw (h.symm.trans hqw)
        simp only [hqw, true_and] at h0 h1 h2 h3 hqu ⊢
        simp only [hqu, false_and, or_false] at h0 h1 h2 h3
        simp only [h0, h1, h2, h3, if_neg hqu, if_true]
        interval_cases i <;> simp
      · by_cases hqu : q = u
        · simp only [hqu] at h0 h1 h2 h3 hqw ⊢
          simp only [hqw, false_and, false_or, true_and] at h0 h1 h2 h3
          simp only [h0, h1, h2, h3, if_neg hqw, if_true]
          interval_cases i' <;> simp
        · simp only [hqw, hqu, false_and, or_self] at h0 h1 h2 h3
          simp only [h0, h1, h2, h3, if_neg hqw, if_neg hqu, if_false]
    refine ⟨u, fun e => F e + (if e = j then 1 else 0), hunb, ?_, ?_, ?_⟩
    · intro q hq
      have h1 := hpar q hq
      have h2 := hcount q hq
      dsimp only
      omega
    · intro b hb hbr hba
      have hmem : b ∈ (Finset.Icc 1 r).erase a := Finset.mem_erase.mpr ⟨hba, Finset.mem_Icc.mpr ⟨hb, hbr⟩⟩
      have hg := hgood b hmem
      rw [← hj] at hg
      obtain ⟨hpt, hpw⟩ := hpeb b hb hbr
      refine ⟨?_, fun h => hg (Or.inl h)⟩
      rw [hpt]
      rcases hrep _ (hdlt s b) with ⟨e, s0, he, hs0, hx⟩ | ⟨q, g, h, l, hq, hg2, hh, hl, hx⟩
      · have hej : e ≠ j := by
          intro h
          exact hg (Or.inr ⟨by omega, by omega⟩)
        rw [hx, hφl F e s0 he hs0, hφl _ e s0 he hs0]
        simp only [if_neg hej, Nat.add_zero]
      · have hqu : q ≠ u := fun h0 => hg (Or.inl ⟨by omega, by omega⟩)
        have hqw : q ≠ w := fun h0 => hpw ⟨by omega, by omega⟩
        have hno : ∀ k, k < 4 → inc q k ≠ j := by
          intro k hk h0
          rcases (hslot q k hq hk).mp h0 with h1 | h1
          · exact hqw h1.1
          · exact hqu h1.1
        rw [hx, hφg F q g h l hg2 hh hl, hφg _ q g h l hg2 hh hl]
        simp only [if_neg (hno (2 * g) (by omega)), if_neg (hno (2 * g + 1) (by omega)), Nat.add_zero]
    · intro h
      exact huw (h.2.symm.trans hvw.2)
  refine ⟨Z, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t h
    rw [hZ] at h
    exact ⟨h.1, h.2.1⟩
  · intro s t h a b ha har hb hbr
    rw [hZ] at h
    obtain ⟨_, _, w, F, hw, hpar, hpeb⟩ := h
    obtain ⟨pa, na⟩ := hpeb a ha har
    obtain ⟨pb, nb'⟩ := hpeb b hb hbr
    refine ⟨?_, ?_⟩
    · rw [pa, pb]
      constructor
      · intro h; rw [h]
      · intro h
        have := congrArg (φ F) h
        rwa [hφinv F _ (hdlt s a), hφinv F _ (hdlt s b)] at this
    · rw [Bool.eq_iff_iff, pa, pb, hm _ _ (hdlt s a) (hdlt s b),
        hm' _ _ (hφlt F _ (hdlt s a)) (hφlt F _ (hdlt s b)),
        htwist w _ _ (hdlt s a) (hdlt s b) na]
      exact hpres F (fun q => c q + (if q = w then 1 else 0)) (fun v => c v + (if v = w0 then 1 else 0))
        (fun q hq => by
          have := hpar q hq
          try dsimp only
          omega) _ _ (hdlt s a) (hdlt s b)
  · intro s t h a v ha har hv
    obtain ⟨w, F, hw, hpar, hpeb, hvw⟩ := hstep s t h a v ha har hv
    rw [hZ] at h
    have hFv : φ F v < L + 8 * nb := hφlt F v hv
    refine ⟨φ F v, hFv, ?_⟩
    obtain ⟨hs1, hs2⟩ := hset (L + 8 * nb) s a v ha har hv h.1
    obtain ⟨ht1, ht2⟩ := hset (L + 8 * nb) t a (φ F v) ha har hFv h.2.1
    rw [hZ]
    refine ⟨hs1, ht1, w, F, hw, hpar, ?_⟩
    intro b hb hbr
    rw [hs2 b hb, ht2 b hb]
    by_cases hba : b = a
    · simp only [if_pos hba]
      exact ⟨by trivial, hvw⟩
    · simp only [if_neg hba]
      exact hpeb b hb hbr hba
  · intro s t h a y ha har hy
    obtain ⟨w, F, hw, hpar, hpeb, hyw⟩ := hstep s t h a y ha har hy
    rw [hZ] at h
    have hFy : φ F y < L + 8 * nb := hφlt F y hy
    refine ⟨φ F y, hFy, ?_⟩
    obtain ⟨hs1, hs2⟩ := hset (L + 8 * nb) s a (φ F y) ha har hFy h.1
    obtain ⟨ht1, ht2⟩ := hset (L + 8 * nb) t a y ha har hy h.2.1
    rw [hZ]
    refine ⟨hs1, ht1, w, F, hw, hpar, ?_⟩
    intro b hb hbr
    rw [hs2 b hb, ht2 b hb]
    by_cases hba : b = a
    · simp only [if_pos hba]
      exact ⟨(hφinv F y hy).symm, fun h0 => hyw ((hφblk F y w hy).mp h0)⟩
    · simp only [if_neg hba]
      exact hpeb b hb hbr hba
  · refine ⟨0, 0, ?_⟩
    have h0 : ∀ b, PEqualNP.UniformTemplate.dig (L + 8 * nb) 0 b = 0 := by
      intro b
      unfold PEqualNP.UniformTemplate.dig
      rw [Nat.zero_div, Nat.zero_mod]
    rw [hZ]
    refine ⟨pow_pos hN _, pow_pos hN _, w0, fun _ => 0, hw0, ?_, ?_⟩
    · intro q _
      dsimp only
      omega
    · intro b _ _
      rw [h0]
      refine ⟨?_, fun h => by omega⟩
      have := hφl (fun _ => 0) 0 0 hne (by norm_num)
      simpa using this.symm
