import Mathlib

namespace PEqualNP.Outside.L_lib_25812


theorem pos_neg_of_sum_zero (s : Finset ℕ) (f : ℕ → ℚ) (h : ∑ p ∈ s, f p = 0)
    (p0 : ℕ) (hp0 : p0 ∈ s) (hne : f p0 ≠ 0) :
    (∃ p ∈ s, 0 < f p) ∧ (∃ q ∈ s, f q < 0) := by
  constructor
  · by_contra hc
    push_neg at hc
    have h2 : ∀ p ∈ s, 0 ≤ -f p := fun p hp => by linarith [hc p hp]
    have h3 : ∑ p ∈ s, -f p = 0 := by rw [Finset.sum_neg_distrib, h]; simp
    have := (Finset.sum_eq_zero_iff_of_nonneg h2).mp h3 p0 hp0
    exact hne (by linarith)
  · by_contra hc
    push_neg at hc
    have := (Finset.sum_eq_zero_iff_of_nonneg hc).mp h p0 hp0
    exact hne this

theorem kernel_vec (m n : ℕ) (hmn : m < n) (M : Matrix (Fin m) (Fin n) ℚ) :
    ∃ x : Fin n → ℚ, x ≠ 0 ∧ M.mulVec x = 0 := by
  have hk : LinearMap.ker (Matrix.mulVecLin M) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp [Module.finrank_fin_fun]
    exact hmn
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  exact ⟨x, hx0, by simpa using hx⟩

theorem n_le_m (m n : ℕ) (len : ℕ → ℕ) (lit : ℕ → ℕ → ℕ)
    (hvar : ∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → lit c p / 2 < n)
    (hcov : ∀ v : ℕ, v < n → ∃ c : ℕ, c < m ∧ ∃ p : ℕ, p < len c ∧ lit c p / 2 = v)
    (hunsat : ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < m →
      ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
        (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1)))
    (hmin : ∀ c : ℕ, c < m → ∃ A : ℕ → Bool, ∀ d : ℕ, d < m → d ≠ c →
      ∃ p : ℕ, p < len d ∧ ∃ q : ℕ, q < len d ∧
        (A (lit d p / 2) != (lit d p % 2 == 1)) ≠ (A (lit d q / 2) != (lit d q % 2 == 1))) :
    n ≤ m := by
  by_contra hlt
  push_neg at hlt
  let sg : ℕ → ℚ := fun l => if l % 2 = 1 then -1 else 1
  let M : Matrix (Fin m) (Fin n) ℚ := fun c v =>
    ∑ p ∈ Finset.range (len c.1), if lit c.1 p / 2 = v.1 then sg (lit c.1 p) else 0
  obtain ⟨x, hx0, hx⟩ := kernel_vec m n hlt M
  let X : ℕ → ℚ := fun v => if h : v < n then x ⟨v, h⟩ else 0
  have hrow : ∀ c : ℕ, c < m →
      ∑ p ∈ Finset.range (len c), sg (lit c p) * X (lit c p / 2) = 0 := by
    intro c hc
    have h1 := congrFun hx ⟨c, hc⟩
    simp only [Matrix.mulVec, dotProduct, M, Pi.zero_apply, Finset.sum_mul] at h1
    rw [Finset.sum_comm] at h1
    rw [← h1]
    apply Finset.sum_congr rfl
    intro p hp
    have hpl : p < len c := Finset.mem_range.mp hp
    have hv := hvar c hc p hpl
    rw [Finset.sum_eq_single (⟨lit c p / 2, hv⟩ : Fin n)]
    · simp [X, hv]
    · intro b _ hb
      have : ¬ (lit c p / 2 = b.1) := by
        intro h; apply hb; exact Fin.ext h.symm
      simp [this]
    · simp
  obtain ⟨v0, hv0⟩ : ∃ v0 : Fin n, x v0 ≠ 0 := by
    by_contra h; push_neg at h; exact hx0 (funext h)
  obtain ⟨c0, hc0, p0, hp0, hl0⟩ := hcov v0.1 v0.2
  obtain ⟨A', hA'⟩ := hmin c0 hc0
  let A : ℕ → Bool := fun v => if X v ≠ 0 then decide (0 < X v) else A' v
  apply hunsat
  refine ⟨A, fun c hc => ?_⟩
  by_cases htouch : ∃ p, p < len c ∧ X (lit c p / 2) ≠ 0
  · obtain ⟨p1, hp1, hX1⟩ := htouch
    have hne : sg (lit c p1) * X (lit c p1 / 2) ≠ 0 := by
      apply mul_ne_zero _ hX1
      simp only [sg]; split_ifs <;> norm_num
    obtain ⟨⟨p, hp, hpos⟩, ⟨q, hq, hneg⟩⟩ :=
      pos_neg_of_sum_zero _ _ (hrow c hc) p1 (Finset.mem_range.mpr hp1) hne
    refine ⟨p, Finset.mem_range.mp hp, q, Finset.mem_range.mp hq, ?_⟩
    have vp : (A (lit c p / 2) != (lit c p % 2 == 1)) = true := by
      simp only [sg] at hpos
      by_cases h : lit c p % 2 = 1
      · rw [if_pos h] at hpos
        have : X (lit c p / 2) < 0 := by linarith
        simp [A, h, this.ne, not_lt.mpr this.le]
      · rw [if_neg h] at hpos
        have : 0 < X (lit c p / 2) := by linarith
        simp [A, h, this.ne', this]
    have vq : (A (lit c q / 2) != (lit c q % 2 == 1)) = false := by
      simp only [sg] at hneg
      by_cases h : lit c q % 2 = 1
      · rw [if_pos h] at hneg
        have : 0 < X (lit c q / 2) := by linarith
        simp [A, h, this.ne', this]
      · rw [if_neg h] at hneg
        have : X (lit c q / 2) < 0 := by linarith
        simp [A, h, this.ne, not_lt.mpr this.le]
    rw [vp, vq]; simp
  · push_neg at htouch
    have hcc : c ≠ c0 := by
      intro h; subst h
      have h0 := htouch p0 hp0
      rw [hl0] at h0
      simp [X, v0.2] at h0
      exact hv0 h0
    obtain ⟨p, hp, q, hq, hpq⟩ := hA' c hc hcc
    refine ⟨p, hp, q, hq, ?_⟩
    have ep : A (lit c p / 2) = A' (lit c p / 2) := by simp [A, htouch p hp]
    have eq : A (lit c q / 2) = A' (lit c q / 2) := by simp [A, htouch q hq]
    rw [ep, eq]; exact hpq


theorem two_le_fl (m : ℕ) (len : ℕ → ℕ) (lit : ℕ → ℕ → ℕ) (L : ℕ) (fk fi fj : ℕ → ℕ)
    (hcl : ∀ c : ℕ, c < m → ((len c = 2 ∨ len c = 3) ∧
      (∀ p : ℕ, p < len c → (∀ q : ℕ, q < p → lit c q / 2 ≠ lit c p / 2))))
    (hpos : 0 < L)
    (hf : ∀ t : ℕ, t < L → (fk t < m ∧ fi t < len (fk t) ∧ fj t = (fi t + 1) % len (fk t) ∧
      lit (fk t) (fj t) / 2 = lit (fk ((t + 1) % L)) (fi ((t + 1) % L)) / 2)) :
    2 ≤ L := by
  by_contra h
  have hL : L = 1 := by omega
  subst hL
  obtain ⟨hk, hi, hj, he⟩ := hf 0 (by omega)
  simp only [Nat.zero_add, Nat.mod_self] at he
  obtain ⟨hlen, hd⟩ := hcl (fk 0) hk
  rw [hj] at he
  set c := fk 0
  set i := fi 0
  have hl2 : 2 ≤ len c := by omega
  by_cases hi1 : i + 1 < len c
  · rw [Nat.mod_eq_of_lt hi1] at he
    exact hd (i + 1) hi1 i (by omega) he.symm
  · have : i + 1 = len c := by omega
    rw [this, Nat.mod_self] at he
    exact hd i hi 0 (by omega) he

theorem sum_eq (m F : ℕ) (len fl : ℕ → ℕ) (fk fi : ℕ → ℕ → ℕ)
    (h3 : ∀ a : ℕ, a < F → ∀ t : ℕ, t < fl a → fk a t < m ∧ fi a t < len (fk a t))
    (h4 : ∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → ∃ a : ℕ, a < F ∧ ∃ t : ℕ, t < fl a ∧ fk a t = c ∧ fi a t = p)
    (h5 : ∀ a : ℕ, a < F → ∀ t : ℕ, t < fl a → ∀ b : ℕ, b < F → ∀ s : ℕ, s < fl b →
      fk a t = fk b s → fi a t = fi b s → (a = b ∧ t = s)) :
    ∑ a ∈ Finset.range F, fl a = ∑ c ∈ Finset.range m, len c := by
  have e1 : ((Finset.range F).sigma (fun a => Finset.range (fl a))).card = ∑ a ∈ Finset.range F, fl a := by
    rw [Finset.card_sigma]; simp
  have e2 : ((Finset.range m).sigma (fun c => Finset.range (len c))).card = ∑ c ∈ Finset.range m, len c := by
    rw [Finset.card_sigma]; simp
  rw [← e1, ← e2]
  apply Finset.card_bij (fun x _ => (⟨fk x.1 x.2, fi x.1 x.2⟩ : Σ _ : ℕ, ℕ))
  · rintro ⟨a, t⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
    exact h3 a hx.1 t hx.2
  · rintro ⟨a, t⟩ hx ⟨b, s⟩ hy hxy
    simp only [Finset.mem_sigma, Finset.mem_range] at hx hy
    simp only [Sigma.mk.injEq, heq_eq_eq] at hxy
    obtain ⟨hab, hts⟩ := h5 a hx.1 t hx.2 b hy.1 s hy.2 hxy.1 hxy.2
    subst hab; subst hts; rfl
  · rintro ⟨c, p⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_range] at hy
    obtain ⟨a, ha, t, ht, e1, e2⟩ := h4 c hy.1 p hy.2
    refine ⟨⟨a, t⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; exact ⟨ha, ht⟩
    · simp [e1, e2]

theorem arith (m n F S T t k : ℕ) (hnm : n ≤ m) (hA : 3 * F ≤ T + t) (hT : T = S)
    (hB : S + k = 3 * m) (h8 : m + n + F = S + 2) : 6 ≤ t + 2 * k := by
  omega

end PEqualNP.Outside.L_lib_25812

theorem PEqualNP.Outside.L_lib_25812 :
∀ (Cl : List (List ℕ)) (n : ℕ) (Fa : List (List (List ℕ))),
  let m : ℕ := Cl.length
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let nae : (ℕ → Bool) → ℕ → Prop := fun A c =>
    ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
      (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))
  let fl : ℕ → ℕ := fun a => (Fa.getD a []).length
  let fk : ℕ → ℕ → ℕ := fun a t => ((Fa.getD a []).getD t []).getD 0 0
  let fi : ℕ → ℕ → ℕ := fun a t => ((Fa.getD a []).getD t []).getD 1 0
  let fj : ℕ → ℕ → ℕ := fun a t => ((Fa.getD a []).getD t []).getD 2 0
  let nx : ℕ → ℕ → ℕ := fun a t => (t + 1) % fl a
  let same : ℕ → ℕ := fun a =>
    ∑ t ∈ Finset.range (fl a), (if lit (fk a t) (fi a t) % 2 = lit (fk a t) (fj a t) % 2 then (1 : ℕ) else 0)
  (∀ c : ℕ, c < m → ((len c = 2 ∨ len c = 3) ∧
     (∀ p : ℕ, p < len c → (lit c p / 2 < n ∧ (∀ q : ℕ, q < p → lit c q / 2 ≠ lit c p / 2))))) →
  (∀ v : ℕ, v < n → ∃ c : ℕ, c < m ∧ ∃ p : ℕ, p < len c ∧ lit c p / 2 = v) →
  (∀ a : ℕ, a < Fa.length → (0 < fl a ∧ (∀ t : ℕ, t < fl a →
     (fk a t < m ∧ fi a t < len (fk a t) ∧ fj a t = (fi a t + 1) % len (fk a t) ∧
      lit (fk a t) (fj a t) / 2 = lit (fk a (nx a t)) (fi a (nx a t)) / 2)))) →
  (∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → ∃ a : ℕ, a < Fa.length ∧ ∃ t : ℕ, t < fl a ∧ fk a t = c ∧ fi a t = p) →
  (∀ a : ℕ, a < Fa.length → ∀ t : ℕ, t < fl a → ∀ b : ℕ, b < Fa.length → ∀ s : ℕ, s < fl b →
     fk a t = fk b s → fi a t = fi b s → (a = b ∧ t = s)) →
  (∀ g : ℕ → ℕ → Bool,
     (∀ a : ℕ, a < Fa.length → ∀ t : ℕ, t < fl a → g (fk a t) (fj a t) = g (fk a (nx a t)) (fi a (nx a t))) →
     ∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → ∀ d : ℕ, d < m → ∀ q : ℕ, q < len d →
       lit c p / 2 = lit d q / 2 → g c p = g d q) →
  (∀ f : ℕ → Bool,
     (∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → f (lit c p / 2) = f (lit c 0 / 2)) →
     ∀ v : ℕ, v < n → f v = f 0) →
  (m + n + Fa.length = (∑ c ∈ Finset.range m, len c) + 2) →
  (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < m → nae A c) →
  (∀ c : ℕ, c < m → ∃ A : ℕ → Bool, ∀ d : ℕ, d < m → d ≠ c → nae A d) →
  6 ≤ (∑ a ∈ Finset.range Fa.length, (if fl a = 2 then (1 : ℕ) else 0)) +
      2 * (∑ c ∈ Finset.range m, (if len c = 2 then (1 : ℕ) else 0)) := by
  intro Cl n Fa m len lit nae fl fk fi fj nx same h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hnm : n ≤ m := PEqualNP.Outside.L_lib_25812.n_le_m m n len lit (fun c hc p hp => ((h1 c hc).2 p hp).1) h2 h9 h10
  have hfl : ∀ a : ℕ, a < Fa.length → 2 ≤ fl a := fun a ha =>
    PEqualNP.Outside.L_lib_25812.two_le_fl m len lit (fl a) (fk a) (fi a) (fj a)
      (fun c hc => ⟨(h1 c hc).1, fun p hp => ((h1 c hc).2 p hp).2⟩) (h3 a ha).1 (h3 a ha).2
  have hsum := PEqualNP.Outside.L_lib_25812.sum_eq m Fa.length len fl fk fi
    (fun a ha t ht => ⟨((h3 a ha).2 t ht).1, ((h3 a ha).2 t ht).2.1⟩) h4 h5
  have hA : 3 * Fa.length ≤ (∑ a ∈ Finset.range Fa.length, fl a) +
      (∑ a ∈ Finset.range Fa.length, (if fl a = 2 then (1 : ℕ) else 0)) := by
    rw [← Finset.sum_add_distrib]
    have : 3 * Fa.length = ∑ a ∈ Finset.range Fa.length, (3 : ℕ) := by simp [mul_comm]
    rw [this]
    apply Finset.sum_le_sum
    intro a ha
    have := hfl a (Finset.mem_range.mp ha)
    split_ifs <;> omega
  have hB : (∑ c ∈ Finset.range m, len c) +
      (∑ c ∈ Finset.range m, (if len c = 2 then (1 : ℕ) else 0)) = 3 * m := by
    rw [← Finset.sum_add_distrib]
    have : 3 * m = ∑ c ∈ Finset.range m, (3 : ℕ) := by simp [mul_comm]
    rw [this]
    apply Finset.sum_congr rfl
    intro c hc
    have := (h1 c (Finset.mem_range.mp hc)).1
    split_ifs <;> omega
  exact PEqualNP.Outside.L_lib_25812.arith m n Fa.length _ _ _ _ hnm hA hsum hB h8
