import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26092

theorem pos_neg_of_sum_zero {s : Finset ℕ} {t : ℕ → ℚ} (h : ∑ p ∈ s, t p = 0)
    {p0 : ℕ} (hp0 : p0 ∈ s) (ht : t p0 ≠ 0) :
    (∃ p ∈ s, 0 < t p) ∧ (∃ q ∈ s, t q < 0) := by
  constructor
  · by_contra hc
    push Not at hc
    have := (Finset.sum_eq_zero_iff_of_nonpos hc).1 h p0 hp0
    exact ht this
  · by_contra hc
    push Not at hc
    have := (Finset.sum_eq_zero_iff_of_nonneg hc).1 h p0 hp0
    exact ht this

theorem key (m : ℕ) (len : ℕ → ℕ) (lit : ℕ → ℕ → ℕ) (U : Finset ℕ)
    (hcov : ∀ v ∈ U, ∃ c, c < m ∧ ∃ p, p < len c ∧ lit c p / 2 = v)
    (hunsat : ¬ ∃ A : ℕ → Bool, ∀ c, c < m → ∃ p, p < len c ∧ ∃ q, q < len c ∧
      (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1)))
    (hmin : ∀ c, c < m → ∃ A : ℕ → Bool, ∀ d, d < m → d ≠ c → ∃ p, p < len d ∧ ∃ q, q < len d ∧
      (A (lit d p / 2) != (lit d p % 2 == 1)) ≠ (A (lit d q / 2) != (lit d q % 2 == 1))) :
    U.card ≤ ((Finset.range m).filter
      (fun c => ∃ p ∈ Finset.range (len c), lit c p / 2 ∈ U)).card := by
  by_contra hlt
  push Not at hlt
  set S := (Finset.range m).filter (fun c => ∃ p ∈ Finset.range (len c), lit c p / 2 ∈ U)
    with hS
  let sg : ℕ → ℚ := fun l => if l % 2 = 1 then -1 else 1
  let V : ℕ → (S → ℚ) := fun u c =>
    ∑ p ∈ Finset.range (len c.1), if lit c.1 p / 2 = u then sg (lit c.1 p) else 0
  have hnli : ¬ LinearIndependent ℚ (fun u : U => V u.1) := by
    intro h
    have h2 := h.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card] at h2
    simp only [Fintype.card_coe] at h2
    omega
  rw [Fintype.not_linearIndependent_iff] at hnli
  obtain ⟨g, hg, u0, hu0⟩ := hnli
  let y : ℕ → ℚ := fun w => if h : w ∈ U then g ⟨w, h⟩ else 0
  have hy0 : ∀ w, w ∉ U → y w = 0 := by
    intro w hw
    simp [y, hw]
  have hsg : ∀ l, sg l ≠ 0 := by
    intro l
    simp only [sg]
    split_ifs <;> norm_num
  have hsum : ∀ c, c < m →
      ∑ p ∈ Finset.range (len c), sg (lit c p) * y (lit c p / 2) = 0 := by
    intro c hc
    by_cases hcS : c ∈ S
    · have h1 := congrFun hg ⟨c, hcS⟩
      rw [Finset.sum_apply] at h1
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, V] at h1
      rw [← h1]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hv : lit c p / 2 ∈ U
      · rw [Finset.sum_eq_single (⟨lit c p / 2, hv⟩ : U)]
        · simp [y, hv, mul_comm]
        · intro b _ hb
          have : lit c p / 2 ≠ b.1 := by
            intro he
            apply hb
            exact Subtype.ext he.symm
          simp [this]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · rw [hy0 _ hv, mul_zero]
        symm
        apply Finset.sum_eq_zero
        intro b _
        have : lit c p / 2 ≠ b.1 := by
          intro he
          apply hv
          rw [he]
          exact b.2
        simp [this]
    · apply Finset.sum_eq_zero
      intro p hp
      have : lit c p / 2 ∉ U := by
        intro hv
        apply hcS
        rw [hS, Finset.mem_filter]
        exact ⟨Finset.mem_range.2 hc, p, hp, hv⟩
      rw [hy0 _ this, mul_zero]
  obtain ⟨c0, hc0, p0, hp0, hv0⟩ := hcov u0.1 u0.2
  obtain ⟨A', hA'⟩ := hmin c0 hc0
  let A : ℕ → Bool := fun v => if 0 < y v then true else if y v < 0 then false else A' v
  apply hunsat
  refine ⟨A, fun d hd => ?_⟩
  by_cases hz : ∀ p, p < len d → y (lit d p / 2) = 0
  · have hdc : d ≠ c0 := by
      rintro rfl
      have := hz p0 hp0
      rw [hv0] at this
      simp only [y, u0.2, dite_true] at this
      exact hu0 this
    obtain ⟨p, hp, q, hq, hpq⟩ := hA' d hd hdc
    have hA : ∀ r, r < len d → A (lit d r / 2) = A' (lit d r / 2) := by
      intro r hr
      simp [A, hz r hr]
    exact ⟨p, hp, q, hq, by rw [hA p hp, hA q hq]; exact hpq⟩
  · push Not at hz
    obtain ⟨p1, hp1, hy1⟩ := hz
    have hne : sg (lit d p1) * y (lit d p1 / 2) ≠ 0 := mul_ne_zero (hsg _) hy1
    obtain ⟨⟨p, hp, hpos⟩, ⟨q, hq, hneg⟩⟩ :=
      pos_neg_of_sum_zero (hsum d hd) (Finset.mem_range.2 hp1) hne
    have hT : ∀ r, 0 < sg (lit d r) * y (lit d r / 2) →
        (A (lit d r / 2) != (lit d r % 2 == 1)) = true := by
      intro r hr
      by_cases hodd : lit d r % 2 = 1
      · simp only [sg, hodd, ite_true] at hr
        have : y (lit d r / 2) < 0 := by linarith
        have h' : ¬ 0 < y (lit d r / 2) := by linarith
        simp [A, h', this, hodd]
      · simp only [sg, hodd, ite_false, one_mul] at hr
        simp [A, hr, hodd]
    have hF : ∀ r, sg (lit d r) * y (lit d r / 2) < 0 →
        (A (lit d r / 2) != (lit d r % 2 == 1)) = false := by
      intro r hr
      by_cases hodd : lit d r % 2 = 1
      · simp only [sg, hodd, ite_true] at hr
        have : 0 < y (lit d r / 2) := by linarith
        simp [A, this, hodd]
      · simp only [sg, hodd, ite_false, one_mul] at hr
        have h' : ¬ 0 < y (lit d r / 2) := by linarith
        simp [A, h', hr, hodd]
    refine ⟨p, Finset.mem_range.1 hp, q, Finset.mem_range.1 hq, ?_⟩
    rw [hT p hpos, hF q hneg]
    simp

end PEqualNP.Outside.L_lib_26092

theorem PEqualNP.Outside.L_lib_26092 : (∀ (Cl : List (List ℕ)) (n : ℕ) (U : Finset ℕ),
  let m : ℕ := Cl.length
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let nae : (ℕ → Bool) → ℕ → Prop := fun A c =>
    ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
      (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))
  (∀ v : ℕ, v < n → ∃ c : ℕ, c < m ∧ ∃ p : ℕ, p < len c ∧ lit c p / 2 = v) →
  (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < m → nae A c) →
  (∀ c : ℕ, c < m → ∃ A : ℕ → Bool, ∀ d : ℕ, d < m → d ≠ c → nae A d) →
  U ⊆ Finset.range n →
  U.card ≤ ((Finset.range m).filter (fun c => ∃ p ∈ Finset.range (len c), lit c p / 2 ∈ U)).card) := by
  intro Cl n U m len lit nae hcov hunsat hmin hU
  exact PEqualNP.Outside.L_lib_26092.key m len lit U
    (fun v hv => hcov v (Finset.mem_range.1 (hU hv))) hunsat hmin
