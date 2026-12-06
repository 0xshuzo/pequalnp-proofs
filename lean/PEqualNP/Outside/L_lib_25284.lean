import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25284_aux

theorem perm_exists {k : ℕ} (a b a0 b0 : Fin k) (hab : a ≠ b) (h0 : a0 ≠ b0) :
    ∃ σ : Equiv.Perm (Fin k), σ a = a0 ∧ σ b = b0 := by
  let τ1 : Equiv.Perm (Fin k) := Equiv.swap a a0
  have hτ1a : τ1 a = a0 := Equiv.swap_apply_left a a0
  have hb' : τ1 b ≠ a0 := by
    intro h
    apply hab
    apply τ1.injective
    rw [h, hτ1a]
  let τ2 : Equiv.Perm (Fin k) := Equiv.swap (τ1 b) b0
  refine ⟨τ1.trans τ2, ?_, ?_⟩
  · show τ2 (τ1 a) = a0
    rw [hτ1a]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hb') h0
  · show τ2 (τ1 b) = b0
    exact Equiv.swap_apply_left _ _

theorem main (n k : ℕ) (adj : Fin n → Fin n → Bool) (u v : Fin n) (huv : adj u v = true) :
    k * (k - 1) ∣ (Finset.univ.filter fun c : Fin n → Fin k =>
      ∀ u v, adj u v = true → c u ≠ c v).card := by
  set P := (Finset.univ.filter fun c : Fin n → Fin k =>
      ∀ u v, adj u v = true → c u ≠ c v) with hP
  by_cases hk : k ≤ 1
  · have hPe : P = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro c hc
      rw [hP, Finset.mem_filter] at hc
      apply hc.2 u v huv
      interval_cases k
      · exact (c u).elim0
      · exact Subsingleton.elim _ _
    rw [hPe, Finset.card_empty]
    exact dvd_zero _
  replace hk : 1 < k := by omega
  by_cases hu : u = v
  · have hPe : P = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro c hc
      rw [hP, Finset.mem_filter] at hc
      apply hc.2 u v huv
      rw [hu]
    rw [hPe, Finset.card_empty]
    exact dvd_zero _
  let D : Finset (Fin k × Fin k) := (Finset.univ : Finset (Fin k)).offDiag
  have hD : D.card = k * (k - 1) := by
    show (Finset.univ : Finset (Fin k)).offDiag.card = _
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one]
  have hmaps : ∀ ⦃c⦄, c ∈ P → (fun c : Fin n → Fin k => (c u, c v)) c ∈ D := by
    intro c hc
    rw [hP, Finset.mem_filter] at hc
    show (c u, c v) ∈ (Finset.univ : Finset (Fin k)).offDiag
    rw [Finset.mem_offDiag]
    exact ⟨Finset.mem_univ _, Finset.mem_univ _, hc.2 u v huv⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  let a0 : Fin k := ⟨0, by omega⟩
  let b0 : Fin k := ⟨1, hk⟩
  have h0 : a0 ≠ b0 := by
    intro h
    have := congrArg Fin.val h
    simp [a0, b0] at this
  have hfib : ∀ p ∈ D, (P.filter fun c => (c u, c v) = p).card =
      (P.filter fun c => (c u, c v) = (a0, b0)).card := by
    rintro ⟨a, b⟩ hp
    have hab : a ≠ b := by
      have := Finset.mem_offDiag.mp hp
      exact this.2.2
    obtain ⟨σ, hσa, hσb⟩ := perm_exists a b a0 b0 hab h0
    have hσa' : σ.symm a0 = a := by rw [Equiv.symm_apply_eq]; exact hσa.symm
    have hσb' : σ.symm b0 = b := by rw [Equiv.symm_apply_eq]; exact hσb.symm
    refine Finset.card_nbij' (fun c => fun x => σ (c x)) (fun c => fun x => σ.symm (c x))
      ?_ ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_coe, hP, Finset.mem_filter, Finset.mem_univ, true_and,
        Prod.mk.injEq] at hc ⊢
      obtain ⟨hc1, hc2, hc3⟩ := hc
      refine ⟨?_, ?_, ?_⟩
      · intro x y hxy h
        exact hc1 x y hxy (σ.injective h)
      · rw [hc2, hσa]
      · rw [hc3, hσb]
    · intro c hc
      simp only [Finset.mem_coe, hP, Finset.mem_filter, Finset.mem_univ, true_and,
        Prod.mk.injEq] at hc ⊢
      obtain ⟨hc1, hc2, hc3⟩ := hc
      refine ⟨?_, ?_, ?_⟩
      · intro x y hxy h
        exact hc1 x y hxy (σ.symm.injective h)
      · rw [hc2, hσa']
      · rw [hc3, hσb']
    · intro c _
      funext x
      simp
    · intro c _
      funext x
      simp
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hD]
  exact Dvd.intro _ rfl

end PEqualNP.Outside.L_lib_25284_aux

theorem PEqualNP.Outside.L_lib_25284 : ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool),
  (∃ u v, adj u v = true) →
  k * (k - 1) ∣ (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, adj u v = true → c u ≠ c v).card := by
  intro n k adj h
  obtain ⟨u, v, huv⟩ := h
  exact PEqualNP.Outside.L_lib_25284_aux.main n k adj u v huv
