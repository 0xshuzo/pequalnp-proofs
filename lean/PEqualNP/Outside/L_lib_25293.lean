import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_25293_aux

open Polynomial

def P (n j : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → Fin j) : Prop :=
  (∀ u v, adj u v = true → c u ≠ c v) ∧ ∀ x : Fin j, ∃ u, c u = x

abbrev S (n j : ℕ) (adj : Fin n → Fin n → Bool) := {c : Fin n → Fin j // P n j adj c}

instance act (n j : ℕ) (adj : Fin n → Fin n → Bool) : MulAction (Equiv.Perm (Fin j)) (S n j adj) where
  smul σ c := ⟨fun u => σ (c.1 u), by
    obtain ⟨h1, h2⟩ := c.2
    refine ⟨fun u v h e => h1 u v h (σ.injective e), fun x => ?_⟩
    obtain ⟨u, hu⟩ := h2 (σ.symm x)
    exact ⟨u, by simp [hu]⟩⟩
  one_smul c := Subtype.ext rfl
  mul_smul σ τ c := Subtype.ext rfl

theorem stab (n j : ℕ) (adj : Fin n → Fin n → Bool) (c : S n j adj) :
    MulAction.stabilizer (Equiv.Perm (Fin j)) c = ⊥ := by
  ext σ
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
  constructor
  · intro h
    ext x
    obtain ⟨u, hu⟩ := c.2.2 x
    have e := congrArg (fun d : S n j adj => d.1 u) h
    change σ (c.1 u) = c.1 u at e
    rw [hu] at e
    exact congrArg Fin.val e
  · rintro rfl
    exact one_smul _ _

theorem card_orbit (n j : ℕ) (adj : Fin n → Fin n → Bool) (c : S n j adj) :
    Nat.card (MulAction.orbit (Equiv.Perm (Fin j)) c) = Nat.factorial j := by
  rw [Nat.card_coe_set_eq, ← MulAction.index_stabilizer, stab, Subgroup.index_bot, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

theorem main (n j : ℕ) (adj : Fin n → Fin n → Bool) : Nat.factorial j ∣ Nat.card (S n j adj) := by
  classical
  rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits (Equiv.Perm (Fin j)) (S n j adj)), Nat.card_sigma]
  exact Finset.dvd_sum fun ω _ => by rw [card_orbit]

def sc (n j : ℕ) (adj : Fin n → Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun c : Fin n → Fin j => (∀ u v, adj u v = true → c u ≠ c v) ∧ ∀ x : Fin j, ∃ u, c u = x).card

theorem dvd (n j : ℕ) (adj : Fin n → Fin n → Bool) : Nat.factorial j ∣ sc n j adj := by
  classical
  have h := main n j adj
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  unfold sc
  convert h using 3
  exact Iff.rfl

theorem sc_zero (n j : ℕ) (adj : Fin n → Fin n → Bool) (hj : n < j) : sc n j adj = 0 := by
  unfold sc
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro c - ⟨-, h⟩
  have := Fintype.card_le_of_surjective c h
  simp only [Fintype.card_fin] at this
  omega

theorem fiber (n k : ℕ) (adj : Fin n → Fin n → Bool) (T : Finset (Fin k)) :
    sc n T.card adj =
      (Finset.univ.filter fun c : Fin n → Fin k =>
        (∀ u v, adj u v = true → c u ≠ c v) ∧ Finset.univ.image c = T).card := by
  unfold sc
  apply Finset.card_bij (fun c _ => fun u => T.orderEmbOfFin rfl (c u))
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    refine ⟨fun u v h e => hc.1 u v h ((T.orderEmbOfFin rfl).injective e), ?_⟩
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, rfl⟩
      exact Finset.orderEmbOfFin_mem _ _ _
    · intro hx
      have hx' : x ∈ Set.range (T.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact hx
      obtain ⟨y, rfl⟩ := hx'
      obtain ⟨u, hu⟩ := hc.2 y
      exact ⟨u, by rw [hu]⟩
  · intro c1 _ c2 _ h
    funext u
    exact (T.orderEmbOfFin rfl).injective (congrFun h u)
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    have hmem : ∀ u, d u ∈ T := fun u => by
      rw [← hd.2]
      exact Finset.mem_image_of_mem d (Finset.mem_univ u)
    have key : ∀ u, T.orderEmbOfFin rfl ((T.orderIsoOfFin rfl).symm ⟨d u, hmem u⟩) = d u := by
      intro u
      rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    refine ⟨fun u => (T.orderIsoOfFin rfl).symm ⟨d u, hmem u⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun u v h e => hd.1 u v h ?_, fun x => ?_⟩
      · rw [← key u, ← key v, e]
      · have hx : T.orderEmbOfFin rfl x ∈ Finset.univ.image d := by
          rw [hd.2]
          exact Finset.orderEmbOfFin_mem _ _ _
        obtain ⟨u, -, hu⟩ := Finset.mem_image.1 hx
        refine ⟨u, (T.orderEmbOfFin rfl).injective ?_⟩
        rw [key u, hu]
    · funext u
      exact key u

theorem count (n k : ℕ) (adj : Fin n → Fin n → Bool) :
    (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, adj u v = true → c u ≠ c v).card =
      ∑ j ∈ Finset.range (n + 1), k.choose j * sc n j adj := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun c : Fin n → Fin k => Finset.univ.image c)
    (t := (Finset.univ : Finset (Fin k)).powerset) (fun c _ => Finset.mem_powerset.2 (Finset.subset_univ _))]
  simp only [Finset.filter_filter]
  rw [Finset.sum_congr rfl (fun T _ => (fiber n k adj T).symm)]
  rw [Finset.sum_powerset_apply_card (fun m => sc n m adj)]
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h1 : ∑ j ∈ Finset.range (k + 1), k.choose j * sc n j adj =
      ∑ j ∈ Finset.range (n + k + 1), k.choose j * sc n j adj := by
    apply Finset.sum_subset
    · intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    · intro j hj hj'
      simp only [Finset.mem_range] at hj hj'
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  have h2 : ∑ j ∈ Finset.range (n + 1), k.choose j * sc n j adj =
      ∑ j ∈ Finset.range (n + k + 1), k.choose j * sc n j adj := by
    apply Finset.sum_subset
    · intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    · intro j hj hj'
      simp only [Finset.mem_range] at hj hj'
      rw [sc_zero n j adj (by omega), mul_zero]
  rw [h1, h2]

theorem final (n : ℕ) (adj : Fin n → Fin n → Bool) : ∃ a : ℕ → ℤ, ∀ k : ℕ,
    (((Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, adj u v = true → c u ≠ c v).card : ℕ) : ℤ) =
    ∑ i ∈ Finset.range (n + 1), a i * (k : ℤ) ^ i := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℕ, ∀ j, sc n j adj = Nat.factorial j * t j :=
    ⟨fun j => sc n j adj / Nat.factorial j, fun j => (Nat.mul_div_cancel' (dvd n j adj)).symm⟩
  let p : ℤ[X] := ∑ j ∈ Finset.range (n + 1), C (t j : ℤ) * descPochhammer ℤ j
  have hdeg : p.natDegree < n + 1 := by
    apply Nat.lt_succ_of_le
    apply natDegree_sum_le_of_forall_le
    intro j hj
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [descPochhammer_natDegree]
    simp only [Finset.mem_range] at hj
    omega
  refine ⟨fun i => p.coeff i, fun k => ?_⟩
  rw [← eval_eq_sum_range' hdeg, count n k adj]
  simp only [p, eval_finsetSum, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ht j, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  ring

end PEqualNP.Outside.L_lib_25293_aux

theorem PEqualNP.Outside.L_lib_25293 :
∀ (n : ℕ) (adj : Fin n → Fin n → Bool), ∃ a : ℕ → ℤ, ∀ k : ℕ,
  (((Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, adj u v = true → c u ≠ c v).card : ℕ) : ℤ) =
  ∑ i ∈ Finset.range (n + 1), a i * (k : ℤ) ^ i := by
  intro n adj
  exact PEqualNP.Outside.L_lib_25293_aux.final n adj
