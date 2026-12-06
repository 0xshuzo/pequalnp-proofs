import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_844_aux

def turanNum (N r : ℕ) : ℕ :=
  N * (N - 1) / 2 - (N % r) * ((N / r + 1) * (N / r) / 2) -
    (r - N % r) * ((N / r) * (N / r - 1) / 2)

theorem even_mul_pred (n : ℕ) : 2 ∣ n * (n - 1) := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨k * (n - 1), ?_⟩; rw [hk]; ring
  · refine ⟨n * k, ?_⟩
    have : n - 1 = 2 * k := by omega
    rw [this]; ring

theorem even_succ_mul (n : ℕ) : 2 ∣ (n + 1) * n := by
  have h := even_mul_pred (n + 1)
  simpa using h

theorem two_mul_turanNum_int (N r : ℕ) (hr : 1 ≤ r) :
    2 * (turanNum N r : ℤ) =
      (N : ℤ) ^ 2 - (N % r : ℕ) * ((N / r : ℕ) + 1 : ℤ) ^ 2 -
        ((r - N % r : ℕ) : ℤ) * ((N / r : ℕ) : ℤ) ^ 2 := by
  set q := N / r with hqdef
  set rem := N % r with hremdef
  have hdiv : r * q + rem = N := by
    have := Nat.div_add_mod N r
    omega
  have hrem_lt : rem < r := Nat.mod_lt N (by omega)
  have h1 : 2 * (N * (N - 1) / 2) = N * (N - 1) := Nat.mul_div_cancel' (even_mul_pred N)
  have h2 : 2 * ((q + 1) * q / 2) = (q + 1) * q := Nat.mul_div_cancel' (even_succ_mul q)
  have h3 : 2 * (q * (q - 1) / 2) = q * (q - 1) := Nat.mul_div_cancel' (even_mul_pred q)
  have hsum_le : rem * ((q + 1) * q / 2) + (r - rem) * (q * (q - 1) / 2) ≤ N * (N - 1) / 2 := by
    have h2le : rem * ((q + 1) * q) + (r - rem) * (q * (q - 1)) ≤ N * (N - 1) := by
      have hle_z : (rem : ℤ) * ((q : ℤ) + 1) * (q : ℤ) + ((r - rem : ℕ) : ℤ) * (q : ℤ) * ((q : ℤ) - 1) ≤
          (N : ℤ) * ((N : ℤ) - 1) := by
        have hrem_z : ((r - rem : ℕ) : ℤ) = (r : ℤ) - (rem : ℤ) := by
          exact_mod_cast Nat.cast_sub (le_of_lt hrem_lt)
        have hN_z : (N : ℤ) = (r : ℤ) * (q : ℤ) + (rem : ℤ) := by exact_mod_cast hdiv.symm
        rw [hrem_z, hN_z]
        have hdiff : ((r : ℤ) * q + rem) * ((r : ℤ) * q + rem - 1) -
            ((rem : ℤ) * (q + 1) * q + ((r : ℤ) - rem) * q * (q - 1)) =
            (r : ℤ) * ((r : ℤ) - 1) * (q : ℤ) ^ 2 + 2 * ((r : ℤ) - 1) * (rem : ℤ) * (q : ℤ) +
              (rem : ℤ) * ((rem : ℤ) - 1) := by ring
        have hr1 : (1 : ℤ) ≤ r := by exact_mod_cast hr
        have hr0 : (0 : ℤ) ≤ (r : ℤ) - 1 := by linarith
        have h1nn : (0 : ℤ) ≤ (r : ℤ) * ((r : ℤ) - 1) * (q : ℤ) ^ 2 := by positivity
        have h2nn : (0 : ℤ) ≤ 2 * ((r : ℤ) - 1) * (rem : ℤ) * (q : ℤ) := by positivity
        have hrr : (0 : ℤ) ≤ (rem : ℤ) * ((rem : ℤ) - 1) := by
          by_cases h0 : rem = 0
          · simp [h0]
          · have : (1 : ℤ) ≤ rem := by exact_mod_cast (by omega : 1 ≤ rem)
            nlinarith
        linarith
      have hcast : ((rem * ((q + 1) * q) + (r - rem) * (q * (q - 1)) : ℕ) : ℤ) ≤ ((N * (N - 1) : ℕ) : ℤ) := by
        push_cast
        rw [show (q : ℤ) * ((q - 1 : ℕ) : ℤ) = (q : ℤ) * ((q : ℤ) - 1) by
              cases q <;> simp,
            show (N : ℤ) * ((N - 1 : ℕ) : ℤ) = (N : ℤ) * ((N : ℤ) - 1) by
              cases N <;> simp]
        linarith
      exact_mod_cast hcast
    have hmul_le : 2 * (rem * ((q + 1) * q / 2) + (r - rem) * (q * (q - 1) / 2)) ≤ 2 * (N * (N - 1) / 2) := by
      calc 2 * (rem * ((q + 1) * q / 2) + (r - rem) * (q * (q - 1) / 2))
          = rem * (2 * ((q + 1) * q / 2)) + (r - rem) * (2 * (q * (q - 1) / 2)) := by ring
        _ = rem * ((q + 1) * q) + (r - rem) * (q * (q - 1)) := by rw [h2, h3]
        _ ≤ N * (N - 1) := h2le
        _ = 2 * (N * (N - 1) / 2) := h1.symm
    omega
  have ht : turanNum N r + rem * ((q + 1) * q / 2) + (r - rem) * (q * (q - 1) / 2) = N * (N - 1) / 2 := by
    unfold turanNum
    rw [← hqdef, ← hremdef]
    omega
  have h2t : 2 * turanNum N r + rem * ((q + 1) * q) + (r - rem) * (q * (q - 1)) = N * (N - 1) := by
    have := congrArg (2 * ·) ht
    calc 2 * turanNum N r + rem * ((q + 1) * q) + (r - rem) * (q * (q - 1))
        = 2 * turanNum N r + rem * (2 * ((q + 1) * q / 2)) + (r - rem) * (2 * (q * (q - 1) / 2)) := by
            rw [h2, h3]
      _ = 2 * (turanNum N r + rem * ((q + 1) * q / 2) + (r - rem) * (q * (q - 1) / 2)) := by ring
      _ = 2 * (N * (N - 1) / 2) := this
      _ = N * (N - 1) := h1
  have h2tz : (2 * (turanNum N r : ℤ)) + (rem : ℤ) * ((q : ℤ) + 1) * (q : ℤ) +
      ((r - rem : ℕ) : ℤ) * ((q : ℤ) * ((q : ℤ) - 1)) = (N : ℤ) * ((N : ℤ) - 1) := by
    have hc : ((2 * turanNum N r + rem * ((q + 1) * q) + (r - rem) * (q * (q - 1)) : ℕ) : ℤ) =
        ((N * (N - 1) : ℕ) : ℤ) := by exact_mod_cast h2t
    push_cast at hc
    have hqsub : (q : ℤ) * ((q - 1 : ℕ) : ℤ) = (q : ℤ) * ((q : ℤ) - 1) := by
      cases q <;> simp
    have hNsub : (N : ℤ) * ((N - 1 : ℕ) : ℤ) = (N : ℤ) * ((N : ℤ) - 1) := by
      cases N <;> simp
    rw [hqsub, hNsub] at hc
    linarith
  have hrem_z : ((r - rem : ℕ) : ℤ) = (r : ℤ) - (rem : ℤ) := by
    exact_mod_cast Nat.cast_sub (le_of_lt hrem_lt)
  have hN_z : (N : ℤ) = (r : ℤ) * (q : ℤ) + (rem : ℤ) := by exact_mod_cast hdiv.symm
  rw [hrem_z] at h2tz ⊢
  nlinarith

theorem int_le_sq (x : ℤ) : x ≤ x ^ 2 := by
  by_cases h : x ≤ 0
  · nlinarith
  · have h1 : 1 ≤ x := by omega
    nlinarith

theorem turan_imbalance_ge (N r : ℕ) (hr : 1 ≤ r) (p : Fin r → ℕ)
    (hsum : ∑ i : Fin r, p i = N) (i0 : Fin r) :
    2 * (((N / r : ℕ) : ℤ) - (p i0 : ℤ)) ≤
      2 * (turanNum N r : ℤ) - ((N : ℤ) ^ 2 - ∑ i : Fin r, (p i : ℤ) ^ 2) := by
  set q : ℤ := ((N / r : ℕ) : ℤ) with hqdef
  set rem : ℤ := ((N % r : ℕ) : ℤ) with hremdef
  have hrem_lt : N % r < r := Nat.mod_lt N (by omega)
  have hdiv : (r : ℤ) * q + rem = (N : ℤ) := by
    have := Nat.div_add_mod N r
    rw [hqdef, hremdef]
    exact_mod_cast this
  let δ : Fin r → ℤ := fun i => (p i : ℤ) - q
  have hsum_δ : ∑ i : Fin r, δ i = rem := by
    have h1 : ∑ i : Fin r, (p i : ℤ) = (N : ℤ) := by exact_mod_cast hsum
    simp only [δ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, h1]
    linarith
  have hsq_id : ∑ i : Fin r, (p i : ℤ) ^ 2 =
      (r : ℤ) * q ^ 2 + 2 * q * rem + ∑ i : Fin r, (δ i) ^ 2 := by
    have hpt : ∀ i : Fin r, (p i : ℤ) ^ 2 = q ^ 2 + 2 * q * δ i + (δ i) ^ 2 := by
      intro i; dsimp only [δ]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, hsum_δ]
  have ht_id : 2 * (turanNum N r : ℤ) - ((N : ℤ) ^ 2 - ∑ i : Fin r, (p i : ℤ) ^ 2) =
      (∑ i : Fin r, (δ i) ^ 2) - rem := by
    rw [two_mul_turanNum_int N r hr, hsq_id]
    have hrem_z : ((r - N % r : ℕ) : ℤ) = (r : ℤ) - rem := by
      rw [hremdef]
      exact Nat.cast_sub (le_of_lt hrem_lt)
    rw [hrem_z, ← hqdef, ← hremdef]
    ring
  rw [ht_id]
  have hsum_lb : (∑ i : Fin r, δ i) + ((δ i0) ^ 2 - δ i0) ≤ ∑ i : Fin r, (δ i) ^ 2 := by
    have h1 : ∑ i ∈ Finset.univ.erase i0, δ i ≤ ∑ i ∈ Finset.univ.erase i0, (δ i) ^ 2 :=
      Finset.sum_le_sum fun i _ => int_le_sq (δ i)
    have h2 := Finset.add_sum_erase Finset.univ (fun i => δ i) (Finset.mem_univ i0)
    have h3 := Finset.add_sum_erase Finset.univ (fun i => (δ i) ^ 2) (Finset.mem_univ i0)
    linarith
  rw [hsum_δ] at hsum_lb
  have hd : 2 * (q - (p i0 : ℤ)) ≤ (δ i0) ^ 2 - δ i0 := by
    have hdef : δ i0 = (p i0 : ℤ) - q := rfl
    rw [hdef]
    have hstep := int_le_sq (q - (p i0 : ℤ))
    nlinarith
  linarith

theorem max_deg_ge_two_r_add_one (N r Δ : ℕ) (hr : 1 ≤ r) (hN : 2 * (r + 1) + 1 ≤ N)
    (hturan : 2 * (turanNum N (r + 1) : ℤ) + 4 ≤ (N : ℤ) * (Δ : ℤ) + 2 * ((N / (r + 1) : ℕ) : ℤ)) :
    2 * r + 1 ≤ Δ := by
  by_contra hlt
  have hΔ : (Δ : ℤ) ≤ 2 * (r : ℤ) := by exact_mod_cast (by omega : Δ ≤ 2 * r)
  set q := N / (r + 1) with hqdef
  set rem := N % (r + 1) with hremdef
  have hdiv : (r + 1) * q + rem = N := by
    have := Nat.div_add_mod N (r + 1); omega
  have hrem_lt : rem < r + 1 := Nat.mod_lt N (by omega)
  have hq2 : 2 ≤ q := by
    have : 2 * (r + 1) ≤ N := by omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hrem_if_2 : q = 2 → 1 ≤ rem := by intro hq; rw [hq] at hdiv; omega
  have h2t := two_mul_turanNum_int N (r + 1) (by omega)
  have hrem_z : ((r + 1 - rem : ℕ) : ℤ) = (r : ℤ) + 1 - (rem : ℤ) := by
    exact_mod_cast Nat.cast_sub (le_of_lt hrem_lt)
  have hN_z : (N : ℤ) = ((r : ℤ) + 1) * (q : ℤ) + (rem : ℤ) := by exact_mod_cast hdiv.symm
  rw [← hqdef, ← hremdef, hrem_z] at h2t
  have hpoly : 2 * (turanNum N (r + 1) : ℤ) + 4 - ((N : ℤ) * (2 * (r : ℤ)) + 2 * (q : ℤ)) =
      ((r : ℤ) * ((r : ℤ) + 1) * (q : ℤ) - 2) * ((q : ℤ) - 2) +
      2 * (r : ℤ) * (rem : ℤ) * ((q : ℤ) - 1) + (rem : ℤ) * ((rem : ℤ) - 1) := by
    rw [h2t, hN_z]; ring
  have hpos : (0 : ℤ) < 2 * (turanNum N (r + 1) : ℤ) + 4 - ((N : ℤ) * (2 * (r : ℤ)) + 2 * (q : ℤ)) := by
    rw [hpoly]
    have hr1 : (1 : ℤ) ≤ r := by exact_mod_cast hr
    have hrem0 : (0 : ℤ) ≤ rem := by positivity
    have hrr : (0 : ℤ) ≤ (rem : ℤ) * ((rem : ℤ) - 1) := by
      by_cases h0 : rem = 0
      · simp [h0]
      · have : (1 : ℤ) ≤ rem := by exact_mod_cast (by omega : 1 ≤ rem)
        nlinarith
    by_cases hqeq : q = 2
    · have hrem1 : (1 : ℤ) ≤ rem := by exact_mod_cast hrem_if_2 hqeq
      have hqz : (q : ℤ) = 2 := by exact_mod_cast hqeq
      rw [hqz]; nlinarith
    · have hq3 : (3 : ℤ) ≤ q := by exact_mod_cast (by omega : 3 ≤ q)
      have hr2 : (2 : ℤ) ≤ (r : ℤ) * ((r : ℤ) + 1) := by
        calc (2 : ℤ) = 1 * 2 := by norm_num
          _ ≤ (r : ℤ) * ((r : ℤ) + 1) := mul_le_mul hr1 (by linarith) (by norm_num) (by linarith)
      have hrq : (6 : ℤ) ≤ (r : ℤ) * ((r : ℤ) + 1) * (q : ℤ) := by
        calc (6 : ℤ) = 2 * 3 := by norm_num
          _ ≤ ((r : ℤ) * ((r : ℤ) + 1)) * (q : ℤ) := mul_le_mul hr2 hq3 (by norm_num) (by linarith)
      have ht1 : (4 : ℤ) ≤ ((r : ℤ) * ((r : ℤ) + 1) * (q : ℤ) - 2) * ((q : ℤ) - 2) := by
        calc (4 : ℤ) = 4 * 1 := by norm_num
          _ ≤ ((r : ℤ) * ((r : ℤ) + 1) * (q : ℤ) - 2) * ((q : ℤ) - 2) :=
              mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
      have hq1 : (0 : ℤ) ≤ (q : ℤ) - 1 := by linarith
      have ht2 : (0 : ℤ) ≤ 2 * (r : ℤ) * (rem : ℤ) * ((q : ℤ) - 1) := by positivity
      linarith
  have hN0 : (0 : ℤ) ≤ N := by positivity
  have hmul : (N : ℤ) * (Δ : ℤ) ≤ (N : ℤ) * (2 * (r : ℤ)) :=
    mul_le_mul_of_nonneg_left hΔ hN0
  linarith

def ordEdges {V : Type*} [Fintype V] (adj : V → V → Prop) [DecidableRel adj] : Finset (V × V) :=
  Finset.univ.filter fun p => adj p.1 p.2

def deg {V : Type*} [Fintype V] (adj : V → V → Prop) [DecidableRel adj] (v : V) : ℕ :=
  (Finset.univ.filter fun u => adj v u).card

theorem card_ordEdges_eq_sum_deg {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] :
    (ordEdges adj).card = ∑ v : V, deg adj v := by
  unfold ordEdges deg
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.card_filter]

theorem ordEdges_symm_card {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (hsym : Symmetric adj)
    (A B : Finset V) :
    (Finset.univ.filter fun p : V × V => p.1 ∈ A ∧ p.2 ∈ B ∧ adj p.1 p.2).card =
      (Finset.univ.filter fun p : V × V => p.1 ∈ B ∧ p.2 ∈ A ∧ adj p.1 p.2).card := by
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.2.1, hp.1, hsym hp.2.2⟩
  · intro p1 _ p2 _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨(p.2, p.1), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hp.2.1, hp.1, hsym hp.2.2⟩

theorem ordEdges_split_partition {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (hsym : Symmetric adj)
    (A : Finset V) :
    ((ordEdges adj).card : ℤ) +
      ((Finset.univ.filter fun p : V × V => p.1 ∉ A ∧ p.2 ∉ A ∧ adj p.1 p.2).card : ℤ) =
    ((Finset.univ.filter fun p : V × V => p.1 ∈ A ∧ p.2 ∈ A ∧ adj p.1 p.2).card : ℤ) +
      2 * (∑ x ∈ Aᶜ, (deg adj x : ℤ)) := by
  have h1 : (ordEdges adj).card =
      (Finset.univ.filter fun p : V × V => p.1 ∈ A ∧ p.2 ∈ A ∧ adj p.1 p.2).card +
      (Finset.univ.filter fun p : V × V => p.1 ∈ A ∧ p.2 ∉ A ∧ adj p.1 p.2).card +
      (Finset.univ.filter fun p : V × V => p.1 ∉ A ∧ p.2 ∈ A ∧ adj p.1 p.2).card +
      (Finset.univ.filter fun p : V × V => p.1 ∉ A ∧ p.2 ∉ A ∧ adj p.1 p.2).card := by
    unfold ordEdges
    simp only [Finset.card_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.2 ∈ A <;> by_cases h3 : adj p.1 p.2 <;>
      simp [h1, h2, h3]
  have hAB : (Finset.univ.filter fun p : V × V => p.1 ∈ A ∧ p.2 ∉ A ∧ adj p.1 p.2).card =
      (Finset.univ.filter fun p : V × V => p.1 ∉ A ∧ p.2 ∈ A ∧ adj p.1 p.2).card := by
    have h := ordEdges_symm_card adj hsym A Aᶜ
    simpa [Finset.mem_compl] using h
  have hsumB : ∑ x ∈ Aᶜ, deg adj x =
      (Finset.univ.filter fun p : V × V => p.1 ∉ A ∧ p.2 ∈ A ∧ adj p.1 p.2).card +
      (Finset.univ.filter fun p : V × V => p.1 ∉ A ∧ p.2 ∉ A ∧ adj p.1 p.2).card := by
    simp only [deg, Finset.card_filter, Fintype.sum_prod_type]
    rw [← Finset.sum_add_distrib]
    have hstep : ∀ x : V,
        (∑ y : V, if x ∉ A ∧ y ∈ A ∧ adj x y then 1 else 0) +
        (∑ y : V, if x ∉ A ∧ y ∉ A ∧ adj x y then 1 else 0) =
        if x ∈ Aᶜ then ∑ y : V, if adj x y then 1 else 0 else 0 := by
      intro x
      rw [← Finset.sum_add_distrib]
      by_cases hx : x ∈ A
      · simp [hx]
      · simp only [Finset.mem_compl, hx, not_false_eq_true, ite_true]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : y ∈ A <;> by_cases ha : adj x y <;> simp [hy, ha]
    simp_rw [hstep, Finset.sum_ite_mem, Finset.univ_inter]
  have h1z : ((ordEdges adj).card : ℤ) =
      ((Finset.univ.filter fun p : V × V => p.1 ∈ A ∧ p.2 ∈ A ∧ adj p.1 p.2).card : ℤ) +
      ((Finset.univ.filter fun p : V × V => p.1 ∈ A ∧ p.2 ∉ A ∧ adj p.1 p.2).card : ℤ) +
      ((Finset.univ.filter fun p : V × V => p.1 ∉ A ∧ p.2 ∈ A ∧ adj p.1 p.2).card : ℤ) +
      ((Finset.univ.filter fun p : V × V => p.1 ∉ A ∧ p.2 ∉ A ∧ adj p.1 p.2).card : ℤ) := by
    exact_mod_cast h1
  have hABz : ((Finset.univ.filter fun p : V × V => p.1 ∈ A ∧ p.2 ∉ A ∧ adj p.1 p.2).card : ℤ) =
      ((Finset.univ.filter fun p : V × V => p.1 ∉ A ∧ p.2 ∈ A ∧ adj p.1 p.2).card : ℤ) := by
    exact_mod_cast hAB
  have hsumBz : (∑ x ∈ Aᶜ, (deg adj x : ℤ)) =
      ((Finset.univ.filter fun p : V × V => p.1 ∉ A ∧ p.2 ∈ A ∧ adj p.1 p.2).card : ℤ) +
      ((Finset.univ.filter fun p : V × V => p.1 ∉ A ∧ p.2 ∉ A ∧ adj p.1 p.2).card : ℤ) := by
    exact_mod_cast hsumB
  linarith

theorem ordEdges_induced_eq {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (A : Finset V) :
    (ordEdges (fun a b : {x : V // x ∈ A} => adj a.val b.val)).card =
      (Finset.univ.filter fun p : V × V => p.1 ∈ A ∧ p.2 ∈ A ∧ adj p.1 p.2).card := by
  unfold ordEdges
  refine Finset.card_bij (fun p _ => (p.1.val, p.2.val)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨p.1.property, p.2.property, hp⟩
  · intro p1 _ p2 _ h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨(⟨p.1, hp.1⟩, ⟨p.2, hp.2.1⟩), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hp.2.2

theorem even_card_ordEdges {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (hsym : Symmetric adj) (hirr : ∀ x, ¬ adj x x) :
    2 ∣ (ordEdges adj).card := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let L := (ordEdges adj).filter fun p => (e p.1 : ℕ) < (e p.2 : ℕ)
  let R := (ordEdges adj).filter fun p => (e p.2 : ℕ) < (e p.1 : ℕ)
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
  have hunion : L ∪ R = ordEdges adj := by
    ext ⟨a, b⟩
    simp only [L, R, ordEdges, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have hne : e a ≠ e b := fun heq => hirr a ((e.injective heq) ▸ h)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hlt⟩
  have hLR : L.card = R.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [L, R, ordEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hsym hp.1, hp.2⟩
    · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      simp only [L, R, ordEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [L, ordEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hsym hp.1, hp.2⟩
  refine ⟨L.card, ?_⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hLR]; omega

theorem card_filter_add_not {α : Type*} [DecidableEq α] (S : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (S.filter p).card + (S.filter fun x => ¬ p x).card = S.card := by
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib]
  trans ∑ _x ∈ S, 1
  · refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : p x <;> simp [h]
  · simp

theorem ordEdges_B_ge_two_degB {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (hsym : Symmetric adj) (hirr : ∀ x, ¬ adj x x)
    (B : Finset V) (u w : V) (hu : u ∈ B) (hw : w ∈ B) (huw : adj u w) :
    2 * (B.filter fun x => adj u x).card + 2 * (B.filter fun x => adj w x).card ≤
      (Finset.univ.filter fun p : V × V => p.1 ∈ B ∧ p.2 ∈ B ∧ adj p.1 p.2).card + 2 := by
  have hne : u ≠ w := fun h => hirr u (h ▸ huw)
  let EB := Finset.univ.filter fun p : V × V => p.1 ∈ B ∧ p.2 ∈ B ∧ adj p.1 p.2
  let Su := EB.filter fun p => p.1 = u ∨ p.2 = u
  let Sw := EB.filter fun p => p.1 = w ∨ p.2 = w
  have hSu : Su.card = 2 * (B.filter fun x => adj u x).card := by
    have hdisj : Disjoint (EB.filter fun p => p.1 = u) (EB.filter fun p => p.2 = u) := by
      rw [Finset.disjoint_filter]
      intro p hp h1 h2
      simp only [EB, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [h1, h2] at hp
      exact hirr u hp.2.2
    have hunion : Su = (EB.filter fun p => p.1 = u) ∪ (EB.filter fun p => p.2 = u) := by
      ext p; simp only [Su, Finset.mem_union, Finset.mem_filter]; tauto
    have hL : (EB.filter fun p => p.1 = u).card = (B.filter fun x => adj u x).card := by
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [EB, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp.1.2.1, hp.2 ▸ hp.1.2.2⟩
      · intro p1 hp1 p2 hp2 h
        simp only [Finset.mem_filter] at hp1 hp2
        exact Prod.ext (hp1.2.trans hp2.2.symm) h
      · intro x hx
        simp only [Finset.mem_filter] at hx
        refine ⟨(u, x), ?_, rfl⟩
        simp only [EB, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨hu, hx.1, hx.2⟩, trivial⟩
    have hR : (EB.filter fun p => p.2 = u).card = (B.filter fun x => adj u x).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        simp only [EB, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp.1.1, hsym (hp.2 ▸ hp.1.2.2)⟩
      · intro p1 hp1 p2 hp2 h
        simp only [Finset.mem_filter] at hp1 hp2
        exact Prod.ext h (hp1.2.trans hp2.2.symm)
      · intro x hx
        simp only [Finset.mem_filter] at hx
        refine ⟨(x, u), ?_, rfl⟩
        simp only [EB, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨hx.1, hu, hsym hx.2⟩, trivial⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj, hL, hR]; omega
  have hSw : Sw.card = 2 * (B.filter fun x => adj w x).card := by
    have hdisj : Disjoint (EB.filter fun p => p.1 = w) (EB.filter fun p => p.2 = w) := by
      rw [Finset.disjoint_filter]
      intro p hp h1 h2
      simp only [EB, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [h1, h2] at hp
      exact hirr w hp.2.2
    have hunion : Sw = (EB.filter fun p => p.1 = w) ∪ (EB.filter fun p => p.2 = w) := by
      ext p; simp only [Sw, Finset.mem_union, Finset.mem_filter]; tauto
    have hL : (EB.filter fun p => p.1 = w).card = (B.filter fun x => adj w x).card := by
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [EB, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp.1.2.1, hp.2 ▸ hp.1.2.2⟩
      · intro p1 hp1 p2 hp2 h
        simp only [Finset.mem_filter] at hp1 hp2
        exact Prod.ext (hp1.2.trans hp2.2.symm) h
      · intro x hx
        simp only [Finset.mem_filter] at hx
        refine ⟨(w, x), ?_, rfl⟩
        simp only [EB, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨hw, hx.1, hx.2⟩, trivial⟩
    have hR : (EB.filter fun p => p.2 = w).card = (B.filter fun x => adj w x).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        simp only [EB, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp.1.1, hsym (hp.2 ▸ hp.1.2.2)⟩
      · intro p1 hp1 p2 hp2 h
        simp only [Finset.mem_filter] at hp1 hp2
        exact Prod.ext h (hp1.2.trans hp2.2.symm)
      · intro x hx
        simp only [Finset.mem_filter] at hx
        refine ⟨(x, w), ?_, rfl⟩
        simp only [EB, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨hx.1, hw, hsym hx.2⟩, trivial⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj, hL, hR]; omega
  have hinter : (Su ∩ Sw) ⊆ {(u, w), (w, u)} := by
    intro p hp
    simp only [Su, Sw, Finset.mem_inter, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton] at hp ⊢
    rcases hp.1.2 with h1 | h1 <;> rcases hp.2.2 with h2 | h2
    · exact absurd (h1.symm.trans h2) hne
    · left; exact Prod.ext h1 h2
    · right; exact Prod.ext h2 h1
    · exact absurd (h1.symm.trans h2) hne
  have hunion_sub : Su ∪ Sw ⊆ EB := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcard_inter : (Su ∩ Sw).card ≤ 2 := (Finset.card_le_card hinter).trans Finset.card_le_two
  have hcard_union : (Su ∪ Sw).card ≤ EB.card := Finset.card_le_card hunion_sub
  have hadd := Finset.card_union_add_card_inter Su Sw
  change 2 * (B.filter fun x => adj u x).card + 2 * (B.filter fun x => adj w x).card ≤ EB.card + 2
  omega

theorem double_count_nonedges {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (hsym : Symmetric adj)
    (r : ℕ) (A : Finset V) (colA : V → Fin r)
    (C : Fin r → Finset V)
    (hCsub : ∀ i : Fin r, ∀ x ∈ C i, x ∈ A ∧ colA x = i)
    (hnoK : ∀ f : Fin r → V, (∀ i : Fin r, f i ∈ C i) →
      ∃ i j : Fin r, i ≠ j ∧ ¬ adj (f i) (f j))
    (m : ℕ) (hm : ∀ i : Fin r, m ≤ (C i).card) :
    2 * m ^ 2 ≤ (Finset.univ.filter fun p : V × V =>
      p.1 ∈ A ∧ p.2 ∈ A ∧ colA p.1 ≠ colA p.2 ∧ ¬ adj p.1 p.2).card := by
  by_cases hm0 : m = 0
  · simp [hm0]
  have hmpos : 0 < m := by omega
  let P : Finset (Fin r → V) := Fintype.piFinset C
  let Bad : Finset (V × V) := Finset.univ.filter fun p : V × V =>
    p.1 ∈ A ∧ p.2 ∈ A ∧ colA p.1 ≠ colA p.2 ∧ ¬ adj p.1 p.2
  have hPcard : P.card = ∏ i : Fin r, (C i).card := Fintype.card_piFinset C
  have hPpos : 0 < P.card := by
    rw [hPcard]
    exact Finset.prod_pos fun i _ => lt_of_lt_of_le hmpos (hm i)
  have hrow : ∀ f ∈ P, 2 ≤ (Bad.filter fun p => p.1 ∈ Finset.univ.image f ∧ p.2 ∈ Finset.univ.image f).card := by
    intro f hf
    have hfC : ∀ i : Fin r, f i ∈ C i := fun i => (Fintype.mem_piFinset.mp hf) i
    obtain ⟨i, j, hij, hna⟩ := hnoK f hfC
    have hiA := (hCsub i (f i) (hfC i)).1
    have hicol := (hCsub i (f i) (hfC i)).2
    have hjA := (hCsub j (f j) (hfC j)).1
    have hjcol := (hCsub j (f j) (hfC j)).2
    have hp1 : (f i, f j) ∈ Bad.filter fun p => p.1 ∈ Finset.univ.image f ∧ p.2 ∈ Finset.univ.image f := by
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨⟨hiA, hjA, by rw [hicol, hjcol]; exact hij, hna⟩, ⟨i, rfl⟩, ⟨j, rfl⟩⟩
    have hp2 : (f j, f i) ∈ Bad.filter fun p => p.1 ∈ Finset.univ.image f ∧ p.2 ∈ Finset.univ.image f := by
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨⟨hjA, hiA, by rw [hicol, hjcol]; exact hij.symm, fun h => hna (hsym h)⟩, ⟨j, rfl⟩, ⟨i, rfl⟩⟩
    have hne : (f i, f j) ≠ (f j, f i) := by
      intro heq
      have h1 : f i = f j := congrArg Prod.fst heq
      exact hij (hicol.symm.trans ((congrArg colA h1).trans hjcol))
    have hsub : ({(f i, f j), (f j, f i)} : Finset (V × V)) ⊆
        Bad.filter fun p => p.1 ∈ Finset.univ.image f ∧ p.2 ∈ Finset.univ.image f := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    exact (by rw [Finset.card_pair hne] : 2 ≤ ({(f i, f j), (f j, f i)} : Finset (V × V)).card).trans
      (Finset.card_le_card hsub)
  have hcol : ∀ p ∈ Bad, m ^ 2 * (P.filter fun f => p.1 ∈ Finset.univ.image f ∧ p.2 ∈ Finset.univ.image f).card ≤ P.card := by
    intro p hp
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    let i := colA p.1
    let j := colA p.2
    have hij : i ≠ j := hp.2.2.1
    let C' : Fin r → Finset V := fun l => if l = i then {p.1} else if l = j then {p.2} else C l
    have hsub : (P.filter fun f => p.1 ∈ Finset.univ.image f ∧ p.2 ∈ Finset.univ.image f) ⊆
        Fintype.piFinset C' := by
      intro f hf
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hf
      rw [Fintype.mem_piFinset]
      intro l
      have hfl := (Fintype.mem_piFinset.mp hf.1) l
      by_cases hli : l = i
      · subst hli
        simp only [C', ite_true, Finset.mem_singleton]
        obtain ⟨k, hk⟩ := hf.2.1
        have hkc := (hCsub k (f k) ((Fintype.mem_piFinset.mp hf.1) k)).2
        have hkeq : k = i := by change k = colA p.1; rw [← hkc, hk]
        rw [← hkeq, hk]
      · by_cases hlj : l = j
        · subst hlj
          simp only [C', hli, ite_false, ite_true, Finset.mem_singleton]
          obtain ⟨k, hk⟩ := hf.2.2
          have hkc := (hCsub k (f k) ((Fintype.mem_piFinset.mp hf.1) k)).2
          have hkeq : k = j := by change k = colA p.2; rw [← hkc, hk]
          rw [← hkeq, hk]
        · simp only [C', hli, hlj, ite_false]
          exact hfl
    have hcard_le : (P.filter fun f => p.1 ∈ Finset.univ.image f ∧ p.2 ∈ Finset.univ.image f).card ≤
        ∏ l : Fin r, (C' l).card := by
      rw [← Fintype.card_piFinset]
      exact Finset.card_le_card hsub
    have hprod_id : (C i).card * (C j).card * ∏ l : Fin r, (C' l).card = ∏ l : Fin r, (C l).card := by
      have hi_mem : i ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ i
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase Finset.univ (fun l => (C l).card) hi_mem,
          ← Finset.mul_prod_erase (Finset.univ.erase i) (fun l => (C l).card) hj_mem,
          ← Finset.mul_prod_erase Finset.univ (fun l => (C' l).card) hi_mem,
          ← Finset.mul_prod_erase (Finset.univ.erase i) (fun l => (C' l).card) hj_mem]
      have hCi' : (C' i).card = 1 := by simp [C']
      have hCj' : (C' j).card = 1 := by simp [C', hij.symm]
      have hrest : ∏ l ∈ (Finset.univ.erase i).erase j, (C' l).card =
          ∏ l ∈ (Finset.univ.erase i).erase j, (C l).card := by
        refine Finset.prod_congr rfl fun l hl => ?_
        have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
        have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        simp [C', hli, hlj]
      rw [hCi', hCj', hrest]; ring
    have hm2 : m ^ 2 ≤ (C i).card * (C j).card := by
      have h1 := hm i
      have h2 := hm j
      nlinarith
    calc m ^ 2 * (P.filter fun f => p.1 ∈ Finset.univ.image f ∧ p.2 ∈ Finset.univ.image f).card
        ≤ ((C i).card * (C j).card) * ∏ l : Fin r, (C' l).card := Nat.mul_le_mul hm2 hcard_le
      _ = P.card := by rw [hprod_id, hPcard]
  have hswap :
      ∑ f ∈ P, (Bad.filter fun p => p.1 ∈ Finset.univ.image f ∧ p.2 ∈ Finset.univ.image f).card =
      ∑ p ∈ Bad, (P.filter fun f => p.1 ∈ Finset.univ.image f ∧ p.2 ∈ Finset.univ.image f).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have htot : 2 * m ^ 2 * P.card ≤ Bad.card * P.card := by
    calc 2 * m ^ 2 * P.card
        = m ^ 2 * (∑ _f ∈ P, 2) := by
            rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ m ^ 2 * ∑ f ∈ P, (Bad.filter fun p => p.1 ∈ Finset.univ.image f ∧ p.2 ∈ Finset.univ.image f).card :=
            Nat.mul_le_mul_left _ (Finset.sum_le_sum hrow)
      _ = ∑ p ∈ Bad, m ^ 2 * (P.filter fun f => p.1 ∈ Finset.univ.image f ∧ p.2 ∈ Finset.univ.image f).card := by
            rw [hswap, Finset.mul_sum]
      _ ≤ ∑ _p ∈ Bad, P.card := Finset.sum_le_sum hcol
      _ = Bad.card * P.card := by rw [Finset.sum_const, smul_eq_mul]
  exact Nat.le_of_mul_le_mul_right htot hPpos

theorem brouwer_turan_stability :
    ∀ (r : ℕ), 1 ≤ r →
    ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (adj : V → V → Prop) [DecidableRel adj],
      Symmetric adj → (∀ x, ¬ adj x x) →
      2 * r + 1 ≤ Fintype.card V →
      (¬ ∃ K : Finset V, K.card = r + 1 ∧ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → adj x y) →
      2 * (turanNum (Fintype.card V) r : ℤ) + 4 ≤
        ((ordEdges adj).card : ℤ) + 2 * ((Fintype.card V / r : ℕ) : ℤ) →
      ∃ col : V → Fin r, ∀ x y : V, adj x y → col x ≠ col y := by
  intro r
  induction r with
  | zero => intro h0; omega
  | succ r ih =>
    intro _ V _ _ adj _ hsym hirr hN hnoK hedge
    by_cases hr0 : r = 0
    · subst hr0
      refine ⟨fun _ => ⟨0, by omega⟩, fun x y hxy => ?_⟩
      exfalso
      have hne : x ≠ y := fun h => hirr x (h ▸ hxy)
      refine hnoK ⟨{x, y}, Finset.card_pair hne, ?_⟩
      intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact hxy
      · exact hsym hxy
      · exact absurd rfl hab
    · have hr1 : 1 ≤ r := by omega
      set N := Fintype.card V with hNdef
      have hVne : (Finset.univ : Finset V).Nonempty := by
        rw [← Finset.card_pos, Finset.card_univ]; omega
      obtain ⟨v0, _, hv0max⟩ := Finset.exists_max_image Finset.univ (deg adj) hVne
      set Δ := deg adj v0 with hΔdef
      have hdeg_le : ∀ x : V, deg adj x ≤ Δ := fun x => hv0max x (Finset.mem_univ x)
      have hhand : (ordEdges adj).card ≤ N * Δ := by
        rw [card_ordEdges_eq_sum_deg]
        calc ∑ x : V, deg adj x ≤ ∑ _x : V, Δ := Finset.sum_le_sum fun x _ => hdeg_le x
          _ = N * Δ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hNdef]
      have hΔge : 2 * r + 1 ≤ Δ := by
        refine max_deg_ge_two_r_add_one N r Δ hr1 hN ?_
        have hhz : ((ordEdges adj).card : ℤ) ≤ (N : ℤ) * (Δ : ℤ) := by exact_mod_cast hhand
        linarith
      let A : Finset V := Finset.univ.filter fun u => adj v0 u
      have hAcard : A.card = Δ := rfl
      let B : Finset V := Aᶜ
      set s := B.card with hsdef
      have hsΔ : s + Δ = N := by
        have := Finset.card_compl_add_card A
        rw [Fintype.card_eq_nat_card] at this
        simpa [B, hsdef, hAcard, hNdef, Nat.card_eq_fintype_card] using this
      let adjA : {x : V // x ∈ A} → {x : V // x ∈ A} → Prop := fun a b => adj a.val b.val
      have hA_noK : ¬ ∃ K : Finset {x : V // x ∈ A}, K.card = r + 1 ∧
          ∀ x ∈ K, ∀ y ∈ K, x ≠ y → adjA x y := by
        rintro ⟨K, hKc, hKclq⟩
        let K' : Finset V := K.map ⟨Subtype.val, Subtype.val_injective⟩
        have hv0not : v0 ∉ K' := by
          intro hm
          obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hm
          have haA : adj v0 a.val := (Finset.mem_filter.mp a.property).2
          exact hirr v0 (ha ▸ haA)
        refine hnoK ⟨insert v0 K', ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hv0not, Finset.card_map, hKc]
        · intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hx' <;>
            rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hy'
            exact (Finset.mem_filter.mp b.property).2
          · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx'
            exact hsym (Finset.mem_filter.mp a.property).2
          · obtain ⟨a, haK, rfl⟩ := Finset.mem_map.mp hx'
            obtain ⟨b, hbK, rfl⟩ := Finset.mem_map.mp hy'
            exact hKclq a haK b hbK (fun h => hxy (congrArg Subtype.val h))
      have hcardA_sub : Fintype.card {x : V // x ∈ A} = Δ := by
        rw [Fintype.card_coe, hAcard]
      by_cases hAcol : ∃ colA : {x : V // x ∈ A} → Fin r,
          ∀ a b : {x : V // x ∈ A}, adjA a b → colA a ≠ colA b
      · obtain ⟨colA, hcolA⟩ := hAcol
        by_cases hBempty : (Finset.univ.filter fun p : V × V => p.1 ∈ B ∧ p.2 ∈ B ∧ adj p.1 p.2) = ∅
        · refine ⟨fun x => if hx : x ∈ A then (colA ⟨x, hx⟩).castSucc else Fin.last r, ?_⟩
          intro x y hxy
          by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
          · simp only [hx, hy, dite_true]
            intro heq
            exact hcolA ⟨x, hx⟩ ⟨y, hy⟩ hxy (Fin.castSucc_injective r heq)
          · simp only [hx, hy, dite_true, dite_false]
            exact Fin.castSucc_ne_last _
          · simp only [hx, hy, dite_true, dite_false]
            exact (Fin.castSucc_ne_last _).symm
          · exfalso
            have hmem : (x, y) ∈ Finset.univ.filter fun p : V × V => p.1 ∈ B ∧ p.2 ∈ B ∧ adj p.1 p.2 := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, Finset.mem_compl]
              exact ⟨hx, hy, hxy⟩
            rw [hBempty] at hmem
            exact Finset.notMem_empty _ hmem
        · exfalso
          obtain ⟨⟨u, w⟩, huw_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hBempty
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huw_mem
          obtain ⟨huB, hwB, huw⟩ := huw_mem
          have huw_ne : u ≠ w := fun h => hirr u (h ▸ huw)
          let colExt : V → Fin r := fun x => if hx : x ∈ A then colA ⟨x, hx⟩ else ⟨0, hr1⟩
          let Ai : Fin r → Finset V := fun i => A.filter fun x => colExt x = i
          let Ci : Fin r → Finset V := fun i => (Ai i).filter fun x => adj u x ∧ adj w x
          have hfinr_ne : (Finset.univ : Finset (Fin r)).Nonempty :=
            ⟨⟨0, hr1⟩, Finset.mem_univ _⟩
          obtain ⟨i0, _, hi0min⟩ := Finset.exists_min_image Finset.univ (fun i => (Ci i).card) hfinr_ne
          have hC_noK : ∀ f : Fin r → V, (∀ i : Fin r, f i ∈ Ci i) →
              ∃ i j : Fin r, i ≠ j ∧ ¬ adj (f i) (f j) := by
            intro f hf
            by_contra hall
            push Not at hall
            have hfA : ∀ i : Fin r, f i ∈ A := fun i =>
              (Finset.mem_filter.mp (Finset.mem_filter.mp (hf i)).1).1
            have hfcol : ∀ i : Fin r, colExt (f i) = i := fun i =>
              (Finset.mem_filter.mp (Finset.mem_filter.mp (hf i)).1).2
            have hf_inj : Function.Injective f := by
              intro i j heq
              rw [← hfcol i, ← hfcol j, heq]
            let imgF : Finset V := Finset.univ.image f
            have hu_not : u ∉ imgF := by
              intro hm
              obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
              have huA : u ∈ A := hi ▸ hfA i
              exact (Finset.mem_compl.mp huB) huA
            have hw_not : w ∉ imgF := by
              intro hm
              obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
              have hwA : w ∈ A := hi ▸ hfA i
              exact (Finset.mem_compl.mp hwB) hwA
            have hKcard : (insert u (insert w imgF)).card = r + 1 + 1 := by
              rw [Finset.card_insert_of_notMem (by simp [huw_ne, hu_not]),
                  Finset.card_insert_of_notMem hw_not,
                  Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
            refine hnoK ⟨insert u (insert w imgF), hKcard, ?_⟩
            intro x hx y hy hxy
            simp only [Finset.mem_insert, imgF, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
            rcases hx with rfl | rfl | ⟨i, rfl⟩ <;> rcases hy with rfl | rfl | ⟨j, rfl⟩
            · exact absurd rfl hxy
            · exact huw
            · exact (Finset.mem_filter.mp (hf j)).2.1
            · exact hsym huw
            · exact absurd rfl hxy
            · exact (Finset.mem_filter.mp (hf j)).2.2
            · exact hsym (Finset.mem_filter.mp (hf i)).2.1
            · exact hsym (Finset.mem_filter.mp (hf i)).2.2
            · exact hall i j (fun h => hxy (congrArg f h))
          let Kdir : Finset (V × V) := Finset.univ.filter fun p : V × V =>
            p.1 ∈ A ∧ p.2 ∈ A ∧ colExt p.1 ≠ colExt p.2 ∧ ¬ adj p.1 p.2
          have hKdir_lb : 2 * (Ci i0).card ≤ Kdir.card := by
            have h1 : 2 * (Ci i0).card ^ 2 ≤ Kdir.card :=
              double_count_nonedges adj hsym r A colExt Ci
                (fun i x hx => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1,
                  (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2⟩)
                hC_noK (Ci i0).card (fun i => hi0min i (Finset.mem_univ i))
            have hsq : (Ci i0).card ≤ (Ci i0).card ^ 2 := by
              cases (Ci i0).card with
              | zero => simp
              | succ k => nlinarith
            omega
          have hA_edges_K :
              (Finset.univ.filter fun p : V × V => p.1 ∈ A ∧ p.2 ∈ A ∧ adj p.1 p.2).card + Kdir.card =
              Δ ^ 2 - ∑ i : Fin r, (Ai i).card ^ 2 := by
            have htot : (Finset.univ.filter fun p : V × V => p.1 ∈ A ∧ p.2 ∈ A).card = Δ ^ 2 := by
              have : (Finset.univ.filter fun p : V × V => p.1 ∈ A ∧ p.2 ∈ A) = A ×ˢ A := by
                ext p; simp
              rw [this, Finset.card_product, hAcard]; ring
            have hsame : (Finset.univ.filter fun p : V × V => p.1 ∈ A ∧ p.2 ∈ A ∧ colExt p.1 = colExt p.2).card =
                ∑ i : Fin r, (Ai i).card ^ 2 := by
              have hpart : (Finset.univ.filter fun p : V × V => p.1 ∈ A ∧ p.2 ∈ A ∧ colExt p.1 = colExt p.2) =
                  Finset.univ.biUnion (fun i : Fin r => Ai i ×ˢ Ai i) := by
                ext ⟨a, b⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
                  Finset.mem_product, Ai]
                constructor
                · rintro ⟨ha, hb, hcol⟩; exact ⟨colExt a, ⟨ha, rfl⟩, ⟨hb, hcol.symm⟩⟩
                · rintro ⟨i, ⟨ha, h1⟩, ⟨hb, h2⟩⟩; exact ⟨ha, hb, h1.trans h2.symm⟩
              rw [hpart, Finset.card_biUnion]
              · refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.card_product]; ring
              · intro i _ j _ hij
                dsimp only [Function.onFun]
                rw [Finset.disjoint_left]
                intro ⟨a, b⟩ h1 h2
                simp only [Finset.mem_product, Finset.mem_filter, Ai] at h1 h2
                exact hij (h1.1.2.symm.trans h2.1.2)
            have hdisj1 : Disjoint
                (Finset.univ.filter fun p : V × V => p.1 ∈ A ∧ p.2 ∈ A ∧ adj p.1 p.2)
                Kdir := by
              rw [Finset.disjoint_filter]
              intro p _ h1 h2; exact h2.2.2.2 h1.2.2
            have hdisj2 : Disjoint
                ((Finset.univ.filter fun p : V × V => p.1 ∈ A ∧ p.2 ∈ A ∧ adj p.1 p.2) ∪ Kdir)
                (Finset.univ.filter fun p : V × V => p.1 ∈ A ∧ p.2 ∈ A ∧ colExt p.1 = colExt p.2) := by
              rw [Finset.disjoint_left]
              intro ⟨a, b⟩ h1 h2
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Kdir] at h1 h2
              rcases h1 with ⟨ha, hb, hab⟩ | ⟨ha, hb, hne, _⟩
              · have hne : colExt a ≠ colExt b := by
                  simp only [colExt, ha, hb, dite_true]
                  exact hcolA ⟨a, ha⟩ ⟨b, hb⟩ hab
                exact hne h2.2.2
              · exact hne h2.2.2
            have hunion :
                ((Finset.univ.filter fun p : V × V => p.1 ∈ A ∧ p.2 ∈ A ∧ adj p.1 p.2) ∪ Kdir) ∪
                (Finset.univ.filter fun p : V × V => p.1 ∈ A ∧ p.2 ∈ A ∧ colExt p.1 = colExt p.2) =
                Finset.univ.filter fun p : V × V => p.1 ∈ A ∧ p.2 ∈ A := by
              ext ⟨a, b⟩
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Kdir]
              constructor
              · rintro ((⟨ha, hb, _⟩ | ⟨ha, hb, _, _⟩) | ⟨ha, hb, _⟩) <;> exact ⟨ha, hb⟩
              · rintro ⟨ha, hb⟩
                by_cases hcol : colExt a = colExt b
                · exact Or.inr ⟨ha, hb, hcol⟩
                · by_cases hab : adj a b
                  · exact Or.inl (Or.inl ⟨ha, hb, hab⟩)
                  · exact Or.inl (Or.inr ⟨ha, hb, hcol, hab⟩)
            have hsum_all := congrArg Finset.card hunion
            rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
                hsame, htot] at hsum_all
            omega
          have hmiss_uw : (Ai i0).card - (Ci i0).card ≤
              (Δ - (A.filter fun x => adj u x).card) + (Δ - (A.filter fun x => adj w x).card) := by
            have hsub_u : (Ai i0).filter (fun x => ¬ adj u x) ⊆ A.filter (fun x => ¬ adj u x) := by
              intro x hx
              simp only [Finset.mem_filter, Ai] at hx ⊢
              exact ⟨hx.1.1, hx.2⟩
            have hsub_w : (Ai i0).filter (fun x => ¬ adj w x) ⊆ A.filter (fun x => ¬ adj w x) := by
              intro x hx
              simp only [Finset.mem_filter, Ai] at hx ⊢
              exact ⟨hx.1.1, hx.2⟩
            have hcov : (Ai i0) \ (Ci i0) ⊆
                ((Ai i0).filter fun x => ¬ adj u x) ∪ ((Ai i0).filter fun x => ¬ adj w x) := by
              intro x hx
              simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Ci] at hx ⊢
              by_cases hu' : adj u x
              · right; exact ⟨hx.1, fun hw' => hx.2 ⟨hx.1, hu', hw'⟩⟩
              · left; exact ⟨hx.1, hu'⟩
            have h1 : (Ai i0).card - (Ci i0).card = ((Ai i0) \ (Ci i0)).card := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _)]
            have h2 : ((Ai i0) \ (Ci i0)).card ≤
                (A.filter fun x => ¬ adj u x).card + (A.filter fun x => ¬ adj w x).card := by
              calc ((Ai i0) \ (Ci i0)).card
                  ≤ (((Ai i0).filter fun x => ¬ adj u x) ∪ ((Ai i0).filter fun x => ¬ adj w x)).card :=
                      Finset.card_le_card hcov
                _ ≤ ((Ai i0).filter fun x => ¬ adj u x).card + ((Ai i0).filter fun x => ¬ adj w x).card :=
                      Finset.card_union_le _ _
                _ ≤ (A.filter fun x => ¬ adj u x).card + (A.filter fun x => ¬ adj w x).card :=
                      Nat.add_le_add (Finset.card_le_card hsub_u) (Finset.card_le_card hsub_w)
            have hcu : (A.filter fun x => adj u x).card + (A.filter fun x => ¬ adj u x).card = Δ := by
              rw [card_filter_add_not, hAcard]
            have hcw : (A.filter fun x => adj w x).card + (A.filter fun x => ¬ adj w x).card = Δ := by
              rw [card_filter_add_not, hAcard]
            omega
          have hdeg_split : ∀ x : V, deg adj x = (A.filter fun y => adj x y).card + (B.filter fun y => adj x y).card := by
            intro x
            unfold deg
            have hdisj : Disjoint (A.filter fun y => adj x y) (B.filter fun y => adj x y) := by
              rw [Finset.disjoint_left]
              intro y hyA hyB
              exact (Finset.mem_compl.mp (Finset.mem_filter.mp hyB).1) (Finset.mem_filter.mp hyA).1
            have hunion : (A.filter fun y => adj x y) ∪ (B.filter fun y => adj x y) =
                Finset.univ.filter fun y => adj x y := by
              ext y; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, B,
                Finset.mem_compl]
              tauto
            rw [← hunion, Finset.card_union_of_disjoint hdisj]
          have hEB_bound := ordEdges_B_ge_two_degB adj hsym hirr B u w huB hwB huw
          have hsum_def :
              (Δ - deg adj u : ℤ) + (Δ - deg adj w : ℤ) ≤ ∑ x ∈ B, ((Δ : ℤ) - (deg adj x : ℤ)) := by
            have hsub : ({u, w} : Finset V) ⊆ B := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun x _ _ => by have := hdeg_le x; omega : ∀ x ∈ B, x ∉ ({u, w} : Finset V) → (0 : ℤ) ≤ (Δ : ℤ) - (deg adj x : ℤ))
            rw [Finset.sum_pair huw_ne] at h1
            exact h1
          have hsplit := ordEdges_split_partition adj hsym A
          have hEB_eq : (Finset.univ.filter fun p : V × V => p.1 ∉ A ∧ p.2 ∉ A ∧ adj p.1 p.2) =
              (Finset.univ.filter fun p : V × V => p.1 ∈ B ∧ p.2 ∈ B ∧ adj p.1 p.2) := by
            ext p; simp [B]
          rw [hEB_eq] at hsplit
          have hsum_deg_B : ∑ x ∈ B, ((Δ : ℤ) - (deg adj x : ℤ)) =
              (s : ℤ) * (Δ : ℤ) - ∑ x ∈ B, (deg adj x : ℤ) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsdef]
          have hAi_sum : ∑ i : Fin r, (Ai i).card = Δ := by
            rw [← hAcard]
            have hunion : A = Finset.univ.biUnion Ai := by
              ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Ai, Finset.mem_filter]
              exact ⟨fun hx => ⟨colExt x, hx, rfl⟩, fun ⟨_, hx, _⟩ => hx⟩
            conv_rhs => rw [hunion]
            rw [Finset.card_biUnion]
            intro i _ j _ hij
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro x h1 h2
            simp only [Ai, Finset.mem_filter] at h1 h2
            exact hij (h1.2.symm.trans h2.2)
          let p : Fin (r + 1) → ℕ := Fin.cases s (fun i => (Ai i).card)
          have hp_sum : ∑ i : Fin (r + 1), p i = N := by
            rw [Fin.sum_univ_succ]
            simp only [p, Fin.cases_zero, Fin.cases_succ, hAi_sum, hsΔ]
          have hp_sq : ∑ i : Fin (r + 1), (p i : ℤ) ^ 2 =
              (s : ℤ) ^ 2 + ∑ i : Fin r, ((Ai i).card : ℤ) ^ 2 := by
            rw [Fin.sum_univ_succ]
            simp only [p, Fin.cases_zero, Fin.cases_succ]
          have himb := turan_imbalance_ge N (r + 1) (by omega) p hp_sum i0.succ
          have hpi0 : p i0.succ = (Ai i0).card := by simp [p]
          rw [hpi0, hp_sq] at himb
          have hAA_z : ((Finset.univ.filter fun p : V × V => p.1 ∈ A ∧ p.2 ∈ A ∧ adj p.1 p.2).card : ℤ) +
              (Kdir.card : ℤ) = (Δ : ℤ) ^ 2 - ∑ i : Fin r, ((Ai i).card : ℤ) ^ 2 := by
            have hle_sq : ∑ i : Fin r, (Ai i).card ^ 2 ≤ Δ ^ 2 := by
              rw [← hAi_sum]
              have : ∀ l : Finset (Fin r), ∑ i ∈ l, (Ai i).card ^ 2 ≤ (∑ i ∈ l, (Ai i).card) ^ 2 := by
                intro l
                induction l using Finset.induction_on with
                | empty => simp
                | insert a l ha ih =>
                  rw [Finset.sum_insert ha, Finset.sum_insert ha]
                  calc (Ai a).card ^ 2 + ∑ i ∈ l, (Ai i).card ^ 2
                      ≤ (Ai a).card ^ 2 + (∑ i ∈ l, (Ai i).card) ^ 2 := Nat.add_le_add_left ih _
                    _ ≤ ((Ai a).card + ∑ i ∈ l, (Ai i).card) ^ 2 := by
                        rw [add_sq]; omega
              exact this Finset.univ
            have hc : (((Finset.univ.filter fun p : V × V => p.1 ∈ A ∧ p.2 ∈ A ∧ adj p.1 p.2).card + Kdir.card : ℕ) : ℤ) =
                ((Δ ^ 2 - ∑ i : Fin r, (Ai i).card ^ 2 : ℕ) : ℤ) := by exact_mod_cast hA_edges_K
            rw [Nat.cast_sub hle_sq] at hc
            push_cast at hc
            exact hc
          have hN_eq : (N : ℤ) = (s : ℤ) + (Δ : ℤ) := by exact_mod_cast hsΔ.symm
          have hdu := hdeg_split u
          have hdw := hdeg_split w
          have hdu_le : (A.filter fun y => adj u y).card ≤ Δ := by
            rw [← hAcard]; exact Finset.card_le_card (Finset.filter_subset _ _)
          have hdw_le : (A.filter fun y => adj w y).card ≤ Δ := by
            rw [← hAcard]; exact Finset.card_le_card (Finset.filter_subset _ _)
          have hCi_le : (Ci i0).card ≤ (Ai i0).card := Finset.card_le_card (Finset.filter_subset _ _)
          have hmiss_z : ((Ai i0).card : ℤ) - ((Ci i0).card : ℤ) ≤
              ((Δ : ℤ) - ((A.filter fun x => adj u x).card : ℤ)) +
              ((Δ : ℤ) - ((A.filter fun x => adj w x).card : ℤ)) := by
            have hc : (((Ai i0).card - (Ci i0).card : ℕ) : ℤ) ≤
                (((Δ - (A.filter fun x => adj u x).card) + (Δ - (A.filter fun x => adj w x).card) : ℕ) : ℤ) := by
              exact_mod_cast hmiss_uw
            rw [Nat.cast_sub hCi_le, Nat.cast_add, Nat.cast_sub hdu_le, Nat.cast_sub hdw_le] at hc
            exact hc
          have hdu_z : (deg adj u : ℤ) = ((A.filter fun y => adj u y).card : ℤ) + ((B.filter fun y => adj u y).card : ℤ) := by
            exact_mod_cast hdu
          have hdw_z : (deg adj w : ℤ) = ((A.filter fun y => adj w y).card : ℤ) + ((B.filter fun y => adj w y).card : ℤ) := by
            exact_mod_cast hdw
          have hEB_z : 2 * ((B.filter fun x => adj u x).card : ℤ) + 2 * ((B.filter fun x => adj w x).card : ℤ) ≤
              ((Finset.univ.filter fun p : V × V => p.1 ∈ B ∧ p.2 ∈ B ∧ adj p.1 p.2).card : ℤ) + 2 := by
            exact_mod_cast hEB_bound
          have hKdir_z : 2 * ((Ci i0).card : ℤ) ≤ (Kdir.card : ℤ) := by exact_mod_cast hKdir_lb
          have hB_eq : Aᶜ = B := rfl
          rw [hB_eq] at hsplit
          have hNsq : (N : ℤ) ^ 2 = (s : ℤ) ^ 2 + 2 * (s : ℤ) * (Δ : ℤ) + (Δ : ℤ) ^ 2 := by
            rw [hN_eq]; ring
          linarith [hedge, himb, hsplit, hAA_z, hsum_def, hsum_deg_B, hmiss_z, hdu_z, hdw_z,
            hEB_z, hKdir_z, hNsq]
      · exfalso
        have hA_edge_ub : ((ordEdges adjA).card : ℤ) + 2 * ((Δ / r : ℕ) : ℤ) ≤
            2 * (turanNum Δ r : ℤ) + 2 := by
          by_contra hgt
          push Not at hgt
          have heven : 2 ∣ (ordEdges adjA).card :=
            even_card_ordEdges adjA (fun a b h => hsym h) (fun a => hirr a.val)
          have hge4 : 2 * (turanNum Δ r : ℤ) + 4 ≤ ((ordEdges adjA).card : ℤ) + 2 * ((Δ / r : ℕ) : ℤ) := by
            obtain ⟨k, hk⟩ := heven
            have hkz : ((ordEdges adjA).card : ℤ) = 2 * (k : ℤ) := by exact_mod_cast hk
            omega
          exact hAcol (ih hr1 adjA (fun a b h => hsym h) (fun a => hirr a.val)
            (by rw [hcardA_sub]; exact hΔge) hA_noK (by rw [hcardA_sub]; exact hge4))
        have hsplit := ordEdges_split_partition adj hsym A
        have hind := ordEdges_induced_eq adj A
        have hsumB_ub : ∑ x ∈ Aᶜ, (deg adj x : ℤ) ≤ (s : ℤ) * (Δ : ℤ) := by
          calc ∑ x ∈ Aᶜ, (deg adj x : ℤ) ≤ ∑ _x ∈ Aᶜ, (Δ : ℤ) :=
                Finset.sum_le_sum fun x _ => by exact_mod_cast hdeg_le x
            _ = (s : ℤ) * (Δ : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]
        set q' := Δ / r with hq'def
        set rem' := Δ % r with hrem'def
        have hrem'_lt : rem' < r := Nat.mod_lt Δ hr1
        let tpart : Fin r → ℕ := fun i => if i.val < rem' then q' + 1 else q'
        have htpart_sum : ∑ i : Fin r, tpart i = Δ := by
          have h1 : ∑ i : Fin r, tpart i =
              (Finset.univ.filter fun i : Fin r => i.val < rem').card * (q' + 1) +
              (Finset.univ.filter fun i : Fin r => ¬ i.val < rem').card * q' := by
            simp only [tpart]
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
          have hc1 : (Finset.univ.filter fun i : Fin r => i.val < rem').card = rem' := by
            conv_rhs => rw [← Fintype.card_fin rem', ← Finset.card_univ]
            refine Finset.card_bij (fun (i : Fin r) hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin rem')) ?_ ?_ ?_
            · intro i _; exact Finset.mem_univ _
            · intro i1 _ i2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro j _
              refine ⟨⟨j.val, by omega⟩, ?_, Fin.ext rfl⟩
              simp [j.isLt]
          have hc2 : (Finset.univ.filter fun i : Fin r => ¬ i.val < rem').card = r - rem' := by
            have := card_filter_add_not (Finset.univ : Finset (Fin r)) (fun i : Fin r => i.val < rem')
            rw [hc1, Finset.card_univ, Fintype.card_fin] at this
            omega
          rw [h1, hc1, hc2]
          have hdiv' : r * q' + rem' = Δ := by have := Nat.div_add_mod Δ r; omega
          have : rem' * (q' + 1) + (r - rem') * q' = r * q' + rem' := by
            have hle : rem' ≤ r := le_of_lt hrem'_lt
            zify [hle]; ring
          omega
        have htpart_sq : ∑ i : Fin r, (tpart i : ℤ) ^ 2 =
            (rem' : ℤ) * ((q' : ℤ) + 1) ^ 2 + ((r - rem' : ℕ) : ℤ) * (q' : ℤ) ^ 2 := by
          have h1 : ∑ i : Fin r, (tpart i : ℤ) ^ 2 =
              ((Finset.univ.filter fun i : Fin r => i.val < rem').card : ℤ) * ((q' : ℤ) + 1) ^ 2 +
              ((Finset.univ.filter fun i : Fin r => ¬ i.val < rem').card : ℤ) * (q' : ℤ) ^ 2 := by
            have hpt : ∀ i : Fin r, (tpart i : ℤ) ^ 2 = if i.val < rem' then ((q' : ℤ) + 1) ^ 2 else (q' : ℤ) ^ 2 := by
              intro i; dsimp only [tpart]; split <;> push_cast <;> rfl
            simp_rw [hpt]
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
          have hc1 : (Finset.univ.filter fun i : Fin r => i.val < rem').card = rem' := by
            conv_rhs => rw [← Fintype.card_fin rem', ← Finset.card_univ]
            refine Finset.card_bij (fun (i : Fin r) hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin rem')) ?_ ?_ ?_
            · intro i _; exact Finset.mem_univ _
            · intro i1 _ i2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro j _
              refine ⟨⟨j.val, by omega⟩, ?_, Fin.ext rfl⟩
              simp [j.isLt]
          have hc2 : (Finset.univ.filter fun i : Fin r => ¬ i.val < rem').card = r - rem' := by
            have := card_filter_add_not (Finset.univ : Finset (Fin r)) (fun i : Fin r => i.val < rem')
            rw [hc1, Finset.card_univ, Fintype.card_fin] at this
            omega
          rw [h1, hc1, hc2]
        let p : Fin (r + 1) → ℕ := Fin.cases s tpart
        have hp_sum : ∑ i : Fin (r + 1), p i = N := by
          rw [Fin.sum_univ_succ]; simp only [p, Fin.cases_zero, Fin.cases_succ, htpart_sum, hsΔ]
        have hp_sq : ∑ i : Fin (r + 1), (p i : ℤ) ^ 2 =
            (s : ℤ) ^ 2 + ∑ i : Fin r, (tpart i : ℤ) ^ 2 := by
          rw [Fin.sum_univ_succ]; simp only [p, Fin.cases_zero, Fin.cases_succ]
        let j0 : Fin r := ⟨rem', hrem'_lt⟩
        have hpj0 : p j0.succ = q' := by simp [p, tpart, j0]
        have himb := turan_imbalance_ge N (r + 1) (by omega) p hp_sum j0.succ
        rw [hpj0, hp_sq, htpart_sq] at himb
        have h2tΔ := two_mul_turanNum_int Δ r hr1
        rw [← hq'def, ← hrem'def] at h2tΔ
        have hN_eq : (N : ℤ) = (s : ℤ) + (Δ : ℤ) := by exact_mod_cast hsΔ.symm
        have hind_z : ((ordEdges adjA).card : ℤ) =
            ((Finset.univ.filter fun p : V × V => p.1 ∈ A ∧ p.2 ∈ A ∧ adj p.1 p.2).card : ℤ) := by
          exact_mod_cast hind
        have hBB0 : (0 : ℤ) ≤ ((Finset.univ.filter fun p : V × V => p.1 ∉ A ∧ p.2 ∉ A ∧ adj p.1 p.2).card : ℤ) := by
          positivity
        have hNsq : (N : ℤ) ^ 2 = (s : ℤ) ^ 2 + 2 * (s : ℤ) * (Δ : ℤ) + (Δ : ℤ) ^ 2 := by
          rw [hN_eq]; ring
        linarith [hedge, himb, hsplit, hind_z, hsumB_ub, h2tΔ, hA_edge_ub, hBB0, hNsq]

def edgeIdx (i j : ℕ) : ℕ := j * (j - 1) / 2 + i

theorem edgeIdx_lt_succ (i j : ℕ) (hij : i < j) :
    edgeIdx i j < j * (j + 1) / 2 := by
  unfold edgeIdx
  obtain ⟨c, hc⟩ := even_mul_pred j
  have hdiv1 : j * (j - 1) / 2 = c := by omega
  have hdiv2 : j * (j + 1) / 2 = c + j := by
    have : j * (j + 1) = j * (j - 1) + 2 * j := by
      cases j with
      | zero => omega
      | succ j' => simp; ring
    omega
  omega

theorem edgeIdx_lt (i j N : ℕ) (hij : i < j) (hjN : j < N) :
    edgeIdx i j < N * (N - 1) / 2 := by
  have h1 := edgeIdx_lt_succ i j hij
  have h2 : j * (j + 1) ≤ N * (N - 1) := by
    calc j * (j + 1) ≤ (N - 1) * N := Nat.mul_le_mul (by omega) (by omega)
      _ = N * (N - 1) := Nat.mul_comm _ _
  have h3 : j * (j + 1) / 2 ≤ N * (N - 1) / 2 := Nat.div_le_div_right h2
  omega

theorem edgeIdx_inj {i₁ j₁ i₂ j₂ : ℕ} (h1 : i₁ < j₁) (h2 : i₂ < j₂)
    (heq : edgeIdx i₁ j₁ = edgeIdx i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  by_cases hj : j₁ = j₂
  · subst hj; unfold edgeIdx at heq; exact ⟨by omega, rfl⟩
  · exfalso
    rcases Nat.lt_or_gt_of_ne hj with hlt | hlt
    · have ha := edgeIdx_lt_succ i₁ j₁ h1
      have hb : j₁ * (j₁ + 1) / 2 ≤ j₂ * (j₂ - 1) / 2 := by
        refine Nat.div_le_div_right ?_
        calc j₁ * (j₁ + 1) ≤ (j₂ - 1) * j₂ := Nat.mul_le_mul (by omega) (by omega)
          _ = j₂ * (j₂ - 1) := Nat.mul_comm _ _
      unfold edgeIdx at heq ha; omega
    · have ha := edgeIdx_lt_succ i₂ j₂ h2
      have hb : j₂ * (j₂ + 1) / 2 ≤ j₁ * (j₁ - 1) / 2 := by
        refine Nat.div_le_div_right ?_
        calc j₂ * (j₂ + 1) ≤ (j₁ - 1) * j₁ := Nat.mul_le_mul (by omega) (by omega)
          _ = j₁ * (j₁ - 1) := Nat.mul_comm _ _
      unfold edgeIdx at heq ha; omega

theorem edgeIdx_surj (N b : ℕ) (hb : b < N * (N - 1) / 2) :
    ∃ i j : ℕ, i < j ∧ j < N ∧ edgeIdx i j = b := by
  induction N with
  | zero => simp at hb
  | succ N ih =>
    by_cases hlt : b < N * (N - 1) / 2
    · obtain ⟨i, j, hij, hjN, heq⟩ := ih hlt
      exact ⟨i, j, hij, by omega, heq⟩
    · have hsucc : (N + 1) * N / 2 = N * (N - 1) / 2 + N := by
        obtain ⟨c, hc⟩ := even_mul_pred N
        have h1 : N * (N - 1) / 2 = c := by omega
        have h2 : (N + 1) * N = N * (N - 1) + 2 * N := by
          cases N with
          | zero => simp
          | succ N' => simp; ring
        omega
      simp only [Nat.add_sub_cancel] at hb
      refine ⟨b - N * (N - 1) / 2, N, by omega, by omega, ?_⟩
      unfold edgeIdx; omega

def adjOfZ {N : ℕ} (z : Fin (N * (N - 1) / 2) → Bool) (i j : Fin N) : Prop :=
  (List.ofFn z).getD (edgeIdx (min i.val j.val) (max i.val j.val)) false = true ∧ i ≠ j

instance instDecidableAdjOfZ {N : ℕ} (z : Fin (N * (N - 1) / 2) → Bool) : DecidableRel (adjOfZ z) :=
  fun i j => by unfold adjOfZ; infer_instance

theorem adjOfZ_symm {N : ℕ} (z : Fin (N * (N - 1) / 2) → Bool) : Symmetric (adjOfZ z) := by
  intro i j ⟨h1, h2⟩
  exact ⟨by rw [min_comm, max_comm]; exact h1, h2.symm⟩

theorem adjOfZ_irr {N : ℕ} (z : Fin (N * (N - 1) / 2) → Bool) (i : Fin N) : ¬ adjOfZ z i i :=
  fun ⟨_, h⟩ => h rfl

theorem adjOfZ_of_lt {N : ℕ} (z : Fin (N * (N - 1) / 2) → Bool) (i j : Fin N)
    (hij : (i : ℕ) < (j : ℕ)) :
    adjOfZ z i j ↔ (List.ofFn z).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true := by
  unfold adjOfZ edgeIdx
  have hmin : min i.val j.val = i.val := min_eq_left (le_of_lt hij)
  have hmax : max i.val j.val = j.val := max_eq_right (le_of_lt hij)
  have hne : i ≠ j := fun h => by subst h; omega
  rw [hmin, hmax]
  exact ⟨fun h => h.1, fun h => ⟨h, hne⟩⟩

theorem card_ordEdges_adjOfZ {N : ℕ} (z : Fin (N * (N - 1) / 2) → Bool) :
    (ordEdges (adjOfZ z)).card =
      2 * (Finset.univ.filter fun b : Fin (N * (N - 1) / 2) => z b = true).card := by
  let L := Finset.univ.filter fun p : Fin N × Fin N => (p.1 : ℕ) < (p.2 : ℕ) ∧ adjOfZ z p.1 p.2
  let R := Finset.univ.filter fun p : Fin N × Fin N => (p.2 : ℕ) < (p.1 : ℕ) ∧ adjOfZ z p.1 p.2
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
  have hunion : L ∪ R = ordEdges (adjOfZ z) := by
    ext ⟨i, j⟩
    simp only [L, R, ordEdges, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h.2) with hlt | hlt
      · exact Or.inl ⟨hlt, h⟩
      · exact Or.inr ⟨hlt, h⟩
  have hLR : L.card = R.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, adjOfZ_symm z hp.2⟩
    · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hp.1, adjOfZ_symm z hp.2⟩
  have hLz : L.card = (Finset.univ.filter fun b : Fin (N * (N - 1) / 2) => z b = true).card := by
    refine Finset.card_bij
      (fun p hp => (⟨edgeIdx p.1.val p.2.val,
        edgeIdx_lt p.1.val p.2.val N (Finset.mem_filter.mp hp).2.1 p.2.isLt⟩ : Fin (N * (N - 1) / 2)))
      ?_ ?_ ?_
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      have hget := (adjOfZ_of_lt z p.1 p.2 hp'.1).mp hp'.2
      have hlt : p.2.val * (p.2.val - 1) / 2 + p.1.val < N * (N - 1) / 2 :=
        edgeIdx_lt p.1.val p.2.val N hp'.1 p.2.isLt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, dite_true, Option.getD_some] at hget
      exact hget
    · intro p1 hp1 p2 hp2 h
      have h1 := (Finset.mem_filter.mp hp1).2.1
      have h2 := (Finset.mem_filter.mp hp2).2.1
      have heq := congrArg Fin.val h
      have ⟨hi, hj⟩ := edgeIdx_inj h1 h2 heq
      exact Prod.ext (Fin.ext hi) (Fin.ext hj)
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      obtain ⟨i, j, hij, hjN, heq⟩ := edgeIdx_surj N b.val b.isLt
      refine ⟨(⟨i, by omega⟩, ⟨j, hjN⟩), ?_, Fin.ext heq⟩
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hij, (adjOfZ_of_lt z ⟨i, by omega⟩ ⟨j, hjN⟩ hij).mpr ?_⟩
      have hlt : j * (j - 1) / 2 + i < N * (N - 1) / 2 := by
        change edgeIdx i j < _; rw [heq]; exact b.isLt
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, dite_true, Option.getD_some]
      have hfin : (⟨j * (j - 1) / 2 + i, hlt⟩ : Fin (N * (N - 1) / 2)) = b := Fin.ext heq
      rw [hfin]; exact hb
  rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hLR, hLz]; omega

end PEqualNP.Outside.L_clb_844_aux

theorem PEqualNP.Outside.L_clb_844 : ∀ N r : ℕ, 1 ≤ r → 2 * r + 1 ≤ N →
  ∀ z : Fin (N * (N - 1) / 2) → Bool,
    (¬ ∃ K : Finset (Fin N), K.card = r + 1 ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
      (List.ofFn z).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) →
    N * (N - 1) / 2 - (N % r) * ((N / r + 1) * (N / r) / 2)
        - (r - N % r) * ((N / r) * (N / r - 1) / 2) + 1 <
      (Finset.univ.filter (fun b : Fin (N * (N - 1) / 2) => z b = true)).card + N / r →
    ∃ col : Fin N → Fin r, ∀ i j : Fin N, (i : ℕ) < (j : ℕ) →
      (List.ofFn z).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true →
      col i ≠ col j := by
  intro N r hr hN z hnoK hedge
  have hnoK' : ¬ ∃ K : Finset (Fin N), K.card = r + 1 ∧
      ∀ x ∈ K, ∀ y ∈ K, x ≠ y → PEqualNP.Outside.L_clb_844_aux.adjOfZ z x y := by
    rintro ⟨K, hKc, hKclq⟩
    refine hnoK ⟨K, hKc, fun i hi j hj hij => ?_⟩
    exact (PEqualNP.Outside.L_clb_844_aux.adjOfZ_of_lt z i j hij).mp
      (hKclq i hi j hj (fun h => by subst h; omega))
  have hedge' : 2 * (PEqualNP.Outside.L_clb_844_aux.turanNum (Fintype.card (Fin N)) r : ℤ) + 4 ≤
      ((PEqualNP.Outside.L_clb_844_aux.ordEdges (PEqualNP.Outside.L_clb_844_aux.adjOfZ z)).card : ℤ) +
        2 * ((Fintype.card (Fin N) / r : ℕ) : ℤ) := by
    rw [Fintype.card_fin, PEqualNP.Outside.L_clb_844_aux.card_ordEdges_adjOfZ]
    have hlt : PEqualNP.Outside.L_clb_844_aux.turanNum N r + 1 <
        (Finset.univ.filter (fun b : Fin (N * (N - 1) / 2) => z b = true)).card + N / r := hedge
    have hle : 2 * PEqualNP.Outside.L_clb_844_aux.turanNum N r + 4 ≤
        2 * (Finset.univ.filter (fun b : Fin (N * (N - 1) / 2) => z b = true)).card + 2 * (N / r) := by
      omega
    exact_mod_cast hle
  obtain ⟨col, hcol⟩ := PEqualNP.Outside.L_clb_844_aux.brouwer_turan_stability r hr
    (PEqualNP.Outside.L_clb_844_aux.adjOfZ z)
    (PEqualNP.Outside.L_clb_844_aux.adjOfZ_symm z)
    (PEqualNP.Outside.L_clb_844_aux.adjOfZ_irr z)
    (by rw [Fintype.card_fin]; exact hN) hnoK' hedge'
  exact ⟨col, fun i j hij he => hcol i j ((PEqualNP.Outside.L_clb_844_aux.adjOfZ_of_lt z i j hij).mpr he)⟩
