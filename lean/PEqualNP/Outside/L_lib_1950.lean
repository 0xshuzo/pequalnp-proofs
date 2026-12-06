import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1950

theorem disj_filter {T β : Type*} (S : Finset T) (g : T → β) (F G : β) (hFG : F ≠ G)
    (dF : DecidablePred fun t => g t = F) (dG : DecidablePred fun t => g t = G) :
    Disjoint (@Finset.filter T (fun t => g t = F) dF S) (@Finset.filter T (fun t => g t = G) dG S) := by
  rw [Finset.disjoint_left]
  intro t h1 h2
  exact hFG ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

theorem amgm_pow {ι : Type*} (C : Finset ι) (z : ι → ℚ) (hz : ∀ i ∈ C, 0 ≤ z i) :
    (C.card : ℚ) ^ C.card * ∏ i ∈ C, z i ≤ (∑ i ∈ C, z i) ^ C.card := by
  have key : (C.card : ℝ) ^ C.card * ∏ i ∈ C, (z i : ℝ) ≤ (∑ i ∈ C, (z i : ℝ)) ^ C.card := by
    rcases C.eq_empty_or_nonempty with hC | hne
    · subst hC
      simp
    have hc : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hne.card_pos
    have hz' : ∀ i ∈ C, (0 : ℝ) ≤ (z i : ℝ) := fun i hi => by exact_mod_cast hz i hi
    have h := Real.geom_mean_le_arith_mean_weighted C (fun _ => (C.card : ℝ)⁻¹) (fun i => (z i : ℝ))
      (fun i _ => (inv_pos.mpr hc).le)
      (by rw [Finset.sum_const, nsmul_eq_mul]; exact mul_inv_cancel₀ hc.ne') hz'
    have h2 : (∏ i ∈ C, ((z i : ℝ) ^ ((C.card : ℝ)⁻¹))) ^ C.card = ∏ i ∈ C, (z i : ℝ) := by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i hi => Real.rpow_inv_natCast_pow (hz' i hi) hne.card_pos.ne'
    have h3 := pow_le_pow_left₀ (Finset.prod_nonneg fun i hi => Real.rpow_nonneg (hz' i hi) _) h C.card
    rw [h2, ← Finset.mul_sum, mul_pow, inv_pow] at h3
    have hcp : (0 : ℝ) < (C.card : ℝ) ^ C.card := pow_pos hc _
    calc (C.card : ℝ) ^ C.card * ∏ i ∈ C, (z i : ℝ)
        ≤ (C.card : ℝ) ^ C.card * (((C.card : ℝ) ^ C.card)⁻¹ * (∑ i ∈ C, (z i : ℝ)) ^ C.card) :=
          mul_le_mul_of_nonneg_left h3 hcp.le
      _ = (∑ i ∈ C, (z i : ℝ)) ^ C.card := by rw [← mul_assoc, mul_inv_cancel₀ hcp.ne', one_mul]
  exact_mod_cast key

theorem pow_sum_le {τ : Type*} (T : Finset τ) (μ σ : τ → ℚ) (κ : ℚ) (s : ℕ) (hs : s ≠ 0) (hκ : 0 ≤ κ)
    (hμ : ∀ t ∈ T, 0 ≤ μ t) (hσ : ∀ t ∈ T, 0 ≤ σ t) (h : ∀ t ∈ T, κ ≤ σ t ^ s) :
    κ * (∑ t ∈ T, μ t) ^ s ≤ (∑ t ∈ T, μ t * σ t) ^ s := by
  have key : (κ : ℝ) * (∑ t ∈ T, (μ t : ℝ)) ^ s ≤ (∑ t ∈ T, (μ t : ℝ) * (σ t : ℝ)) ^ s := by
    have hκ' : (0 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
    have hβ0 : (0 : ℝ) ≤ (κ : ℝ) ^ ((s : ℝ)⁻¹) := Real.rpow_nonneg hκ' _
    have hβs : ((κ : ℝ) ^ ((s : ℝ)⁻¹)) ^ s = (κ : ℝ) := Real.rpow_inv_natCast_pow hκ' hs
    have hle : ∀ t ∈ T, (κ : ℝ) ^ ((s : ℝ)⁻¹) ≤ (σ t : ℝ) := by
      intro t ht
      have h1 : ((κ : ℝ) ^ ((s : ℝ)⁻¹)) ^ s ≤ (σ t : ℝ) ^ s := by
        rw [hβs]
        exact_mod_cast h t ht
      exact le_of_pow_le_pow_left₀ hs (by exact_mod_cast hσ t ht) h1
    have h2 : (κ : ℝ) ^ ((s : ℝ)⁻¹) * ∑ t ∈ T, (μ t : ℝ) ≤ ∑ t ∈ T, (μ t : ℝ) * (σ t : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hle t ht) (by exact_mod_cast hμ t ht)
    have hsum0 : (0 : ℝ) ≤ ∑ t ∈ T, (μ t : ℝ) := Finset.sum_nonneg fun t ht => by exact_mod_cast hμ t ht
    calc (κ : ℝ) * (∑ t ∈ T, (μ t : ℝ)) ^ s = ((κ : ℝ) ^ ((s : ℝ)⁻¹) * ∑ t ∈ T, (μ t : ℝ)) ^ s := by
          rw [mul_pow, hβs]
      _ ≤ (∑ t ∈ T, (μ t : ℝ) * (σ t : ℝ)) ^ s := pow_le_pow_left₀ (mul_nonneg hβ0 hsum0) h2 s
  exact_mod_cast key

theorem chain_le_one {A : Type*} [Fintype A] : ∀ (n : ℕ) (h : Fin n → (Fin n → A) → ℚ),
    (∀ r t, 0 ≤ h r t) →
    (∀ (r : Fin n) (s t : Fin n → A), (∀ j : Fin n, j ≤ r → s j = t j) → h r s = h r t) →
    (∀ (r : Fin n) (t : Fin n → A), ∑ y : A, h r (Function.update t r y) ≤ 1) →
    ∑ t : Fin n → A, ∏ r, h r t ≤ 1 := by
  intro n
  induction n with
  | zero =>
    intro h _ _ _
    simp
  | succ n ih =>
    intro h h0 had hsum
    rcases isEmpty_or_nonempty A with hA | hA
    · have hE : IsEmpty (Fin (n + 1) → A) := ⟨fun t => hA.elim (t 0)⟩
      rw [Finset.univ_eq_empty, Finset.sum_empty]
      exact zero_le_one
    obtain ⟨y0⟩ := hA
    have hre : ∑ t : Fin (n + 1) → A, ∏ r, h r t
        = ∑ t' : Fin n → A, ∑ y : A, ∏ r, h r (Fin.snoc t' y) := by
      rw [← (Fin.snocEquiv (fun _ => A)).sum_comp, Fintype.sum_prod_type_right]
      rfl
    have hindep : ∀ (r : Fin n) (t' : Fin n → A) (y : A),
        h r.castSucc (Fin.snoc t' y) = h r.castSucc (Fin.snoc t' y0) := by
      intro r t' y
      apply had
      intro j hj
      induction j using Fin.lastCases with
      | last =>
        exfalso
        have h1 : (Fin.last n).val ≤ r.castSucc.val := hj
        have h2 := r.isLt
        simp at h1
        omega
      | cast j => rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    have hih := ih (fun r t' => h r.castSucc (Fin.snoc t' y0)) (fun r t' => h0 _ _)
      (by
        intro r s t hst
        apply had
        intro j hj
        induction j using Fin.lastCases with
        | last =>
          exfalso
          have h1 : (Fin.last n).val ≤ r.castSucc.val := hj
          have h2 := r.isLt
          simp at h1
          omega
        | cast j =>
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hst j (by exact_mod_cast hj))
      (by
        intro r t
        have h1 := hsum r.castSucc (Fin.snoc t y0)
        have h2 : ∀ y : A, h r.castSucc (Fin.snoc (Function.update t r y) y0)
            = h r.castSucc (Function.update (Fin.snoc t y0) r.castSucc y) := by
          intro y
          rw [Fin.snoc_update]
        rw [Finset.sum_congr rfl fun y _ => h2 y]
        exact h1)
    rw [hre]
    calc ∑ t' : Fin n → A, ∑ y : A, ∏ r, h r (Fin.snoc t' y)
        = ∑ t' : Fin n → A, (∏ r : Fin n, h r.castSucc (Fin.snoc t' y0)) * ∑ y : A, h (Fin.last n) (Fin.snoc t' y) := by
          refine Finset.sum_congr rfl fun t' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Fin.prod_univ_castSucc]
          congr 1
          exact Finset.prod_congr rfl fun r _ => hindep r t' y
      _ ≤ ∑ t' : Fin n → A, (∏ r : Fin n, h r.castSucc (Fin.snoc t' y0)) * 1 := by
          refine Finset.sum_le_sum fun t' _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun r _ => h0 _ _)
          have h1 := hsum (Fin.last n) (Fin.snoc t' y0)
          have h2 : ∀ y : A, h (Fin.last n) (Function.update (Fin.snoc t' y0) (Fin.last n) y)
              = h (Fin.last n) (Fin.snoc t' y) := by
            intro y
            rw [Fin.update_snoc_last]
          rw [Finset.sum_congr rfl fun y _ => h2 y] at h1
          exact h1
      _ ≤ 1 := by
          simp only [mul_one]
          exact hih

def bfun {X : Type*} (w : X → ℚ) (hit : Finset X) (ms : ℚ) (d : ∀ v, Decidable (v ∈ hit)) (v : X) : ℚ :=
  @ite ℚ (v ∈ hit) (d v) 0 (w v / ms)

theorem bfun_nonneg {X : Type*} (w : X → ℚ) (hit : Finset X) (ms : ℚ) (d : ∀ v, Decidable (v ∈ hit))
    (hw : ∀ v, 0 ≤ w v) (hms : 0 ≤ ms) (v : X) : 0 ≤ bfun w hit ms d v := by
  unfold bfun
  split
  · exact le_refl 0
  · exact div_nonneg (hw v) hms

theorem bfun_mul_le {X : Type*} (w : X → ℚ) (hit : Finset X) (ms : ℚ) (d : ∀ v, Decidable (v ∈ hit))
    (hw : ∀ v, 0 ≤ w v) (hms : ms ≠ 0) (v : X) : ms * bfun w hit ms d v ≤ w v := by
  unfold bfun
  split
  · rw [mul_zero]
    exact hw v
  · rw [mul_div_cancel₀ _ hms]

theorem bfun_sum {X : Type*} [Fintype X] (w : X → ℚ) (hit : Finset X) (ms : ℚ) (d : ∀ v, Decidable (v ∈ hit))
    (hsum : ∑ v, w v = 1) (hms : ms = 1 - ∑ v ∈ hit, w v) (hms0 : ms ≠ 0) :
    ∑ v, bfun w hit ms d v = 1 := by
  classical
  have h1 : ∀ v, bfun w hit ms d v = (if v ∈ hit then 0 else w v) / ms := by
    intro v
    unfold bfun
    by_cases hv : v ∈ hit
    · rw [if_pos hv, if_pos hv, zero_div]
    · rw [if_neg hv, if_neg hv]
  rw [Finset.sum_congr rfl fun v _ => h1 v, ← Finset.sum_div]
  have h2 : ∑ v, (if v ∈ hit then 0 else w v) = ms := by
    have h3 : ∑ v, ((if v ∈ hit then 0 else w v) + (if v ∈ hit then w v else 0)) = 1 := by
      rw [← hsum]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v ∈ hit
      · rw [if_pos hv, if_pos hv, zero_add]
      · rw [if_neg hv, if_neg hv, add_zero]
    rw [Finset.sum_add_distrib] at h3
    have h4 : ∑ v, (if v ∈ hit then w v else 0) = ∑ v ∈ hit, w v := by
      rw [← Finset.sum_filter]
      congr 1
      ext v
      simp
    rw [h4] at h3
    rw [hms]
    linarith
  rw [h2]
  exact div_self hms0

def Pf {I X : Type*} [Fintype I] (a b : I → X → ℚ) (F : Finset I) (d : ∀ i, Decidable (i ∈ F)) (x : I → X) : ℚ :=
  ∏ i, @ite ℚ (i ∈ F) (d i) (a i (x i)) (b i (x i))

theorem Pf_nonneg {I X : Type*} [Fintype I] (a b : I → X → ℚ) (F : Finset I) (d : ∀ i, Decidable (i ∈ F))
    (ha : ∀ i v, 0 ≤ a i v) (hb : ∀ i v, 0 ≤ b i v) (x : I → X) : 0 ≤ Pf a b F d x := by
  unfold Pf
  refine Finset.prod_nonneg fun i _ => ?_
  split
  · exact ha i _
  · exact hb i _

theorem Pf_sum {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] (a b : I → X → ℚ) (F : Finset I)
    (d : ∀ i, Decidable (i ∈ F)) (ha : ∀ i, ∑ v, a i v = 1) (hb : ∀ i, ∑ v, b i v = 1) :
    ∑ x : I → X, Pf a b F d x = 1 := by
  unfold Pf
  have h := Finset.prod_univ_sum (fun _ : I => (Finset.univ : Finset X))
    (fun i v => @ite ℚ (i ∈ F) (d i) (a i v) (b i v))
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  refine Finset.prod_eq_one fun i _ => ?_
  split
  · exact ha i
  · exact hb i

theorem Pf_step {I X : Type*} [Fintype I] [DecidableEq I] (a b : I → X → ℚ) (F F' : Finset I)
    (d : ∀ i, Decidable (i ∈ F)) (d' : ∀ i, Decidable (i ∈ F')) (i0 : I) (hi0 : i0 ∉ F)
    (hF' : ∀ j, j ∈ F' ↔ j = i0 ∨ j ∈ F)
    (ha : ∀ i v, 0 ≤ a i v) (hb : ∀ i v, 0 ≤ b i v) (c : ℚ) (x : I → X)
    (hc : c * b i0 (x i0) ≤ a i0 (x i0)) :
    c * Pf a b F d x ≤ Pf a b F' d' x := by
  unfold Pf
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
    ← Finset.mul_prod_erase Finset.univ (fun i => @ite ℚ (i ∈ F') (d' i) (a i (x i)) (b i (x i))) (Finset.mem_univ i0)]
  have h1 : @ite ℚ (i0 ∈ F) (d i0) (a i0 (x i0)) (b i0 (x i0)) = b i0 (x i0) := if_neg hi0
  have h2 : @ite ℚ (i0 ∈ F') (d' i0) (a i0 (x i0)) (b i0 (x i0)) = a i0 (x i0) := if_pos ((hF' i0).mpr (Or.inl rfl))
  have h3 : ∏ i ∈ Finset.univ.erase i0, @ite ℚ (i ∈ F') (d' i) (a i (x i)) (b i (x i))
      = ∏ i ∈ Finset.univ.erase i0, @ite ℚ (i ∈ F) (d i) (a i (x i)) (b i (x i)) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
    by_cases hiF : i ∈ F
    · rw [if_pos hiF, if_pos ((hF' i).mpr (Or.inr hiF))]
    · have hiF' : i ∉ F' := fun h => by
        rcases (hF' i).mp h with h | h
        · exact hne h
        · exact hiF h
      rw [if_neg hiF, if_neg hiF']
  rw [h1, h2, h3, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right hc (Finset.prod_nonneg fun i _ => ?_)
  split
  · exact ha i _
  · exact hb i _

theorem core {I Tr : Type*} [Fintype I] [DecidableEq I] [Fintype Tr] [DecidableEq Tr] (k : ℕ)
    (hcard : Fintype.card I = k)
    (pr : Finset I → Tr → ℚ) (L : I → Tr → ℚ) (E : Finset I → Finset Tr) (R ε : ℚ) (s : ℕ)
    (hpr0 : ∀ F t, 0 ≤ pr F t) (htot : ∀ F, ∑ t, pr F t ≤ 1)
    (hL0 : ∀ i t, 0 ≤ L i t)
    (hstep : ∀ (F : Finset I) (i : I) (t : Tr), i ∉ F → L i t * pr F t ≤ pr (insert i F) t)
    (hR0 : 0 ≤ R) (hR : ∀ (C : Finset I) (t : Tr), R ≤ ∏ i ∈ C, L i t)
    (hdisj : ∀ F G : Finset I, F ≠ G → Disjoint (E F) (E G))
    (hε1 : ε ≤ 1) (hs : 0 < s) (hsk : s ≤ k)
    (hgood : ∀ F : Finset I, k - F.card = s ∨ k - F.card = s - 1 → 1 - ε ≤ ∑ t ∈ E F, pr F t) :
    (((k - s + 1 : ℕ) : ℚ) * (1 - ε)) ^ s * R ≤ ε ^ s := by
  have hk1 : k - s + 1 ≤ k := by omega
  have h1ε : 0 ≤ 1 - ε := by linarith
  have hs0 : (0 : ℚ) ≤ (s : ℚ) ^ s := by positivity
  obtain ⟨Fs, hFs⟩ : ∃ Fs : Finset (Finset I), Fs = Finset.powersetCard (k - s) Finset.univ := ⟨_, rfl⟩
  obtain ⟨Fs', hFs'⟩ : ∃ Fs' : Finset (Finset I), Fs' = Finset.powersetCard (k - s + 1) Finset.univ := ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ S : Finset I → ℚ, ∀ F, S F = ∑ i ∈ Fᶜ, ∑ t ∈ E F, pr (insert i F) t :=
    ⟨_, fun _ => rfl⟩
  have hNs : Fs.card = k.choose (k - s) := by
    rw [hFs, Finset.card_powersetCard, Finset.card_univ, hcard]
  have hNs' : Fs'.card = k.choose (k - s + 1) := by
    rw [hFs', Finset.card_powersetCard, Finset.card_univ, hcard]
  have hmemFs : ∀ F, F ∈ Fs ↔ F.card = k - s := by
    intro F
    rw [hFs, Finset.mem_powersetCard]
    exact ⟨fun h => h.2, fun h => ⟨Finset.subset_univ _, h⟩⟩
  have hmemFs' : ∀ F, F ∈ Fs' ↔ F.card = k - s + 1 := by
    intro F
    rw [hFs', Finset.mem_powersetCard]
    exact ⟨fun h => h.2, fun h => ⟨Finset.subset_univ _, h⟩⟩
  have hSnn : ∀ F, 0 ≤ S F := by
    intro F
    rw [hSdef]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun t _ => hpr0 _ t
  have hvi : ∀ F ∈ Fs, ((s : ℚ) * (1 - ε)) ^ s * R ≤ S F ^ s := by
    intro F hF
    have hFc : F.card = k - s := (hmemFs F).mp hF
    have hCc : Fᶜ.card = s := by
      rw [Finset.card_compl, hcard, hFc]
      omega
    have hg : 1 - ε ≤ ∑ t ∈ E F, pr F t := hgood F (Or.inl (by omega))
    have hS : ∑ t ∈ E F, pr F t * ∑ i ∈ Fᶜ, L i t ≤ S F := by
      rw [hSdef, Finset.sum_comm]
      refine Finset.sum_le_sum fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [mul_comm]
      exact hstep F i t (Finset.mem_compl.mp hi)
    have hσ : ∀ t ∈ E F, (s : ℚ) ^ s * R ≤ (∑ i ∈ Fᶜ, L i t) ^ s := by
      intro t _
      have h := amgm_pow Fᶜ (fun i => L i t) (fun i _ => hL0 i t)
      rw [hCc] at h
      exact le_trans (mul_le_mul_of_nonneg_left (hR Fᶜ t) hs0) h
    have h2 := pow_sum_le (E F) (pr F) (fun t => ∑ i ∈ Fᶜ, L i t) ((s : ℚ) ^ s * R) s hs.ne'
      (mul_nonneg hs0 hR0) (fun t _ => hpr0 F t) (fun t _ => Finset.sum_nonneg fun i _ => hL0 i t) hσ
    have hsum0 : 0 ≤ ∑ t ∈ E F, pr F t * ∑ i ∈ Fᶜ, L i t :=
      Finset.sum_nonneg fun t _ => mul_nonneg (hpr0 F t) (Finset.sum_nonneg fun i _ => hL0 i t)
    calc ((s : ℚ) * (1 - ε)) ^ s * R = (s : ℚ) ^ s * R * (1 - ε) ^ s := by
          rw [mul_pow]
          ring
      _ ≤ (s : ℚ) ^ s * R * (∑ t ∈ E F, pr F t) ^ s :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1ε hg s) (mul_nonneg hs0 hR0)
      _ ≤ (∑ t ∈ E F, pr F t * ∑ i ∈ Fᶜ, L i t) ^ s := h2
      _ ≤ S F ^ s := pow_le_pow_left₀ hsum0 hS s
  have hdc : ∑ F ∈ Fs, S F = ∑ F' ∈ Fs', ∑ j ∈ F', ∑ t ∈ E (F'.erase j), pr F' t := by
    have e0 : ∑ F ∈ Fs, S F = ∑ F ∈ Fs, ∑ i ∈ Fᶜ, ∑ t ∈ E F, pr (insert i F) t :=
      Finset.sum_congr rfl fun F _ => hSdef F
    have e1 := Finset.sum_sigma' Fs (fun F => Fᶜ) (fun F i => ∑ t ∈ E F, pr (insert i F) t)
    have e2 := Finset.sum_sigma' Fs' (fun F' => F') (fun F' j => ∑ t ∈ E (F'.erase j), pr F' t)
    refine e0.trans (e1.trans (Eq.trans ?_ e2.symm))
    refine Finset.sum_bij' (fun x _ => ⟨insert x.2 x.1, x.2⟩) (fun y _ => ⟨y.1.erase y.2, y.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨F, i⟩ hx
      rw [Finset.mem_sigma] at hx ⊢
      obtain ⟨hF, hi⟩ := hx
      have hiF : i ∉ F := Finset.mem_compl.mp hi
      refine ⟨(hmemFs' _).mpr ?_, Finset.mem_insert_self i F⟩
      show (insert i F).card = k - s + 1
      rw [Finset.card_insert_of_notMem hiF, (hmemFs F).mp hF]
    · rintro ⟨F', j⟩ hy
      rw [Finset.mem_sigma] at hy ⊢
      obtain ⟨hF', hj⟩ := hy
      refine ⟨(hmemFs _).mpr ?_, Finset.mem_compl.mpr (Finset.notMem_erase j F')⟩
      show (F'.erase j).card = k - s
      rw [Finset.card_erase_of_mem hj, (hmemFs' F').mp hF']
      omega
    · rintro ⟨F, i⟩ hx
      rw [Finset.mem_sigma] at hx
      have hiF : i ∉ F := Finset.mem_compl.mp hx.2
      simp only [Finset.erase_insert hiF]
    · rintro ⟨F', j⟩ hy
      rw [Finset.mem_sigma] at hy
      simp only [Finset.insert_erase hy.2]
    · rintro ⟨F, i⟩ hx
      rw [Finset.mem_sigma] at hx
      have hiF : i ∉ F := Finset.mem_compl.mp hx.2
      simp only [Finset.erase_insert hiF]
  have hvii : ∀ F' ∈ Fs', ∑ j ∈ F', ∑ t ∈ E (F'.erase j), pr F' t ≤ ε := by
    intro F' hF'
    have hF'c : F'.card = k - s + 1 := (hmemFs' F').mp hF'
    have hg : 1 - ε ≤ ∑ t ∈ E F', pr F' t := hgood F' (Or.inr (by omega))
    have hpd : (↑F' : Set I).PairwiseDisjoint (fun j => E (F'.erase j)) := by
      intro j hj j' hj' hne
      show Disjoint (E (F'.erase j)) (E (F'.erase j'))
      apply hdisj
      intro heq
      have h1 : j ∈ F'.erase j' := Finset.mem_erase.mpr ⟨hne, Finset.mem_coe.mp hj⟩
      rw [← heq] at h1
      exact Finset.notMem_erase j F' h1
    have hbu : ∑ j ∈ F', ∑ t ∈ E (F'.erase j), pr F' t
        = ∑ t ∈ F'.biUnion (fun j => E (F'.erase j)), pr F' t := (Finset.sum_biUnion hpd).symm
    have hd2 : Disjoint (F'.biUnion (fun j => E (F'.erase j))) (E F') := by
      rw [Finset.disjoint_biUnion_left]
      intro j hj
      apply hdisj
      intro heq
      have h1 : j ∈ F' := hj
      rw [← heq] at h1
      exact Finset.notMem_erase j F' h1
    have hun : ∑ t ∈ F'.biUnion (fun j => E (F'.erase j)), pr F' t + ∑ t ∈ E F', pr F' t ≤ 1 := by
      rw [← Finset.sum_union hd2]
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun t _ _ => hpr0 F' t)) (htot F')
    rw [hbu]
    linarith
  have hsumS : ∑ F ∈ Fs, S F ≤ (Fs'.card : ℚ) * ε := by
    rw [hdc]
    calc ∑ F' ∈ Fs', ∑ j ∈ F', ∑ t ∈ E (F'.erase j), pr F' t ≤ ∑ F' ∈ Fs', ε := Finset.sum_le_sum hvii
      _ = (Fs'.card : ℚ) * ε := by rw [Finset.sum_const, nsmul_eq_mul]
  have h3 := pow_sum_le Fs (fun _ => (1 : ℚ)) S (((s : ℚ) * (1 - ε)) ^ s * R) s hs.ne'
    (mul_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg s) h1ε) _) hR0) (fun _ _ => zero_le_one)
    (fun F _ => hSnn F) hvi
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at h3
  have h4 : (∑ F ∈ Fs, S F) ^ s ≤ ((Fs'.card : ℚ) * ε) ^ s :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun F _ => hSnn F) hsumS s
  have hchoose : (s : ℚ) * (Fs.card : ℚ) = ((k - s + 1 : ℕ) : ℚ) * (Fs'.card : ℚ) := by
    have h := Nat.choose_succ_right_eq k (k - s)
    have h' : k - (k - s) = s := by omega
    rw [h'] at h
    rw [hNs, hNs']
    have h2 : ((k.choose (k - s + 1) * (k - s + 1) : ℕ) : ℚ) = ((k.choose (k - s) * s : ℕ) : ℚ) := by
      rw [h]
    rw [Nat.cast_mul, Nat.cast_mul] at h2
    linarith
  have hN' : (0 : ℚ) < (Fs'.card : ℚ) := by
    rw [hNs']
    exact_mod_cast Nat.choose_pos hk1
  have h5 : (((k - s + 1 : ℕ) : ℚ) * (1 - ε)) ^ s * R * (Fs'.card : ℚ) ^ s ≤ ε ^ s * (Fs'.card : ℚ) ^ s := by
    have h6 : (((k - s + 1 : ℕ) : ℚ) * (1 - ε)) ^ s * (Fs'.card : ℚ) ^ s
        = ((s : ℚ) * (1 - ε)) ^ s * (Fs.card : ℚ) ^ s := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      linear_combination (-(1 - ε)) * hchoose
    calc (((k - s + 1 : ℕ) : ℚ) * (1 - ε)) ^ s * R * (Fs'.card : ℚ) ^ s
        = ((s : ℚ) * (1 - ε)) ^ s * R * (Fs.card : ℚ) ^ s := by linear_combination R * h6
      _ ≤ (∑ F ∈ Fs, S F) ^ s := h3
      _ ≤ ((Fs'.card : ℚ) * ε) ^ s := h4
      _ = ε ^ s * (Fs'.card : ℚ) ^ s := by rw [mul_pow, mul_comm]
  exact le_of_mul_le_mul_right h5 (pow_pos hN' s)

theorem two_pt_real (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    ((x : ℝ) + y) ^ (x + y) ≤ (2 * (x : ℝ)) ^ x * (2 * (y : ℝ)) ^ y := by
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx
  have hyr : (0 : ℝ) < y := by exact_mod_cast hy
  have hs : (0 : ℝ) < (x : ℝ) + y := by positivity
  have hp1 : (0 : ℝ) < ((x : ℝ) + y) / (2 * x) := by positivity
  have hp2 : (0 : ℝ) < ((x : ℝ) + y) / (2 * y) := by positivity
  have hw : (x : ℝ) / (x + y) + (y : ℝ) / (x + y) = 1 := by
    field_simp
  have key := Real.geom_mean_le_arith_mean2_weighted (w₁ := (x : ℝ) / (x + y)) (w₂ := (y : ℝ) / (x + y))
    (p₁ := ((x : ℝ) + y) / (2 * x)) (p₂ := ((x : ℝ) + y) / (2 * y))
    (by positivity) (by positivity) hp1.le hp2.le hw
  have hrhs : (x : ℝ) / (x + y) * (((x : ℝ) + y) / (2 * x)) + (y : ℝ) / (x + y) * (((x : ℝ) + y) / (2 * y)) = 1 := by
    field_simp
    ring
  rw [hrhs] at key
  have h2 := pow_le_one₀ (n := x + y) (by positivity) key
  have e1 : (x : ℝ) / (x + y) * ((x + y : ℕ) : ℝ) = ((x : ℕ) : ℝ) := by
    push_cast
    field_simp
  have e2 : (y : ℝ) / (x + y) * ((x + y : ℕ) : ℝ) = ((y : ℕ) : ℝ) := by
    push_cast
    field_simp
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hp1.le, ← Real.rpow_mul hp2.le,
    e1, e2, Real.rpow_natCast, Real.rpow_natCast, div_pow, div_pow, div_mul_div_comm,
    div_le_one (by positivity), ← pow_add] at h2
  exact h2

theorem two_pt (x y : ℕ) : (x + y) ^ (x + y) ≤ (2 * x) ^ x * (2 * y) ^ y := by
  rcases Nat.eq_zero_or_pos x with hx | hx
  · subst hx
    simp only [zero_add, mul_zero, pow_zero, one_mul]
    exact Nat.pow_le_pow_left (by omega) y
  rcases Nat.eq_zero_or_pos y with hy | hy
  · subst hy
    simp only [add_zero, mul_zero, pow_zero, mul_one]
    exact Nat.pow_le_pow_left (by omega) x
  have h := two_pt_real x y hx hy
  exact_mod_cast h

theorem two_pt_k (k j : ℕ) (hj : j ≤ k) : k ^ k ≤ 2 ^ k * (j ^ j * (k - j) ^ (k - j)) := by
  have h := two_pt j (k - j)
  have e : j + (k - j) = k := by omega
  rw [e] at h
  calc k ^ k ≤ (2 * j) ^ j * (2 * (k - j)) ^ (k - j) := h
    _ = 2 ^ (j + (k - j)) * (j ^ j * (k - j) ^ (k - j)) := by
      rw [mul_pow, mul_pow, pow_add]
      ring
    _ = 2 ^ k * (j ^ j * (k - j) ^ (k - j)) := by rw [e]

theorem prod_shift (k : ℕ) :
    ∏ i ∈ Finset.range k, (i + 1) ^ ((k - i) * Nat.choose k i)
      = ∏ j ∈ Finset.range (k + 1), j ^ (j * Nat.choose k j) := by
  rw [Finset.prod_range_succ']
  simp only [zero_mul, pow_zero, mul_one]
  refine Finset.prod_congr rfl ?_
  intro i _
  have h := Nat.choose_succ_right_eq k i
  have e : (k - i) * Nat.choose k i = (i + 1) * Nat.choose k (i + 1) := by
    calc (k - i) * Nat.choose k i = Nat.choose k i * (k - i) := Nat.mul_comm _ _
      _ = Nat.choose k (i + 1) * (i + 1) := h.symm
      _ = (i + 1) * Nat.choose k (i + 1) := Nat.mul_comm _ _
  rw [e]

theorem prod_reflect (k : ℕ) :
    ∏ j ∈ Finset.range (k + 1), j ^ (j * Nat.choose k j)
      = ∏ j ∈ Finset.range (k + 1), (k - j) ^ ((k - j) * Nat.choose k j) := by
  have h := Finset.prod_range_reflect (fun j => j ^ (j * Nat.choose k j)) (k + 1)
  rw [← h]
  refine Finset.prod_congr rfl ?_
  intro j hj
  have hj' : j ≤ k := by
    have := Finset.mem_range.mp hj
    omega
  have e : k + 1 - 1 - j = k - j := by omega
  simp only [e, Nat.choose_symm hj']

theorem key_nat (k : ℕ) (hk : 0 < k) :
    k ^ (k * 2 ^ (k - 1))
      ≤ 2 ^ (k * 2 ^ (k - 1)) * ∏ i ∈ Finset.range k, (i + 1) ^ ((k - i) * Nat.choose k i) := by
  rw [prod_shift]
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = ∏ j ∈ Finset.range (k + 1), j ^ (j * Nat.choose k j) := ⟨_, rfl⟩
  rw [← hA]
  have hAA : A * A = ∏ j ∈ Finset.range (k + 1), (j ^ j * (k - j) ^ (k - j)) ^ Nat.choose k j := by
    have hA2 : A = ∏ j ∈ Finset.range (k + 1), (k - j) ^ ((k - j) * Nat.choose k j) := by
      rw [hA, prod_reflect]
    calc A * A = (∏ j ∈ Finset.range (k + 1), j ^ (j * Nat.choose k j))
          * ∏ j ∈ Finset.range (k + 1), (k - j) ^ ((k - j) * Nat.choose k j) := by
            rw [← hA, ← hA2]
      _ = ∏ j ∈ Finset.range (k + 1), (j ^ j * (k - j) ^ (k - j)) ^ Nat.choose k j := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl ?_
            intro j _
            rw [mul_pow, ← pow_mul, ← pow_mul]
  have h1 : k ^ (k * 2 ^ k) = ∏ j ∈ Finset.range (k + 1), (k ^ k) ^ Nat.choose k j := by
    rw [Finset.prod_pow_eq_pow_sum, Nat.sum_range_choose, ← pow_mul]
  have h2 : ∏ j ∈ Finset.range (k + 1), (k ^ k) ^ Nat.choose k j
      ≤ ∏ j ∈ Finset.range (k + 1), (2 ^ k * (j ^ j * (k - j) ^ (k - j))) ^ Nat.choose k j := by
    refine Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) ?_
    intro j hj
    have hj' : j ≤ k := by
      have := Finset.mem_range.mp hj
      omega
    exact Nat.pow_le_pow_left (two_pt_k k j hj') _
  have hs : 2 ^ (k * 2 ^ k) = ∏ j ∈ Finset.range (k + 1), (2 ^ k) ^ Nat.choose k j := by
    rw [Finset.prod_pow_eq_pow_sum, Nat.sum_range_choose, ← pow_mul]
  have h3 : ∏ j ∈ Finset.range (k + 1), (2 ^ k * (j ^ j * (k - j) ^ (k - j))) ^ Nat.choose k j
      = 2 ^ (k * 2 ^ k) * (A * A) := by
    rw [hAA, hs, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro j _
    rw [mul_pow]
  have e : k * 2 ^ k = k * 2 ^ (k - 1) * 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, mul_assoc]
  have h4 : (k ^ (k * 2 ^ (k - 1))) ^ 2 ≤ (2 ^ (k * 2 ^ (k - 1)) * A) ^ 2 := by
    calc (k ^ (k * 2 ^ (k - 1))) ^ 2 = k ^ (k * 2 ^ k) := by rw [← pow_mul, e]
      _ ≤ 2 ^ (k * 2 ^ k) * (A * A) := by
        rw [h1, ← h3]
        exact h2
      _ = (2 ^ (k * 2 ^ (k - 1)) * A) ^ 2 := by rw [mul_pow, ← pow_mul, e, sq A]
  exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h4

theorem sum_choose_lt (k : ℕ) : ∑ i ∈ Finset.range k, Nat.choose k i = 2 ^ k - 1 := by
  have h := Nat.sum_range_choose k
  rw [Finset.sum_range_succ, Nat.choose_self] at h
  omega

theorem sum_weighted (k : ℕ) (hk : 0 < k) :
    ∑ i ∈ Finset.range k, (k - i) * Nat.choose k i = k * 2 ^ (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, ← Nat.sum_range_choose m, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  have h1 := Nat.choose_succ_right_eq (m + 1) i
  have h2 := Nat.add_one_mul_choose_eq m i
  calc (m + 1 - i) * (m + 1).choose i = (m + 1).choose i * (m + 1 - i) := Nat.mul_comm _ _
    _ = (m + 1).choose (i + 1) * (i + 1) := h1.symm
    _ = (m + 1) * m.choose i := h2.symm

theorem term_id (a b r : ℚ) (e n c : ℕ) :
    ((a * b) ^ e * r ^ n) ^ c = a ^ (e * c) * b ^ (e * c) * r ^ (n * c) := by
  rw [pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow, ← mul_pow]

theorem part1_of_part2 (k n : ℕ) (hk : 0 < k) (ρ ε : ℚ) (hρ : 0 < ρ) (hε : 0 < ε) (hε1 : ε < 1)
    (h : ∀ s : ℕ, 0 < s → s ≤ k → (((k - s + 1 : ℕ) : ℚ) * (1 - ε)) ^ s * ρ ^ n ≤ ε ^ s) :
    ((k : ℚ) * (1 - ε)) ^ (k * 2 ^ (k - 1)) * ρ ^ (n * (2 ^ k - 1)) ≤ (2 * ε) ^ (k * 2 ^ (k - 1)) := by
  have h1e : (0 : ℚ) ≤ 1 - ε := by linarith
  have hnn : ∀ i ∈ Finset.range k,
      (0 : ℚ) ≤ ((((i + 1 : ℕ) : ℚ) * (1 - ε)) ^ (k - i) * ρ ^ n) ^ Nat.choose k i := by
    intro i _
    exact pow_nonneg (mul_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) h1e) _) (pow_nonneg hρ.le _)) _
  have hstep : ∀ i ∈ Finset.range k,
      ((((i + 1 : ℕ) : ℚ) * (1 - ε)) ^ (k - i) * ρ ^ n) ^ Nat.choose k i
        ≤ (ε ^ (k - i)) ^ Nat.choose k i := by
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    have h0 := h (k - i) (by omega) (by omega)
    have e : k - (k - i) + 1 = i + 1 := by omega
    rw [e] at h0
    exact pow_le_pow_left₀
      (mul_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) h1e) _) (pow_nonneg hρ.le _)) h0 _
  have hprod := Finset.prod_le_prod₀ hnn hstep
  have hL : ∏ i ∈ Finset.range k, ((((i + 1 : ℕ) : ℚ) * (1 - ε)) ^ (k - i) * ρ ^ n) ^ Nat.choose k i
      = ((∏ i ∈ Finset.range k, (i + 1) ^ ((k - i) * Nat.choose k i) : ℕ) : ℚ)
        * (1 - ε) ^ (k * 2 ^ (k - 1)) * ρ ^ (n * (2 ^ k - 1)) := by
    rw [← sum_weighted k hk, ← sum_choose_lt k, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_pow_eq_pow_sum, Nat.cast_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro i _
    push_cast
    exact term_id _ _ _ _ _ _
  have hR : ∏ i ∈ Finset.range k, (ε ^ (k - i)) ^ Nat.choose k i = ε ^ (k * 2 ^ (k - 1)) := by
    rw [← sum_weighted k hk, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl ?_
    intro i _
    rw [← pow_mul]
  rw [hL, hR] at hprod
  have hnat := key_nat k hk
  have hq : (k : ℚ) ^ (k * 2 ^ (k - 1))
      ≤ 2 ^ (k * 2 ^ (k - 1)) * ((∏ i ∈ Finset.range k, (i + 1) ^ ((k - i) * Nat.choose k i) : ℕ) : ℚ) := by
    exact_mod_cast hnat
  obtain ⟨B, hB⟩ : ∃ B : ℚ,
      B = ((∏ i ∈ Finset.range k, (i + 1) ^ ((k - i) * Nat.choose k i) : ℕ) : ℚ) := ⟨_, rfl⟩
  rw [← hB] at hprod hq
  have hnn2 : (0 : ℚ) ≤ (1 - ε) ^ (k * 2 ^ (k - 1)) * ρ ^ (n * (2 ^ k - 1)) :=
    mul_nonneg (pow_nonneg h1e _) (pow_nonneg hρ.le _)
  calc ((k : ℚ) * (1 - ε)) ^ (k * 2 ^ (k - 1)) * ρ ^ (n * (2 ^ k - 1))
      = (k : ℚ) ^ (k * 2 ^ (k - 1)) * ((1 - ε) ^ (k * 2 ^ (k - 1)) * ρ ^ (n * (2 ^ k - 1))) := by
        rw [mul_pow, mul_assoc]
    _ ≤ 2 ^ (k * 2 ^ (k - 1)) * B * ((1 - ε) ^ (k * 2 ^ (k - 1)) * ρ ^ (n * (2 ^ k - 1))) :=
        mul_le_mul_of_nonneg_right hq hnn2
    _ = 2 ^ (k * 2 ^ (k - 1)) * (B * (1 - ε) ^ (k * 2 ^ (k - 1)) * ρ ^ (n * (2 ^ k - 1))) := by ring
    _ ≤ 2 ^ (k * 2 ^ (k - 1)) * ε ^ (k * 2 ^ (k - 1)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (2 * ε) ^ (k * 2 ^ (k - 1)) := by rw [mul_pow]

end PEqualNP.Outside.L_lib_1950

theorem PEqualNP.Outside.L_lib_1950 : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ k a q n : Nat, 0 < k →
  let I := Fin k
  let X := Fin a
  let Q := Fin q
  let A := I → X
  let Trace := Fin n → A
  ∀ (w : Q → I → X → ℚ) (hit : Q → I → Finset X),
  (∀ u i, (∀ v, 0 ≤ w u i v) ∧ Finset.univ.sum (w u i) = 1) →
  let miss := fun (u : Q) (i : I) => 1 - (hit u i).sum (w u i)
  ∀ (ρ ε : ℚ), 0 < ρ → 0 < ε → ε < 1 →
  (∀ u : Q, ρ ≤ Finset.univ.prod (miss u)) →
  let P := fun (openSet : Finset I) (u : Q) (x : A) =>
    Finset.univ.prod (fun i : I => if i ∈ openSet then w u i (x i)
      else if x i ∈ hit u i then 0 else w u i (x i) / miss u i)
  ∀ (f : Fin n → Trace → Q) (g : Trace → Finset I),
  (∀ (i : Fin n) (s t : Trace), (∀ j : Fin n, j < i → s j = t j) → f i s = f i t) →
  let good := fun F : Finset I => 1-ε ≤
    ((Finset.univ : Finset Trace).filter (fun t => g t = F)).sum
      (fun t => Finset.univ.prod (fun i => P F (f i t) (t i)))
  let M := k * 2^(k-1)
  ((∀ F, good F) → ((k : ℚ)*(1-ε))^M * ρ^(n*(2^k-1)) ≤ (2*ε)^M) ∧
  (∀ s : Nat, 0 < s → s ≤ k →
    (∀ F : Finset I, k-F.card = s ∨ k-F.card = s-1 → good F) →
    (((k-s+1 : Nat) : ℚ)*(1-ε))^s * ρ^n ≤ ε^s)
  ) := by
  intro k a q n hk I X Q A Trace w hit hw miss ρ ε hρ hε hε1 hmiss P f g hf good M
  have hms1 : ∀ (u : Q) (i : I), miss u i ≤ 1 := by
    intro u i
    show 1 - (hit u i).sum (w u i) ≤ 1
    have h1 : 0 ≤ (hit u i).sum (w u i) := Finset.sum_nonneg fun v _ => (hw u i).1 v
    linarith
  have hms0 : ∀ (u : Q) (i : I), 0 ≤ miss u i := by
    intro u i
    show 0 ≤ 1 - (hit u i).sum (w u i)
    have h1 : (hit u i).sum (w u i) ≤ Finset.univ.sum (w u i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => (hw u i).1 v)
    rw [(hw u i).2] at h1
    linarith
  have hmsρ : ∀ (u : Q) (C : Finset I), ρ ≤ ∏ i ∈ C, miss u i := by
    intro u C
    have h1 := Finset.prod_mul_prod_compl C (miss u)
    have h2 : ∏ i ∈ Cᶜ, miss u i ≤ 1 := Finset.prod_le_one₀ (fun i _ => hms0 u i) (fun i _ => hms1 u i)
    have h3 : 0 ≤ ∏ i ∈ C, miss u i := Finset.prod_nonneg fun i _ => hms0 u i
    have h4 : ρ ≤ ∏ i, miss u i := hmiss u
    calc ρ ≤ ∏ i, miss u i := h4
      _ = (∏ i ∈ C, miss u i) * ∏ i ∈ Cᶜ, miss u i := h1.symm
      _ ≤ (∏ i ∈ C, miss u i) * 1 := mul_le_mul_of_nonneg_left h2 h3
      _ = ∏ i ∈ C, miss u i := mul_one _
  have hmspos : ∀ (u : Q) (i : I), 0 < miss u i := by
    intro u i
    have h := hmsρ u {i}
    rw [Finset.prod_singleton] at h
    linarith
  have hP : ∀ (F : Finset I) (u : Q) (x : A), P F u x
      = PEqualNP.Outside.L_lib_1950.Pf (fun i v => w u i v)
          (fun i v => PEqualNP.Outside.L_lib_1950.bfun (w u i) (hit u i) (miss u i) (fun v => Classical.propDecidable (v ∈ hit u i)) v) F
          (fun i => Classical.propDecidable (i ∈ F)) x :=
    fun _ _ _ => rfl
  have hP0 : ∀ (F : Finset I) (u : Q) (x : A), 0 ≤ P F u x := by
    intro F u x
    rw [hP]
    exact PEqualNP.Outside.L_lib_1950.Pf_nonneg _ _ _ _ (fun i v => (hw u i).1 v)
      (fun i v => PEqualNP.Outside.L_lib_1950.bfun_nonneg _ _ _ _ (hw u i).1 (hms0 u i) v) x
  have hPsum : ∀ (F : Finset I) (u : Q), ∑ x : A, P F u x = 1 := by
    intro F u
    rw [Finset.sum_congr rfl fun x _ => hP F u x]
    exact PEqualNP.Outside.L_lib_1950.Pf_sum _ _ _ _ (fun i => (hw u i).2)
      (fun i => PEqualNP.Outside.L_lib_1950.bfun_sum _ _ _ _ (hw u i).2 rfl (hmspos u i).ne')
  have hPstep : ∀ (F : Finset I) (i : I) (u : Q) (x : A), i ∉ F →
      miss u i * P F u x ≤ P (insert i F) u x := by
    intro F i u x hi
    rw [hP, hP]
    exact PEqualNP.Outside.L_lib_1950.Pf_step _ _ F (insert i F) _ _ i hi (fun j => Finset.mem_insert)
      (fun i v => (hw u i).1 v) (fun i v => PEqualNP.Outside.L_lib_1950.bfun_nonneg _ _ _ _ (hw u i).1 (hms0 u i) v) (miss u i) x
      (PEqualNP.Outside.L_lib_1950.bfun_mul_le _ _ _ _ (hw u i).1 (hmspos u i).ne' (x i))
  have htot : ∀ F : Finset I, ∑ t : Trace, ∏ r, P F (f r t) (t r) ≤ 1 := by
    intro F
    refine PEqualNP.Outside.L_lib_1950.chain_le_one n (fun r t => P F (f r t) (t r)) (fun r t => hP0 _ _ _) ?_ ?_
    · intro r s t hst
      show P F (f r s) (s r) = P F (f r t) (t r)
      rw [hf r s t (fun j hj => hst j (le_of_lt hj)), hst r (le_refl r)]
    · intro r t
      have h1 : ∀ y : A, P F (f r (Function.update t r y)) (Function.update t r y r) = P F (f r t) y := by
        intro y
        rw [Function.update_self,
          hf r (Function.update t r y) t (fun j hj => Function.update_of_ne (ne_of_lt hj) y t)]
      show ∑ y : A, P F (f r (Function.update t r y)) (Function.update t r y r) ≤ 1
      rw [Finset.sum_congr rfl fun y _ => h1 y, hPsum]
  have hcore : ∀ s : ℕ, 0 < s → s ≤ k →
      (∀ F : Finset I, k - F.card = s ∨ k - F.card = s - 1 → good F) →
      (((k - s + 1 : ℕ) : ℚ) * (1 - ε)) ^ s * ρ ^ n ≤ ε ^ s := by
    intro s hs hsk hgood
    refine PEqualNP.Outside.L_lib_1950.core k (Fintype.card_fin k) (fun F t => ∏ r, P F (f r t) (t r))
      (fun i t => ∏ r, miss (f r t) i) _ (ρ ^ n) ε s ?_ htot ?_ ?_ (pow_nonneg hρ.le n) ?_ ?_ hε1.le hs hsk hgood
    · intro F t
      exact Finset.prod_nonneg fun r _ => hP0 _ _ _
    · intro i t
      exact Finset.prod_nonneg fun r _ => hms0 _ _
    · intro F i t hi
      show (∏ r, miss (f r t) i) * ∏ r, P F (f r t) (t r) ≤ ∏ r, P (insert i F) (f r t) (t r)
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun r _ => mul_nonneg (hms0 _ _) (hP0 _ _ _))
        (fun r _ => hPstep F i _ _ hi)
    · intro C t
      show ρ ^ n ≤ ∏ i ∈ C, ∏ r, miss (f r t) i
      rw [Finset.prod_comm]
      calc ρ ^ n = ∏ r : Fin n, ρ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ r : Fin n, ∏ i ∈ C, miss (f r t) i :=
          Finset.prod_le_prod₀ (fun r _ => hρ.le) (fun r _ => hmsρ _ C)
    · intro F G hFG
      exact PEqualNP.Outside.L_lib_1950.disj_filter _ g F G hFG _ _
  refine ⟨fun hall => ?_, hcore⟩
  exact PEqualNP.Outside.L_lib_1950.part1_of_part2 k n hk ρ ε hρ hε hε1 (fun s hs hsk => hcore s hs hsk (fun F _ => hall F))
