import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.L_lib_2287

open InnerProductSpace in
theorem hadamard_fin (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    M.det ^ 2 ≤ ∏ i, ∑ j, M i j ^ 2 := by
  classical
  let f : Fin n → EuclideanSpace ℝ (Fin n) := fun i => WithLp.toLp 2 (M i)
  have h : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := finrank_euclideanSpace
  let b := gramSchmidtOrthonormalBasis h f
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have h1 : e.toBasis.det f = M.det := by
    rw [Module.Basis.det_apply]
    rw [← Matrix.det_transpose]
    congr 1
  have h2 : e.toBasis.det b * b.toBasis.det f = e.toBasis.det f := by
    rw [Module.Basis.det_apply, Module.Basis.det_apply, Module.Basis.det_apply, ← Matrix.det_mul,
      ← OrthonormalBasis.coe_toBasis, Module.Basis.toMatrix_mul_toMatrix]
  have h3 := OrthonormalBasis.det_to_matrix_orthonormalBasis_real e b
  have h4 : b.toBasis.det f = ∏ i, inner ℝ (b i) (f i) := gramSchmidtOrthonormalBasis_det h f
  have hsq : M.det ^ 2 = (b.toBasis.det f) ^ 2 := by
    rw [← h1, ← h2]
    rcases h3 with h3 | h3 <;> simp [h3]
  rw [hsq, h4, ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun i _ => by positivity) ?_
  · intro i _
    have hc := abs_real_inner_le_norm (b i) (f i)
    rw [b.orthonormal.1 i, one_mul] at hc
    have : ‖f i‖ ^ 2 = ∑ j, M i j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [f]
    rw [← this]
    calc inner ℝ (b i) (f i) ^ 2 = |inner ℝ (b i) (f i)| ^ 2 := (sq_abs _).symm
      _ ≤ ‖f i‖ ^ 2 := by gcongr

theorem hadamard_gen {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    M.det ^ 2 ≤ ∏ i, ∑ j, M i j ^ 2 := by
  let e := Fintype.equivFin ι
  have := hadamard_fin (Fintype.card ι) (Matrix.reindex e e M)
  rw [Matrix.det_reindex_self] at this
  refine this.trans (le_of_eq ?_)
  rw [← e.symm.prod_comp]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [← e.symm.sum_comp]
  simp

theorem det_bound_int {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ)
    (h : ∀ i, ∑ j, M i j ^ 2 ≤ 4) : M.det.natAbs ≤ 2 ^ Fintype.card ι := by
  have h1 := hadamard_gen (M.map (Int.cast : ℤ → ℝ))
  have h2 : (M.map (Int.cast : ℤ → ℝ)).det = (M.det : ℝ) := by
    have := RingHom.map_det (Int.castRingHom ℝ) M
    exact this.symm
  rw [h2] at h1
  have h3 : ∏ i, ∑ j, (M.map (Int.cast : ℤ → ℝ)) i j ^ 2 ≤ ∏ _i : ι, (4:ℝ) := by
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => ?_)
    have := h i
    simp only [Matrix.map_apply]
    exact_mod_cast this
  have h4 : ((M.det.natAbs : ℝ)) ^ 2 ≤ ((2 ^ Fintype.card ι : ℕ) : ℝ) ^ 2 := by
    have : ((M.det.natAbs : ℝ)) ^ 2 = (M.det : ℝ) ^ 2 := by
      rw [Nat.cast_natAbs]; simp
    rw [this]
    refine (h1.trans h3).trans (le_of_eq ?_)
    simp [Finset.prod_const, ← pow_mul]
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]
  have h5 := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (two_ne_zero)).mp h4
  exact_mod_cast h5

section Poly
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R]

def dotq (a : ι → ℤ) (y : ι → ℚ) : ℚ := ∑ j, (a j : ℚ) * y j

lemma dotq_add_smul (a : ι → ℤ) (y w : ι → ℚ) (s : ℚ) :
    dotq a (y + s • w) = dotq a y + s * dotq a w := by
  simp only [dotq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl (fun j _ => by ring)

lemma dotq_neg (a : ι → ℤ) (w : ι → ℚ) : dotq a (-w) = - dotq a w := by
  simp [dotq, Finset.sum_neg_distrib]

lemma step_move (a : R → ι → ℤ) (b : R → ℤ) (y w : ι → ℚ)
    (hy : ∀ r, dotq (a r) y ≤ b r)
    (hw : ∀ r, dotq (a r) y = b r → dotq (a r) w = 0)
    (hpos : ∃ r, 0 < dotq (a r) w) :
    ∃ s : ℚ, 0 < s ∧ (∀ r, dotq (a r) (y + s • w) ≤ b r) ∧
      (Finset.univ.filter (fun r => dotq (a r) (y + s • w) < b r)).card <
      (Finset.univ.filter (fun r => dotq (a r) y < b r)).card := by
  let S := Finset.univ.filter (fun r => 0 < dotq (a r) w)
  have hS : S.Nonempty := by
    obtain ⟨r, hr⟩ := hpos; exact ⟨r, by simp [S, hr]⟩
  let g : R → ℚ := fun r => ((b r : ℚ) - dotq (a r) y) / dotq (a r) w
  let s := S.inf' hS g
  have hslack : ∀ r ∈ S, dotq (a r) y < b r := by
    intro r hr
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rcases lt_or_eq_of_le (hy r) with h | h
    · exact h
    · exact absurd (hw r h) (ne_of_gt hr)
  have hgpos : ∀ r ∈ S, 0 < g r := by
    intro r hr
    have h1 := hslack r hr
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact div_pos (by linarith) hr
  obtain ⟨r0, hr0S, hr0⟩ := Finset.exists_mem_eq_inf' hS g
  have hspos : 0 < s := by
    rw [show s = g r0 from hr0]; exact hgpos r0 hr0S
  refine ⟨s, hspos, ?_, ?_⟩
  · intro r
    rw [dotq_add_smul]
    by_cases hr : 0 < dotq (a r) w
    · have hrS : r ∈ S := by simp [S, hr]
      have : s ≤ g r := Finset.inf'_le g hrS
      have h2 : s * dotq (a r) w ≤ g r * dotq (a r) w := mul_le_mul_of_nonneg_right this hr.le
      have h3 : g r * dotq (a r) w = b r - dotq (a r) y := by
        simp only [g]; field_simp
      linarith
    · push_neg at hr
      have : s * dotq (a r) w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hspos.le hr
      linarith [hy r]
  · apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨r0, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hslack r0 hr0S
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
        rw [dotq_add_smul]
        have hr0' : 0 < dotq (a r0) w := by
          simpa [S] using hr0S
        have : s * dotq (a r0) w = b r0 - dotq (a r0) y := by
          rw [show s = g r0 from hr0]; simp only [g]; field_simp
        linarith
    · intro r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro h
      by_contra hc
      push_neg at hc
      have heq : dotq (a r) y = b r := le_antisymm (hy r) hc
      rw [dotq_add_smul, hw r heq] at h
      simp at h
      linarith
end Poly

section Vert
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R]

lemma vertex_den (a : R → ι → ℤ) (b : R → ℤ) (y : ι → ℚ)
    (hrow : ∀ r, ∑ j, (a r j) ^ 2 ≤ 4)
    (hker : ∀ w : ι → ℚ, (∀ r, dotq (a r) y = b r → dotq (a r) w = 0) → w = 0) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ Fintype.card ι ∧ ∀ j, ∃ k : ℤ, (D : ℚ) * y j = k := by
  classical
  let T := {r : R // dotq (a r) y = b r}
  let v : T → (ι → ℚ) := fun r j => (a r.1 j : ℚ)
  have htop : Submodule.span ℚ (Set.range v) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    let w : ι → ℚ := fun j => f (fun i => if j = i then 1 else 0)
    have hfw : ∀ x, f x = ∑ j, x j * w j := by
      intro x
      rw [LinearMap.pi_apply_eq_sum_univ f x]
      simp [w, smul_eq_mul]
    have hw0 : w = 0 := by
      apply hker
      intro r hr
      have hmem : v ⟨r, hr⟩ ∈ LinearMap.ker f := hle (Submodule.subset_span ⟨⟨r, hr⟩, rfl⟩)
      rw [LinearMap.mem_ker, hfw] at hmem
      simpa [dotq, v] using hmem
    apply hf0
    ext x
    simp [hfw, hw0]
  obtain ⟨κ, a', hinj, hspan, hli⟩ := exists_linearIndependent' ℚ v
  haveI : Finite κ := Finite.of_injective a' hinj
  haveI : Fintype κ := Fintype.ofFinite κ
  let bas : Module.Basis κ ℚ (ι → ℚ) := Module.Basis.mk hli (by rw [hspan, htop])
  have hcard : Fintype.card κ = Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis bas, Module.finrank_fintype_fun_eq_card]
  let e : ι ≃ κ := Fintype.equivOfCardEq hcard.symm
  let Mz : Matrix ι ι ℤ := fun i j => a (a' (e i)).1 j
  let bz : ι → ℤ := fun i => b (a' (e i)).1
  let M : Matrix ι ι ℚ := Mz.map (Int.cast : ℤ → ℚ)
  have hMrow : M.row = (v ∘ a') ∘ e := by
    funext i j; rfl
  have hunit : IsUnit M := by
    rw [← Matrix.linearIndependent_row_iff_isUnit, hMrow]
    exact hli.comp e e.injective
  have hdetM : M.det = (Mz.det : ℚ) := by
    have := RingHom.map_det (Int.castRingHom ℚ) Mz
    exact this.symm
  have hdet0 : Mz.det ≠ 0 := by
    intro h0
    have := (Matrix.isUnit_iff_isUnit_det M).mp hunit
    rw [hdetM, h0, Int.cast_zero] at this
    exact not_isUnit_zero this
  have hMy : M.mulVec y = fun i => (bz i : ℚ) := by
    funext i
    exact (a' (e i)).2
  have hadjM : M.adjugate = (Mz.adjugate).map (Int.cast : ℤ → ℚ) := by
    have := RingHom.map_adjugate (Int.castRingHom ℚ) Mz
    exact this.symm
  have key : ∀ j, (Mz.det : ℚ) * y j = ((Mz.adjugate.mulVec bz) j : ℤ) := by
    intro j
    have h1 : M.adjugate.mulVec (M.mulVec y) = M.det • y := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 := congrFun h1 j
    rw [hMy, hdetM, hadjM] at h2
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    rw [← h2]
    simp [Matrix.mulVec, dotProduct]
  refine ⟨Mz.det.natAbs, Int.natAbs_pos.mpr hdet0, ?_, ?_⟩
  · apply det_bound_int
    intro i; exact hrow _
  · intro j
    rcases Int.natAbs_eq Mz.det with h | h
    · refine ⟨(Mz.adjugate.mulVec bz) j, ?_⟩
      rw [← key j]; conv_rhs => rw [h]
      simp
    · refine ⟨-(Mz.adjugate.mulVec bz) j, ?_⟩
      rw [Int.cast_neg, ← key j]; conv_rhs => rw [h]
      simp

lemma gen_decomp (a : R → ι → ℤ) (b : R → ℤ)
    (hbnd : ∀ w : ι → ℚ, w ≠ 0 → ∃ r, 0 < dotq (a r) w)
    (hrow : ∀ r, ∑ j, (a r j) ^ 2 ≤ 4)
    (Q : (ι → ℚ) → Prop)
    (hconv : ∀ y1 y2 : ι → ℚ, (∀ r, dotq (a r) y1 ≤ b r) → (∀ r, dotq (a r) y2 ≤ b r) →
      Q y1 → Q y2 → ∀ t : ℚ, 0 < t → t < 1 → Q (t • y1 + (1 - t) • y2))
    (hsmall : ∀ z : ι → ℚ, (∀ r, dotq (a r) z ≤ b r) → ∀ D : ℕ, 0 < D → D ≤ 2 ^ Fintype.card ι →
      (∀ j, ∃ k : ℤ, (D : ℚ) * z j = k) → Q z) :
    ∀ y : ι → ℚ, (∀ r, dotq (a r) y ≤ b r) → Q y := by
  classical
  suffices H : ∀ n : ℕ, ∀ y : ι → ℚ, (∀ r, dotq (a r) y ≤ b r) →
      (Finset.univ.filter (fun r => dotq (a r) y < b r)).card ≤ n → Q y by
    intro y hy; exact H _ y hy le_rfl
  intro n
  induction n with
  | zero =>
    intro y hy hc
    by_cases hk : ∀ w : ι → ℚ, (∀ r, dotq (a r) y = b r → dotq (a r) w = 0) → w = 0
    · obtain ⟨D, hD, hDle, hint⟩ := vertex_den a b y hrow hk
      exact hsmall y hy D hD hDle hint
    · exfalso
      push_neg at hk
      obtain ⟨w, hw, hw0⟩ := hk
      obtain ⟨r, hr⟩ := hbnd w hw0
      have hr0 : r ∈ Finset.univ.filter (fun r => dotq (a r) y < b r) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases lt_or_eq_of_le (hy r) with h | h
        · exact h
        · exact absurd (hw r h) (ne_of_gt hr)
      have := Finset.card_pos.mpr ⟨r, hr0⟩
      omega
  | succ n ih =>
    intro y hy hc
    by_cases hk : ∀ w : ι → ℚ, (∀ r, dotq (a r) y = b r → dotq (a r) w = 0) → w = 0
    · obtain ⟨D, hD, hDle, hint⟩ := vertex_den a b y hrow hk
      exact hsmall y hy D hD hDle hint
    push_neg at hk
    obtain ⟨w, hw, hw0⟩ := hk
    obtain ⟨s1, hs1, hy1, hc1⟩ := step_move a b y w hy hw (hbnd w hw0)
    have hw' : ∀ r, dotq (a r) y = b r → dotq (a r) (-w) = 0 := by
      intro r hr; rw [dotq_neg, hw r hr, neg_zero]
    obtain ⟨s2, hs2, hy2, hc2⟩ := step_move a b y (-w) hy hw' (hbnd (-w) (neg_ne_zero.mpr hw0))
    have hQ1 := ih _ hy1 (by omega)
    have hQ2 := ih _ hy2 (by omega)
    have := hconv _ _ hy1 hy2 hQ1 hQ2 (s2 / (s1 + s2)) (by positivity)
      (by rw [div_lt_one (by positivity)]; linarith)
    convert this using 1
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
    field_simp
    ring
end Vert

section Comb

lemma exists_fibres (d : ℕ) (n : Fin 3 → ℕ) (hn : ∑ c, n c = d) :
    ∃ f : Fin d → Fin 3, ∀ c, (Finset.univ.filter (fun t => f t = c)).card = n c := by
  classical
  have hc : Fintype.card (Fin d) = Fintype.card (Σ c : Fin 3, Fin (n c)) := by
    rw [Fintype.card_sigma]; simp [hn]
  let e : Fin d ≃ Σ c : Fin 3, Fin (n c) := Fintype.equivOfCardEq hc
  refine ⟨fun t => (e t).1, fun c => ?_⟩
  rw [← Fintype.card_subtype]
  have e2 : {t : Fin d // (e t).1 = c} ≃ Fin (n c) :=
    (e.subtypeEquiv (p := fun t => (e t).1 = c) (q := fun s => s.1 = c) (fun _ => Iff.rfl)).trans
      (Equiv.sigmaSubtype c)
  rw [Fintype.card_congr e2, Fintype.card_fin]

lemma exists_perm_avoid (d : ℕ) (f g : Fin d → Fin 3)
    (h : ∀ c, (Finset.univ.filter (fun t => f t = c)).card +
      (Finset.univ.filter (fun t => g t = c)).card ≤ d) :
    ∃ π : Equiv.Perm (Fin d), ∀ t, f t ≠ g (π t) := by
  classical
  let T : Fin d → Finset (Fin d) := fun s => Finset.univ.filter (fun t' => g t' ≠ f s)
  have hall : ∀ s : Finset (Fin d), s.card ≤ (s.biUnion T).card := by
    intro s
    by_cases hs : ∃ a ∈ s, ∃ b ∈ s, f a ≠ f b
    · obtain ⟨a, ha, b, hb, hab⟩ := hs
      have : s.biUnion T = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro t'
        rw [Finset.mem_biUnion]
        by_cases h1 : g t' = f a
        · exact ⟨b, hb, by simp [T]; rw [h1]; exact hab⟩
        · exact ⟨a, ha, by simp [T, h1]⟩
      rw [this, Finset.card_univ, Fintype.card_fin]
      exact (Finset.card_le_univ s).trans (by simp)
    · push_neg at hs
      rcases s.eq_empty_or_nonempty with h0 | ⟨a, ha⟩
      · simp [h0]
      · have hsub : s ⊆ Finset.univ.filter (fun t => f t = f a) := by
          intro t ht; simp [hs t ht a ha]
        have hTa : T a ⊆ s.biUnion T := Finset.subset_biUnion_of_mem T ha
        have hcardT : (T a).card + (Finset.univ.filter (fun t => g t = f a)).card = d := by
          have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun t' => g t' ≠ f a)
          simp only [not_not, Finset.card_univ, Fintype.card_fin] at this
          exact this
        have := h (f a)
        have := Finset.card_le_card hsub
        have := Finset.card_le_card hTa
        omega
  obtain ⟨φ, hinj, hφ⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective T).mp hall
  refine ⟨Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hinj), fun t => ?_⟩
  have := hφ t
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact fun h' => this (by simpa using h'.symm)

end Comb

section Spec
variable {N : ℕ}

def coef (c : Fin 3) (k : Fin 2) : ℤ := if c.val = k.val then 1 else if c.val = 2 then -1 else 0
def ccst (c : Fin 3) : ℚ := if c.val = 2 then 1 else 0

def colRow (u : Fin N) (c : Fin 3) : Fin N × Fin 2 → ℤ := fun j => if j.1 = u then coef c j.2 else 0

lemma dotq_colRow (u : Fin N) (c : Fin 3) (y : Fin N × Fin 2 → ℚ) :
    dotq (colRow u c) y = ∑ k : Fin 2, (coef c k : ℚ) * y (u, k) := by
  classical
  simp only [dotq, colRow, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single u]
  · simp
  · intro w _ hw; simp [hw]
  · simp

def yfull (y : Fin N × Fin 2 → ℚ) (u : Fin N) (c : Fin 3) : ℚ := dotq (colRow u c) y + ccst c

lemma yfull_0 (y : Fin N × Fin 2 → ℚ) (u : Fin N) : yfull y u 0 = y (u, 0) := by
  simp [yfull, dotq_colRow, coef, ccst, Fin.sum_univ_two]
lemma yfull_1 (y : Fin N × Fin 2 → ℚ) (u : Fin N) : yfull y u 1 = y (u, 1) := by
  simp [yfull, dotq_colRow, coef, ccst, Fin.sum_univ_two]
lemma yfull_2 (y : Fin N × Fin 2 → ℚ) (u : Fin N) : yfull y u 2 = 1 - y (u, 0) - y (u, 1) := by
  simp [yfull, dotq_colRow, coef, ccst, Fin.sum_univ_two]; ring

abbrev Rc (N : ℕ) := (Fin N × Fin 3) ⊕ (Fin N × Fin 3) ⊕ (Fin N × Fin N × Fin 3)

open Classical in
noncomputable def rowA (E : Fin N → Fin N → Prop) (L : Fin N → Fin 3 → Prop) :
    Rc N → Fin N × Fin 2 → ℤ
  | Sum.inl (u, c) => fun j => - colRow u c j
  | Sum.inr (Sum.inl (u, c)) => if L u c then 0 else colRow u c
  | Sum.inr (Sum.inr (u, v, c)) => if E u v ∧ u ≠ v then colRow u c + colRow v c else 0

open Classical in
noncomputable def rowB (E : Fin N → Fin N → Prop) (L : Fin N → Fin 3 → Prop) : Rc N → ℤ
  | Sum.inl (_, c) => if c.val = 2 then 1 else 0
  | Sum.inr (Sum.inl (u, c)) => if L u c then 0 else (if c.val = 2 then -1 else 0)
  | Sum.inr (Sum.inr (u, v, c)) => if E u v ∧ u ≠ v then (if c.val = 2 then -1 else 1) else 0

lemma ccst_int (c : Fin 3) : ccst c = ((if c.val = 2 then 1 else 0 : ℤ) : ℚ) := by
  unfold ccst; split_ifs <;> simp

lemma memP_iff (E : Fin N → Fin N → Prop) (L : Fin N → Fin 3 → Prop) (y : Fin N × Fin 2 → ℚ) :
    (∀ r, dotq (rowA E L r) y ≤ rowB E L r) ↔
    ((∀ u c, 0 ≤ yfull y u c) ∧ (∀ u c, ¬ L u c → yfull y u c ≤ 0) ∧
      (∀ u v c, E u v → u ≠ v → yfull y u c + yfull y v c ≤ 1)) := by
  classical
  have hneg : ∀ (a : Fin N × Fin 2 → ℤ), dotq (fun j => - a j) y = - dotq a y := by
    intro a; simp [dotq, Finset.sum_neg_distrib]
  have hadd : ∀ (a b : Fin N × Fin 2 → ℤ), dotq (a + b) y = dotq a y + dotq b y := by
    intro a b; simp [dotq, add_mul, Finset.sum_add_distrib]
  have hzero : dotq (0 : Fin N × Fin 2 → ℤ) y = 0 := by simp [dotq]
  constructor
  · intro h
    refine ⟨fun u c => ?_, fun u c hL => ?_, fun u v c he huv => ?_⟩
    · have := h (Sum.inl (u, c))
      simp only [rowA, rowB, hneg] at this
      unfold yfull ccst; split_ifs at this ⊢ <;> push_cast at this <;> linarith
    · have := h (Sum.inr (Sum.inl (u, c)))
      simp only [rowA, rowB, hL, if_false] at this
      unfold yfull ccst; split_ifs at this ⊢ <;> push_cast at this <;> linarith
    · have := h (Sum.inr (Sum.inr (u, v, c)))
      simp only [rowA, rowB, he, huv, ne_eq, not_false_eq_true, and_self, if_true, hadd] at this
      unfold yfull ccst; split_ifs at this ⊢ <;> push_cast at this <;> linarith
  · rintro ⟨h1, h2, h3⟩ r
    rcases r with ⟨u, c⟩ | ⟨u, c⟩ | ⟨u, v, c⟩
    · have := h1 u c
      simp only [rowA, rowB, hneg]
      unfold yfull ccst at this; split_ifs at this ⊢ <;> push_cast <;> linarith
    · simp only [rowA, rowB]
      by_cases hL : L u c
      · simp [hL, hzero]
      · have := h2 u c hL
        simp only [hL, if_false]
        unfold yfull ccst at this; split_ifs at this ⊢ <;> push_cast <;> linarith
    · simp only [rowA, rowB]
      by_cases he : E u v ∧ u ≠ v
      · have := h3 u v c he.1 he.2
        rw [if_pos he, if_pos he, hadd]
        unfold yfull ccst at this; split_ifs at this ⊢ <;> push_cast <;> linarith
      · simp [he, hzero]

end Spec

section Spec2
variable {N : ℕ}

lemma coef_sq_le (c : Fin 3) : ∑ k : Fin 2, (coef c k) ^ 2 ≤ 2 := by
  fin_cases c <;> decide

lemma sq_colRow (u : Fin N) (c : Fin 3) :
    ∑ j, (colRow u c j) ^ 2 = ∑ k : Fin 2, (coef c k) ^ 2 := by
  classical
  simp only [colRow, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single u]
  · simp
  · intro w _ hw; simp [hw]
  · simp

lemma rowA_sq (E : Fin N → Fin N → Prop) (L : Fin N → Fin 3 → Prop) (r : Rc N) :
    ∑ j, (rowA E L r j) ^ 2 ≤ 4 := by
  classical
  rcases r with ⟨u, c⟩ | ⟨u, c⟩ | ⟨u, v, c⟩
  · simp only [rowA, neg_sq]
    rw [sq_colRow]; linarith [coef_sq_le c]
  · simp only [rowA]
    split_ifs
    · simp
    · rw [sq_colRow]; linarith [coef_sq_le c]
  · simp only [rowA]
    split_ifs with he
    · have h0 : ∀ j, colRow u c j * colRow v c j = 0 := by
        intro j; unfold colRow
        split_ifs with h1 h2 <;> simp_all
      have : ∀ j, ((colRow u c + colRow v c) j) ^ 2 = colRow u c j ^ 2 + colRow v c j ^ 2 := by
        intro j; simp only [Pi.add_apply]; nlinarith [h0 j]
      simp only [this, Finset.sum_add_distrib, sq_colRow]
      linarith [coef_sq_le c]
    · simp

lemma rowA_bnd (E : Fin N → Fin N → Prop) (L : Fin N → Fin 3 → Prop) (w : Fin N × Fin 2 → ℚ)
    (hw : w ≠ 0) : ∃ r, 0 < dotq (rowA E L r) w := by
  classical
  by_contra h
  push_neg at h
  have hneg : ∀ (a : Fin N × Fin 2 → ℤ), dotq (fun j => - a j) w = - dotq a w := by
    intro a; simp [dotq, Finset.sum_neg_distrib]
  have key : ∀ u c, - dotq (colRow u c) w ≤ 0 := by
    intro u c
    have := h (Sum.inl (u, c))
    simpa only [rowA, hneg] using this
  apply hw
  funext ⟨u, k⟩
  have h0 := key u 0
  have h1 := key u 1
  have h2 := key u 2
  simp only [dotq_colRow, coef, Fin.sum_univ_two] at h0 h1 h2
  norm_num at h0 h1 h2
  fin_cases k <;> simp <;> linarith

lemma dotq_convex {ι : Type*} [Fintype ι] (a : ι → ℤ) (y1 y2 : ι → ℚ) (t : ℚ) :
    dotq a (t • y1 + (1 - t) • y2) = t * dotq a y1 + (1 - t) * dotq a y2 := by
  simp only [dotq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => by ring)

def liftsP {k : ℕ} (E : Fin N → Fin N → Prop) (L : Fin N → Fin 3 → Prop) (term : Fin k → Fin N)
    (d : ℕ) (x : Fin k → ℕ) : Prop :=
  ∃ π : Fin N → Fin N → Equiv.Perm (Fin d), ∃ f : Fin N → Fin d → Fin 3,
    (∀ u t, L u (f u t)) ∧ (∀ u v, E u v → ∀ t, f u t ≠ f v (π u v t)) ∧
    ∀ i, (Finset.univ.filter (fun t => f (term i) t = 1)).card = x i

lemma lift_to_point {k : ℕ} (E : Fin N → Fin N → Prop) (L : Fin N → Fin 3 → Prop)
    (term : Fin k → Fin N) (d : ℕ) (hd : 0 < d) (x : Fin k → ℕ) (h : liftsP E L term d x) :
    ∃ y : Fin N × Fin 2 → ℚ, (∀ r, dotq (rowA E L r) y ≤ rowB E L r) ∧
      ∀ i, y (term i, 1) = (x i : ℚ) / d := by
  classical
  obtain ⟨π, f, hL, hE, hx⟩ := h
  let cnt : Fin N → Fin 3 → ℕ := fun u c => (Finset.univ.filter (fun t => f u t = c)).card
  have hsum : ∀ u, cnt u 0 + cnt u 1 + cnt u 2 = d := by
    intro u
    have := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
      (f := f u) (fun _ _ => Finset.mem_univ _)
    rw [Fin.sum_univ_three, Finset.card_univ, Fintype.card_fin] at this
    simp only [cnt]; omega
  let y : Fin N × Fin 2 → ℚ := fun j => (cnt j.1 (Fin.castSucc j.2) : ℚ) / d
  have hdq : (d : ℚ) ≠ 0 := by positivity
  have hyf : ∀ u c, yfull y u c = (cnt u c : ℚ) / d := by
    intro u c
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 by fin_cases c <;> simp) with rfl | rfl | rfl
    · simp [yfull_0, y]
    · simp [yfull_1, y]
    · simp only [yfull_2, y]
      have := hsum u
      have hq : (cnt u 0 : ℚ) + cnt u 1 + cnt u 2 = d := by exact_mod_cast this
      field_simp
      simp
      linarith
  refine ⟨y, (memP_iff E L y).mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · intro u c; rw [hyf]; positivity
  · intro u c hLc
    rw [hyf]
    have : cnt u c = 0 := by
      simp only [cnt, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_imp_iff]
      intro t ht; exact hLc (ht ▸ hL u t)
    simp [this]
  · intro u v c he _
    rw [hyf, hyf, ← add_div, div_le_one (by positivity)]
    let S1 := Finset.univ.filter (fun t => f u t = c)
    let S2 := Finset.univ.filter (fun t => f v (π u v t) = c)
    have hS2 : S2.card = cnt v c := by
      apply Finset.card_bij' (fun t _ => π u v t) (fun t _ => (π u v).symm t)
      · intro t ht; simp [S2] at ht; simp [ht]
      · intro t ht; simp at ht; simp [S2, ht]
      · intro t _; simp
      · intro t _; simp
    have hdis : S1 ∩ S2 = ∅ := by
      ext t; simp only [S1, S2, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_and]
      intro h1 h2; exact hE u v he t (h1.trans h2.symm)
    have := Finset.card_union_add_card_inter S1 S2
    rw [hdis, Finset.card_empty, add_zero] at this
    have h3 := Finset.card_le_univ (S1 ∪ S2)
    rw [Fintype.card_fin] at h3
    have hS1 : S1.card = cnt u c := rfl
    have : cnt u c + cnt v c ≤ d := by
      rw [← hS1, ← hS2]; omega
    exact_mod_cast this
  · intro i
    simp only [y]
    rw [← hx i]
    rfl

lemma point_to_lift {k : ℕ} (E : Fin N → Fin N → Prop) (L : Fin N → Fin 3 → Prop)
    (term : Fin k → Fin N) (hord : ∀ u v, E u v → u ≠ v) (y : Fin N × Fin 2 → ℚ)
    (hy : ∀ r, dotq (rowA E L r) y ≤ rowB E L r) (D : ℕ) (hD : 0 < D)
    (hint : ∀ j, ∃ m : ℤ, (D : ℚ) * y j = m) :
    ∃ x : Fin k → ℕ, liftsP E L term D x ∧ ∀ i, (x i : ℚ) = D * y (term i, 1) := by
  classical
  obtain ⟨h1, h2, h3⟩ := (memP_iff E L y).mp hy
  choose kk hkk using hint
  let K : Fin N → Fin 3 → ℤ := fun u c =>
    if c.val = 0 then kk (u, 0) else if c.val = 1 then kk (u, 1) else D - kk (u, 0) - kk (u, 1)
  have hK : ∀ u c, (K u c : ℚ) = D * yfull y u c := by
    intro u c
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 by fin_cases c <;> simp) with rfl | rfl | rfl
    · simp [K, yfull_0, hkk]
    · simp [K, yfull_1, hkk]
    · simp [K, yfull_2, hkk]; rw [← hkk, ← hkk]; ring
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have hKnn : ∀ u c, 0 ≤ K u c := by
    intro u c
    have : (0 : ℚ) ≤ K u c := by rw [hK]; exact mul_nonneg hDq.le (h1 u c)
    exact_mod_cast this
  let cnt : Fin N → Fin 3 → ℕ := fun u c => (K u c).toNat
  have hcnt : ∀ u c, (cnt u c : ℤ) = K u c := fun u c => Int.toNat_of_nonneg (hKnn u c)
  have hsum : ∀ u, ∑ c, cnt u c = D := by
    intro u
    have : ((∑ c, cnt u c : ℕ) : ℤ) = D := by
      push_cast; simp only [hcnt, Fin.sum_univ_three, K]; simp
    exact_mod_cast this
  choose f hf using fun u => exists_fibres D (cnt u) (hsum u)
  have hedge : ∀ u v, E u v → ∀ c, cnt u c + cnt v c ≤ D := by
    intro u v he c
    have := h3 u v c he (hord u v he)
    have : ((cnt u c + cnt v c : ℕ) : ℚ) ≤ D := by
      push_cast
      have e1 : ((cnt u c : ℕ) : ℚ) = ((cnt u c : ℤ) : ℚ) := rfl
      have e2 : ((cnt v c : ℕ) : ℚ) = ((cnt v c : ℤ) : ℚ) := rfl
      rw [e1, e2, hcnt, hcnt, hK, hK]
      nlinarith
    exact_mod_cast this
  have hperm : ∀ u v, E u v → ∃ π : Equiv.Perm (Fin D), ∀ t, f u t ≠ f v (π t) := by
    intro u v he
    apply exists_perm_avoid
    intro c; rw [hf, hf]; exact hedge u v he c
  let π : Fin N → Fin N → Equiv.Perm (Fin D) := fun u v =>
    if he : E u v then Classical.choose (hperm u v he) else 1
  refine ⟨fun i => cnt (term i) 1, ⟨π, f, ?_, ?_, ?_⟩, ?_⟩
  · intro u t
    by_contra hL
    have := h2 u (f u t) hL
    have hpos : 0 < cnt u (f u t) := by
      rw [← hf u (f u t)]
      exact Finset.card_pos.mpr ⟨t, by simp⟩
    have hK' : (0 : ℚ) < K u (f u t) := by
      rw [← hcnt]; exact_mod_cast hpos
    rw [hK] at hK'
    nlinarith
  · intro u v he t
    have := Classical.choose_spec (hperm u v he) t
    simp only [π, dif_pos he]
    exact this
  · intro i; exact hf _ _
  · intro i
    have : ((cnt (term i) 1 : ℕ) : ℚ) = ((cnt (term i) 1 : ℤ) : ℚ) := rfl
    rw [this, hcnt, hK, yfull_1]

end Spec2

theorem main_clean {k : ℕ} {NA : ℕ} (EA : Fin NA → Fin NA → Prop) (LA : Fin NA → Fin 3 → Prop)
    (tA : Fin k → Fin NA) {NB : ℕ} (EB : Fin NB → Fin NB → Prop) (LB : Fin NB → Fin 3 → Prop)
    (tB : Fin k → Fin NB) (hA : ∀ u v, EA u v → u ≠ v) (hB : ∀ u v, EB u v → u ≠ v)
    (d : ℕ) (hd : 0 < d) (x : Fin k → ℕ) (hlA : liftsP EA LA tA d x)
    (hmiss : ∀ e : ℕ, 0 < e → ∀ z : Fin k → ℕ, liftsP EB LB tB e z → ∃ i, x i * e ≠ z i * d) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 4 ^ NA ∧ ∃ x, liftsP EA LA tA d x ∧
      ∀ e : ℕ, 0 < e → ∀ z : Fin k → ℕ, liftsP EB LB tB e z → ∃ i, x i * e ≠ z i * d := by
  classical
  by_contra hgoal
  push_neg at hgoal
  obtain ⟨yA, hyA, hyAx⟩ := lift_to_point EA LA tA d hd x hlA
  let PB : (Fin NB × Fin 2 → ℚ) → Prop := fun yB => ∀ r, dotq (rowA EB LB r) yB ≤ rowB EB LB r
  let Q : (Fin NA × Fin 2 → ℚ) → Prop := fun y =>
    ∃ yB, PB yB ∧ ∀ i, y (tA i, 1) = yB (tB i, 1)
  have hQ : Q yA := by
    refine gen_decomp (rowA EA LA) (rowB EA LA) (rowA_bnd EA LA) (rowA_sq EA LA) Q ?_ ?_ yA hyA
    · rintro y1 y2 _ _ ⟨yB1, hB1, hm1⟩ ⟨yB2, hB2, hm2⟩ t ht0 ht1
      refine ⟨t • yB1 + (1 - t) • yB2, ?_, ?_⟩
      · intro r
        rw [dotq_convex]
        have := hB1 r; have := hB2 r
        nlinarith
      · intro i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hm1, hm2]
    · intro z hz D hD hDle hint
      have hDle' : D ≤ 4 ^ NA := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, pow_mul] at hDle
        refine hDle.trans (le_of_eq ?_)
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      obtain ⟨x', hl', hx'⟩ := point_to_lift EA LA tA hA z hz D hD hint
      obtain ⟨e, he, z', hlB, heq⟩ := hgoal D hD hDle' x' hl'
      obtain ⟨yB, hyB, hyBz⟩ := lift_to_point EB LB tB e he z' hlB
      refine ⟨yB, hyB, fun i => ?_⟩
      rw [hyBz i]
      have h1 := hx' i
      have h2 : ((x' i * e : ℕ) : ℚ) = ((z' i * D : ℕ) : ℚ) := by rw [heq i]
      push_cast at h2
      have hDq : (D : ℚ) ≠ 0 := by positivity
      have heq' : (e : ℚ) ≠ 0 := by positivity
      field_simp
      rw [h1] at h2
      apply mul_left_cancel₀ hDq
      linear_combination h2
  obtain ⟨yB, hyB, hm⟩ := hQ
  let Dd : ℕ := ∏ j, (yB j).den
  have hDd : 0 < Dd := Finset.prod_pos (fun j _ => (yB j).den_pos)
  have hint : ∀ j, ∃ m : ℤ, (Dd : ℚ) * yB j = m := by
    intro j
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun j => (yB j).den) (Finset.mem_univ j)
    refine ⟨c * (yB j).num, ?_⟩
    have : (Dd : ℚ) = (yB j).den * c := by
      simp only [Dd]; exact_mod_cast hc
    rw [this, mul_comm ((yB j).den : ℚ), mul_assoc, mul_comm _ (yB j), Rat.mul_den_eq_num]
    push_cast; ring
  obtain ⟨z, hlB, hz⟩ := point_to_lift EB LB tB hB yB hyB Dd hDd hint
  obtain ⟨i, hi⟩ := hmiss Dd hDd z hlB
  apply hi
  have h1 := hyAx i
  rw [hm i] at h1
  have : ((x i * Dd : ℕ) : ℚ) = ((z i * d : ℕ) : ℚ) := by
    push_cast
    rw [hz i, h1]
    have hdq : (d : ℚ) ≠ 0 := by positivity
    field_simp
  exact_mod_cast this

lemma liftsP_iff_cl {N k : ℕ} (E : Fin N → Fin N → Prop) (L : Fin N → Fin 3 → Prop)
    (term : Fin k → Fin N) (d : ℕ) (x : Fin k → ℕ) :
    liftsP E L term d x ↔ ∃ π : Fin N → Fin N → Equiv.Perm (Fin d), ∃ f : Fin N → Fin d → Fin 3,
      (∀ u t, L u (f u t)) ∧ (∀ u v, E u v → ∀ t, f u t ≠ f v (π u v t)) ∧
      ∀ i, (@Finset.filter _ (fun t => f (term i) t = 1) (fun _ => Classical.propDecidable _)
        Finset.univ).card = x i := by
  unfold liftsP
  constructor
  · rintro ⟨π, f, h1, h2, h3⟩
    exact ⟨π, f, h1, h2, fun i => by rw [← h3 i]; congr 1; ext t; simp⟩
  · rintro ⟨π, f, h1, h2, h3⟩
    exact ⟨π, f, h1, h2, fun i => by rw [← h3 i]; congr 1; ext t; simp⟩

end PEqualNP.Outside.L_lib_2287

open PEqualNP.Outside.L_lib_2287 in
theorem PEqualNP.Outside.L_lib_2287 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k : Nat,
  let Host := (N : Nat) × ((Fin N → Fin N → Prop) × (Fin N → Fin 3 → Prop) × (Fin k → Fin N))
  let ordered := fun (H : Host) => ∀ u v, H.2.1 u v → u.val < v.val
  let proper := fun (H : Host) (d : Nat) (move : Fin H.1 → Fin H.1 → Fin d → Fin d)
      (x : Fin k → Nat) =>
    ∃ f : Fin H.1 → Fin d → Fin 3,
      (∀ u t, H.2.2.1 u (f u t)) ∧
      (∀ u v, H.2.1 u v → ∀ t, f u t ≠ f v (move u v t)) ∧
      ∀ i, (Finset.univ.filter (fun t => f (H.2.2.2 i) t = 1)).card = x i
  let lifts := fun (H : Host) (d : Nat) (x : Fin k → Nat) =>
    ∃ π : Fin H.1 → Fin H.1 → Equiv.Perm (Fin d), proper H d (fun u v t => π u v t) x
  let misses := fun (B : Host) (d : Nat) (x : Fin k → Nat) =>
    ∀ e : Nat, 0 < e → ∀ z : Fin k → Nat, lifts B e z → ∃ i, x i * e ≠ z i * d
  ∀ A B : Host, ordered A → ordered B →
    (∃ d : Nat, 0 < d ∧ ∃ x, lifts A d x ∧ misses B d x) →
    ∃ d : Nat, 0 < d ∧ d ≤ 4^A.1 ∧ ∃ x, lifts A d x ∧ misses B d x := by
  intro k
  dsimp only
  intro A B hA hB hex
  obtain ⟨d, hd, x, hl, hm⟩ := hex
  have hA' : ∀ u v, A.2.1 u v → u ≠ v := fun u v h he => by have := hA u v h; subst he; omega
  have hB' : ∀ u v, B.2.1 u v → u ≠ v := fun u v h he => by have := hB u v h; subst he; omega
  have key := main_clean A.2.1 A.2.2.1 A.2.2.2 B.2.1 B.2.2.1 B.2.2.2 hA' hB' d hd x
    ((liftsP_iff_cl _ _ _ _ _).mpr hl)
    (fun e he z hz => hm e he z ((liftsP_iff_cl _ _ _ _ _).mp hz))
  obtain ⟨d', hd', hle, x', hl', hm'⟩ := key
  exact ⟨d', hd', hle, x', (liftsP_iff_cl _ _ _ _ _).mp hl',
    fun e he z hz => hm' e he z ((liftsP_iff_cl _ _ _ _ _).mpr hz)⟩
