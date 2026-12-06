import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_780_aux

open PEqualNP.CircuitLowerBounds

private lemma two_mul_tri (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
  · subst hr
    have hmul : (r + r) * (r + r - 1) = 2 * (r * (r + r - 1)) := by ring
    rw [hmul, Nat.mul_div_right _ (by omega : 0 < 2)]
  · subst hr
    have hsub : 2 * r + 1 - 1 = 2 * r := by omega
    rw [hsub]
    have hmul : (2 * r + 1) * (2 * r) = 2 * ((2 * r + 1) * r) := by ring
    rw [hmul, Nat.mul_div_right _ (by omega : 0 < 2)]

private lemma tri_mono {a b : ℕ} (h : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 := by
  have ha := two_mul_tri a
  have hb := two_mul_tri b
  have hle : a * (a - 1) ≤ b * (b - 1) := Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)
  omega

private lemma edgeIdx_lt {V i j : ℕ} (hij : i < j) (hj : j < V) :
    j * (j - 1) / 2 + i < V * (V - 1) / 2 := by
  have hj1 := two_mul_tri j
  have hV := two_mul_tri V
  have hstep : j * (j - 1) + 2 * j = (j + 1) * j := by
    cases j with
    | zero => omega
    | succ m => simp; ring
  have hle : (j + 1) * j ≤ V * (V - 1) := by
    apply Nat.mul_le_mul (by omega) (by omega)
  omega

private lemma edgeIdx_inj {i1 j1 i2 j2 : ℕ} (h1 : i1 < j1) (h2 : i2 < j2)
    (heq : j1 * (j1 - 1) / 2 + i1 = j2 * (j2 - 1) / 2 + i2) : i1 = i2 ∧ j1 = j2 := by
  have hj : j1 = j2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h := edgeIdx_lt h1 hlt
      omega
    · have h := edgeIdx_lt h2 hlt
      omega
  subst hj
  exact ⟨by omega, rfl⟩

private lemma card_pairs_lt (m : ℕ) :
    ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1.val < p.2.val)).card = m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    let S := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter (fun p => p.1.val < p.2.val)
    let A := S.filter (fun p => p.2.val < m)
    let B := S.filter (fun p => p.2.val = m)
    have hAB : S = A ∪ B := by
      ext p
      simp only [S, A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have := p.2.isLt
      constructor
      · intro hlt
        by_cases hm : p.2.val < m
        · left; exact ⟨hlt, hm⟩
        · right; exact ⟨hlt, by omega⟩
      · rintro (⟨hlt, _⟩ | ⟨hlt, _⟩) <;> exact hlt
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro p hA hB
      simp only [A, B, Finset.mem_filter] at hA hB
      omega
    have hA_card : A.card = m * (m - 1) / 2 := by
      let emb : Fin m × Fin m → Fin (m + 1) × Fin (m + 1) := fun q => (⟨q.1.val, by omega⟩, ⟨q.2.val, by omega⟩)
      have hinj : Function.Injective emb := by
        intro q1 q2 hq
        have h1 := congrArg (fun z : Fin (m + 1) × Fin (m + 1) => z.1.val) hq
        have h2 := congrArg (fun z : Fin (m + 1) × Fin (m + 1) => z.2.val) hq
        exact Prod.ext (Fin.ext h1) (Fin.ext h2)
      have hA_eq : A = ((Finset.univ : Finset (Fin m × Fin m)).filter (fun q => q.1.val < q.2.val)).image emb := by
        ext p
        simp only [A, S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hlt, h2m⟩
          refine ⟨(⟨p.1.val, by omega⟩, ⟨p.2.val, h2m⟩), hlt, ?_⟩
          exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
        · rintro ⟨q, hlt, rfl⟩
          exact ⟨hlt, q.2.isLt⟩
      rw [hA_eq, Finset.card_image_of_injective _ hinj, ih]
    have hB_card : B.card = m := by
      let emb : Fin m → Fin (m + 1) × Fin (m + 1) := fun i => (⟨i.val, by omega⟩, ⟨m, by omega⟩)
      have hinj : Function.Injective emb := by
        intro i1 i2 hi
        exact Fin.ext (congrArg (fun z : Fin (m + 1) × Fin (m + 1) => z.1.val) hi)
      have hB_eq : B = Finset.univ.image emb := by
        ext p
        simp only [B, S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hlt, h2m⟩
          refine ⟨⟨p.1.val, by omega⟩, ?_⟩
          exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp [emb]; exact h2m.symm))
        · rintro ⟨i, rfl⟩
          dsimp only [emb]
          exact ⟨i.isLt, rfl⟩
      rw [hB_eq, Finset.card_image_of_injective _ hinj]
      simp
    change S.card = (m + 1) * (m + 1 - 1) / 2
    rw [hAB, Finset.card_union_of_disjoint hdisj, hA_card, hB_card]
    have h1 := two_mul_tri m
    have h2 := two_mul_tri (m + 1)
    have hstep : (m + 1) * m = m * (m - 1) + 2 * m := by
      cases m with
      | zero => simp
      | succ k => simp; ring
    simp only [Nat.add_sub_cancel] at h2 ⊢
    omega

private def c5Adj (a b : ℕ) : Bool :=
  decide ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 4) ∨ (a = 0 ∧ b = 4))

private def gadgetAdj (N u v : ℕ) : Bool :=
  if u < N then false
  else if v < N + 5 then c5Adj (u - N) (v - N)
  else true

private def gadgetBit (N k p : ℕ) : Bool :=
  decide (∃ i j : Fin (N + k + 2), i.val < j.val ∧ j.val * (j.val - 1) / 2 + i.val = p ∧ gadgetAdj N i.val j.val = true)

private def extVec (N k : ℕ) (x : Fin (N * (N - 1) / 2) → Bool)
    (p : Fin ((N + k + 2) * (N + k + 1) / 2)) : Bool :=
  if hp : p.val < N * (N - 1) / 2 then x ⟨p.val, hp⟩ else gadgetBit N k p.val

private lemma extVec_getD (N k : ℕ) (x : Fin (N * (N - 1) / 2) → Bool)
    (i j : Fin (N + k + 2)) (hij : i.val < j.val) :
    (List.ofFn (extVec N k x)).getD (j.val * (j.val - 1) / 2 + i.val) false =
      if hj : j.val < N then
        (List.ofFn x).getD (j.val * (j.val - 1) / 2 + i.val) false
      else gadgetAdj N i.val j.val := by
  have hlt_big : j.val * (j.val - 1) / 2 + i.val < (N + k + 2) * (N + k + 1) / 2 := by
    have := edgeIdx_lt hij j.isLt
    simpa [Nat.add_sub_cancel] using this
  rw [List.getD_eq_getElem _ _ (by simp [hlt_big])]
  simp only [List.getElem_ofFn, extVec]
  by_cases hj : j.val < N
  · have hlt_in : j.val * (j.val - 1) / 2 + i.val < N * (N - 1) / 2 := edgeIdx_lt hij hj
    simp only [hj, hlt_in, ↓reduceDIte]
    rw [List.getD_eq_getElem _ _ (by simp [hlt_in])]
    simp
  · have hge_in : ¬ (j.val * (j.val - 1) / 2 + i.val < N * (N - 1) / 2) := by
      have htri : N * (N - 1) / 2 ≤ j.val * (j.val - 1) / 2 := tri_mono (by omega)
      omega
    simp only [hj, hge_in, ↓reduceDIte, gadgetBit]
    cases hga : gadgetAdj N i.val j.val
    · simp only [decide_eq_false_iff_not, not_exists, not_and]
      intro i' j' hij' heq'
      rcases edgeIdx_inj hij' hij heq' with ⟨hi_eq, hj_eq⟩
      rw [hi_eq, hj_eq, hga]
      exact Bool.false_ne_true
    · simp only [decide_eq_true_eq]
      exact ⟨i, j, hij, rfl, hga⟩

private lemma count_ofFn_eq_card {m : ℕ} (v : Fin m → Bool) :
    (List.ofFn v).count true = (Finset.univ.filter (fun p : Fin m => v p = true)).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.count_cons, ih, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    cases v 0 <;> simp [Nat.add_comm]

private lemma extVec_count (N k : ℕ) (hk : 3 ≤ k) (x : Fin (N * (N - 1) / 2) → Bool) :
    (List.ofFn (extVec N k x)).count true =
      (List.ofFn x).count true + ((k - 3) * (k - 4) / 2 + 5 * (k - 3) + 5) := by
  rw [count_ofFn_eq_card, count_ofFn_eq_card]
  let M_in := N * (N - 1) / 2
  let M_big := (N + k + 2) * (N + k + 1) / 2
  have hM_le : M_in ≤ M_big := by
    have := tri_mono (a := N) (b := N + k + 2) (by omega)
    simpa [M_in, M_big, Nat.add_sub_cancel] using this
  let S := Finset.univ.filter (fun p : Fin M_big => extVec N k x p = true)
  let S1 := S.filter (fun p => p.val < M_in)
  let S2 := S.filter (fun p => M_in ≤ p.val)
  have hS_eq : S = S1 ∪ S2 := by
    ext p
    simp only [S, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      by_cases hlt : p.val < M_in
      · left; exact ⟨h, hlt⟩
      · right; exact ⟨h, by omega⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [S1, S2, Finset.mem_filter] at h1 h2
    omega
  have hS1_card : S1.card = (Finset.univ.filter (fun p : Fin M_in => x p = true)).card := by
    let emb : Fin M_in → Fin M_big := fun p => ⟨p.val, by omega⟩
    have hinj : Function.Injective emb := fun a b h => Fin.ext (congrArg (fun z : Fin M_big => z.val) h)
    have hS1_eq : S1 = (Finset.univ.filter (fun p : Fin M_in => x p = true)).image emb := by
      ext p
      simp only [S1, S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hev, hlt⟩
        refine ⟨⟨p.val, hlt⟩, ?_, Fin.ext rfl⟩
        simpa [extVec, M_in, hlt] using hev
      · rintro ⟨q, hq, rfl⟩
        exact ⟨by simpa [extVec, emb, M_in, q.isLt] using hq, q.isLt⟩
    rw [hS1_eq, Finset.card_image_of_injective _ hinj]
  have hS2_card : S2.card = (k - 3) * (k - 4) / 2 + 5 * (k - 3) + 5 := by
    let Gpairs : Finset (Fin (N + k + 2) × Fin (N + k + 2)) :=
      Finset.univ.filter (fun q => q.1.val < q.2.val ∧ gadgetAdj N q.1.val q.2.val = true)
    let fidx : Fin (N + k + 2) × Fin (N + k + 2) → Fin M_big := fun q =>
      if h : q.1.val < q.2.val then
        ⟨q.2.val * (q.2.val - 1) / 2 + q.1.val, by
          have := edgeIdx_lt h q.2.isLt
          simpa [M_big, Nat.add_sub_cancel] using this⟩
      else ⟨0, by
        have : 1 ≤ M_big := by
          have h1 : 3 * 2 / 2 ≤ (N + k + 2) * (N + k + 1) / 2 := by
            have := tri_mono (a := 3) (b := N + k + 2) (by omega)
            simpa [Nat.add_sub_cancel] using this
          omega
        omega⟩
    have hinj_on : Set.InjOn fidx Gpairs := by
      intro q1 hq1 q2 hq2 heq
      have h1 : q1.1.val < q1.2.val := (Finset.mem_filter.mp hq1).2.1
      have h2 : q2.1.val < q2.2.val := (Finset.mem_filter.mp hq2).2.1
      have hval := congrArg (fun z : Fin M_big => z.val) heq
      simp only [fidx, h1, h2, ↓reduceDIte] at hval
      rcases edgeIdx_inj h1 h2 hval with ⟨ha, hb⟩
      exact Prod.ext (Fin.ext ha) (Fin.ext hb)
    have hS2_eq : S2 = Gpairs.image fidx := by
      ext p
      simp only [S2, S, Gpairs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hev, hge⟩
        have hnot : ¬ (p.val < M_in) := by omega
        simp only [extVec, M_in, hnot, ↓reduceDIte, gadgetBit, decide_eq_true_eq] at hev
        rcases hev with ⟨i, j, hij, hp_eq, hga⟩
        refine ⟨(i, j), ⟨hij, hga⟩, ?_⟩
        apply Fin.ext
        simp only [fidx, hij, ↓reduceDIte]
        exact hp_eq
      · rintro ⟨q, ⟨h12, hga⟩, rfl⟩
        have hu_ge : N ≤ q.1.val := by
          by_contra hlt
          have hlt' : q.1.val < N := by omega
          simp [gadgetAdj, hlt'] at hga
        have hv_ge : N ≤ q.2.val := by omega
        have hge : M_in ≤ q.2.val * (q.2.val - 1) / 2 + q.1.val := by
          have htri : M_in ≤ q.2.val * (q.2.val - 1) / 2 := tri_mono hv_ge
          omega
        have hnot : ¬ (q.2.val * (q.2.val - 1) / 2 + q.1.val < M_in) := by omega
        refine ⟨?_, ?_⟩
        · simp only [fidx, h12, ↓reduceDIte, extVec, M_in, hnot, gadgetBit, decide_eq_true_eq]
          exact ⟨q.1, q.2, h12, rfl, hga⟩
        · simp only [fidx, h12, ↓reduceDIte]; exact hge
    rw [hS2_eq, Finset.card_image_of_injOn hinj_on]

    let P_CC := Gpairs.filter (fun q => q.2.val < N + 5)
    let P_CK := Gpairs.filter (fun q => q.1.val < N + 5 ∧ N + 5 ≤ q.2.val)
    let P_KK := Gpairs.filter (fun q => N + 5 ≤ q.1.val)
    have hpart : Gpairs = P_KK ∪ (P_CK ∪ P_CC) := by
      ext q
      simp only [P_KK, P_CK, P_CC, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hq
        by_cases h1 : N + 5 ≤ q.1.val
        · left; exact ⟨hq, h1⟩
        · by_cases h2 : N + 5 ≤ q.2.val
          · right; left; exact ⟨hq, by omega, h2⟩
          · right; right; exact ⟨hq, by omega⟩
      · rintro (⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
    have hd1 : Disjoint P_KK (P_CK ∪ P_CC) := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [P_KK, P_CK, P_CC, Gpairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h2 with ⟨_, hlt, _⟩ | ⟨⟨h12, _⟩, hlt⟩ <;> omega
    have hd2 : Disjoint P_CK P_CC := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [P_CK, P_CC, Finset.mem_filter] at h1 h2
      omega
    have hCC_card : P_CC.card = 5 := by
      let emb : Fin 5 × Fin 5 → Fin (N + k + 2) × Fin (N + k + 2) :=
        fun r => (⟨N + r.1.val, by omega⟩, ⟨N + r.2.val, by omega⟩)
      have hinj : Function.Injective emb := by
        intro r1 r2 hr
        have h1 := congrArg (fun z : Fin (N + k + 2) × Fin (N + k + 2) => z.1.val) hr
        have h2 := congrArg (fun z : Fin (N + k + 2) × Fin (N + k + 2) => z.2.val) hr
        dsimp [emb] at h1 h2
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      have hCC_eq : P_CC = ((Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun r => r.1.val < r.2.val ∧ c5Adj r.1.val r.2.val = true)).image emb := by
        ext q
        simp only [P_CC, Gpairs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨h12, hga⟩, h2lt⟩
          have h1ge : N ≤ q.1.val := by
            by_contra hlt
            have hlt' : q.1.val < N := by omega
            simp [gadgetAdj, hlt'] at hga
          have hga' : c5Adj (q.1.val - N) (q.2.val - N) = true := by
            have hnot : ¬ (q.1.val < N) := by omega
            simpa [gadgetAdj, hnot, h2lt] using hga
          refine ⟨(⟨q.1.val - N, by omega⟩, ⟨q.2.val - N, by omega⟩), ⟨by dsimp; omega, hga'⟩, ?_⟩
          exact Prod.ext (Fin.ext (by dsimp [emb]; omega)) (Fin.ext (by dsimp [emb]; omega))
        · rintro ⟨r, ⟨h12, hc5⟩, rfl⟩
          dsimp only [emb]
          have h1lt := r.1.isLt
          have h2lt := r.2.isLt
          have hnot : ¬ (N + r.1.val < N) := by omega
          have h2lt5 : N + r.2.val < N + 5 := by omega
          refine ⟨⟨by omega, ?_⟩, h2lt5⟩
          simp only [gadgetAdj, hnot, h2lt5, ↓reduceIte, Nat.add_sub_cancel_left]
          exact hc5
      rw [hCC_eq, Finset.card_image_of_injective _ hinj]
      decide
    have hCK_card : P_CK.card = 5 * (k - 3) := by
      let emb : Fin 5 × Fin (k - 3) → Fin (N + k + 2) × Fin (N + k + 2) :=
        fun r => (⟨N + r.1.val, by omega⟩, ⟨N + 5 + r.2.val, by omega⟩)
      have hinj : Function.Injective emb := by
        intro r1 r2 hr
        have h1 := congrArg (fun z : Fin (N + k + 2) × Fin (N + k + 2) => z.1.val) hr
        have h2 := congrArg (fun z : Fin (N + k + 2) × Fin (N + k + 2) => z.2.val) hr
        dsimp [emb] at h1 h2
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      have hCK_eq : P_CK = (Finset.univ : Finset (Fin 5 × Fin (k - 3))).image emb := by
        ext q
        simp only [P_CK, Gpairs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨h12, hga⟩, h1lt, h2ge⟩
          have h1ge : N ≤ q.1.val := by
            by_contra hlt
            have hlt' : q.1.val < N := by omega
            simp [gadgetAdj, hlt'] at hga
          have hq2 := q.2.isLt
          refine ⟨(⟨q.1.val - N, by omega⟩, ⟨q.2.val - (N + 5), by omega⟩), ?_⟩
          exact Prod.ext (Fin.ext (by dsimp [emb]; omega)) (Fin.ext (by dsimp [emb]; omega))
        · rintro ⟨r, rfl⟩
          dsimp only [emb]
          have h1lt := r.1.isLt
          have hnot1 : ¬ (N + r.1.val < N) := by omega
          have hnot2 : ¬ (N + 5 + r.2.val < N + 5) := by omega
          exact ⟨⟨by omega, by simp [gadgetAdj, hnot1, hnot2]⟩, by omega, by omega⟩
      rw [hCK_eq, Finset.card_image_of_injective _ hinj]
      simp
    have hKK_card : P_KK.card = (k - 3) * (k - 4) / 2 := by
      let emb : Fin (k - 3) × Fin (k - 3) → Fin (N + k + 2) × Fin (N + k + 2) :=
        fun r => (⟨N + 5 + r.1.val, by omega⟩, ⟨N + 5 + r.2.val, by omega⟩)
      have hinj : Function.Injective emb := by
        intro r1 r2 hr
        have h1 := congrArg (fun z : Fin (N + k + 2) × Fin (N + k + 2) => z.1.val) hr
        have h2 := congrArg (fun z : Fin (N + k + 2) × Fin (N + k + 2) => z.2.val) hr
        dsimp [emb] at h1 h2
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      have hKK_eq : P_KK = ((Finset.univ : Finset (Fin (k - 3) × Fin (k - 3))).filter (fun r => r.1.val < r.2.val)).image emb := by
        ext q
        simp only [P_KK, Gpairs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨h12, _⟩, h1ge⟩
          have hq2 := q.2.isLt
          refine ⟨(⟨q.1.val - (N + 5), by omega⟩, ⟨q.2.val - (N + 5), by omega⟩), by dsimp; omega, ?_⟩
          exact Prod.ext (Fin.ext (by dsimp [emb]; omega)) (Fin.ext (by dsimp [emb]; omega))
        · rintro ⟨r, h12, rfl⟩
          dsimp only [emb]
          have hnot1 : ¬ (N + 5 + r.1.val < N) := by omega
          have hnot2 : ¬ (N + 5 + r.2.val < N + 5) := by omega
          exact ⟨⟨by omega, by simp [gadgetAdj, hnot1, hnot2]⟩, by omega⟩
      rw [hKK_eq, Finset.card_image_of_injective _ hinj, card_pairs_lt (k - 3)]
      have hsub : k - 3 - 1 = k - 4 := by omega
      rw [hsub]
    rw [hpart, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, hKK_card, hCK_card, hCC_card]
    omega
  change S.card = _
  rw [hS_eq, Finset.card_union_of_disjoint hdisj, hS1_card, hS2_card]

private lemma c5_no_triangle : ∀ a b c : Fin 5, a < b → b < c →
    ¬ (c5Adj a.val b.val = true ∧ c5Adj b.val c.val = true ∧ c5Adj a.val c.val = true) := by
  decide

private lemma c5_not_two_color : ∀ col : Fin 5 → Fin 2,
    ¬ (∀ a b : Fin 5, a < b → c5Adj a.val b.val = true → col a ≠ col b) := by
  decide

private lemma extVec_not_colorable (N k : ℕ) (hk : 3 ≤ k) (x : Fin (N * (N - 1) / 2) → Bool) :
    ¬ ∃ col : Fin (N + k + 2) → Fin (k - 1), ∀ i j : Fin (N + k + 2), (i : ℕ) < (j : ℕ) →
      (List.ofFn (extVec N k x)).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → col i ≠ col j := by
  rintro ⟨col, hcol⟩
  let Kset : Finset (Fin (k - 1)) := (Finset.univ : Finset (Fin (k - 3))).image (fun t => col ⟨N + 5 + t.val, by omega⟩)
  have hK_inj : Function.Injective (fun t : Fin (k - 3) => col ⟨N + 5 + t.val, by omega⟩) := by
    intro t1 t2 h12
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have he := hcol ⟨N + 5 + t1.val, by omega⟩ ⟨N + 5 + t2.val, by omega⟩ (by dsimp; omega) (by
        rw [extVec_getD N k x _ _ (by dsimp; omega)]
        simp [gadgetAdj, show ¬ (N + 5 + t2.val < N) by omega, show ¬ (N + 5 + t1.val < N) by omega,
              show ¬ (N + 5 + t2.val < N + 5) by omega])
      exact he h12
    · have he := hcol ⟨N + 5 + t2.val, by omega⟩ ⟨N + 5 + t1.val, by omega⟩ (by dsimp; omega) (by
        rw [extVec_getD N k x _ _ (by dsimp; omega)]
        simp [gadgetAdj, show ¬ (N + 5 + t1.val < N) by omega, show ¬ (N + 5 + t2.val < N) by omega,
              show ¬ (N + 5 + t1.val < N + 5) by omega])
      exact he h12.symm
  have hK_card : Kset.card = k - 3 := by
    rw [Finset.card_image_of_injective _ hK_inj]; simp
  let Rset : Finset (Fin (k - 1)) := Finset.univ \ Kset
  have hR_card : Rset.card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hK_card]
    omega
  have hC5_in_R : ∀ a : Fin 5, col ⟨N + a.val, by omega⟩ ∈ Rset := by
    intro a
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
    have he := hcol ⟨N + a.val, by omega⟩ ⟨N + 5 + t.val, by omega⟩ (by dsimp; omega) (by
      rw [extVec_getD N k x _ _ (by dsimp; omega)]
      simp [gadgetAdj, show ¬ (N + 5 + t.val < N) by omega, show ¬ (N + a.val < N) by omega,
            show ¬ (N + 5 + t.val < N + 5) by omega])
    exact he ht.symm
  let eqR : Rset ≃ Fin 2 := Fintype.equivFinOfCardEq (by simp [hR_card])
  let col2 : Fin 5 → Fin 2 := fun a => eqR ⟨col ⟨N + a.val, by omega⟩, hC5_in_R a⟩
  apply c5_not_two_color col2
  intro a b hab hc5
  intro heq
  have hsub : (⟨col ⟨N + a.val, by omega⟩, hC5_in_R a⟩ : Rset) = ⟨col ⟨N + b.val, by omega⟩, hC5_in_R b⟩ :=
    eqR.injective heq
  have hceq : col ⟨N + a.val, by omega⟩ = col ⟨N + b.val, by omega⟩ := congrArg Subtype.val hsub
  have he := hcol ⟨N + a.val, by omega⟩ ⟨N + b.val, by omega⟩ (by dsimp; omega) (by
    rw [extVec_getD N k x _ _ (by dsimp; omega)]
    have hnot1 : ¬ (N + b.val < N) := by omega
    have hnot2 : ¬ (N + a.val < N) := by omega
    have hlt5 : N + b.val < N + 5 := by omega
    simpa [gadgetAdj, hnot1, hnot2, hlt5] using hc5)
  exact he hceq

private lemma extVec_clique_iff (N k : ℕ) (hk : 3 ≤ k) (x : Fin (N * (N - 1) / 2) → Bool) :
    (∃ K : Finset (Fin (N + k + 2)), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
      (List.ofFn (extVec N k x)).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔
    (∃ K : Finset (Fin N), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
      (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) := by
  constructor
  · rintro ⟨K, hcard, hclq⟩
    by_cases hallN : ∀ u ∈ K, u.val < N
    · let K0 : Finset (Fin N) := K.attach.image (fun u => ⟨u.1.val, hallN u.1 u.2⟩)
      refine ⟨K0, ?_, ?_⟩
      · rw [Finset.card_image_of_injective]
        · simpa using hcard
        · intro a b hab; exact Subtype.ext (Fin.ext (congrArg (fun z : Fin N => z.val) hab))
      · intro i hi j hj hij
        rcases Finset.mem_image.mp hi with ⟨⟨u, hu⟩, _, rfl⟩
        rcases Finset.mem_image.mp hj with ⟨⟨v, hv⟩, _, rfl⟩
        have he := hclq u hu v hv hij
        rw [extVec_getD N k x u v hij] at he
        have hvN : v.val < N := hallN v hv
        simpa [hvN] using he
    · exfalso
      push_neg at hallN
      rcases hallN with ⟨w, hwK, hwN⟩
      have hgeN : ∀ u ∈ K, N ≤ u.val := by
        intro u hu
        by_contra hlt
        have hlt' : u.val < N := by omega
        have he := hclq u hu w hwK (by omega)
        rw [extVec_getD N k x u w (by omega)] at he
        have hw_not : ¬ (w.val < N) := by omega
        simp [hw_not, gadgetAdj, hlt'] at he
      let K_C5 := K.filter (fun u => u.val < N + 5)
      let K_K := K.filter (fun u => N + 5 ≤ u.val)
      have hsplit : K.card = K_C5.card + K_K.card := by
        have hun : K = K_C5 ∪ K_K := by
          ext u
          simp only [K_C5, K_K, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hu; by_cases h : u.val < N + 5; left; exact ⟨hu, h⟩; right; exact ⟨hu, by omega⟩
          · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
        have hd : Disjoint K_C5 K_K := by
          rw [Finset.disjoint_left]; intro u h1 h2; simp only [K_C5, K_K, Finset.mem_filter] at h1 h2; omega
        rw [hun, Finset.card_union_of_disjoint hd]
      have hKK_le : K_K.card ≤ k - 3 := by
        by_cases hk3 : k = 3
        · subst hk3
          have hem : K_K = ∅ := by
            ext u; simp only [K_K, Finset.mem_filter, Finset.notMem_empty, iff_false]
            rintro ⟨_, hge⟩; have := u.isLt; omega
          simp [hem]
        · have hpos : 0 < k - 3 := by omega
          let fK : Fin (N + k + 2) → Fin (k - 3) := fun u =>
            if h : N + 5 ≤ u.val then ⟨u.val - (N + 5), by omega⟩ else ⟨0, hpos⟩
          have hinj : Set.InjOn fK K_K := by
            intro u hu v hv huv
            have hu1 : N + 5 ≤ u.val := (Finset.mem_filter.mp hu).2
            have hv1 : N + 5 ≤ v.val := (Finset.mem_filter.mp hv).2
            have hval := congrArg (fun z : Fin (k - 3) => z.val) huv
            simp only [fK, hu1, hv1, ↓reduceDIte] at hval
            exact Fin.ext (by omega)
          have hcard_le : K_K.card = (K_K.image fK).card := (Finset.card_image_of_injOn hinj).symm
          rw [hcard_le]
          exact (Finset.card_le_univ _).trans (by simp)
      have hC5_ge3 : 3 ≤ K_C5.card := by omega

      rcases Finset.one_lt_card.mp (by omega : 1 < K_C5.card) with ⟨u1, hu1, u2, hu2, h12⟩
      have hne3 : (K_C5.erase u1).erase u2 ≠ ∅ := by
        intro hem
        have h1 : ((K_C5.erase u1).erase u2).card = 0 := by simp [hem]
        have h2 : (K_C5.erase u1).card = K_C5.card - 1 := Finset.card_erase_of_mem hu1
        have hu2' : u2 ∈ K_C5.erase u1 := Finset.mem_erase.mpr ⟨h12.symm, hu2⟩
        have h3 : ((K_C5.erase u1).erase u2).card = (K_C5.erase u1).card - 1 := Finset.card_erase_of_mem hu2'
        omega
      rcases Finset.nonempty_iff_ne_empty.mpr hne3 with ⟨u3, hu3⟩
      have h32 : u3 ≠ u2 := (Finset.mem_erase.mp hu3).1
      have hu3' : u3 ∈ K_C5.erase u1 := (Finset.mem_erase.mp hu3).2
      have h31 : u3 ≠ u1 := (Finset.mem_erase.mp hu3').1
      have hu3C : u3 ∈ K_C5 := (Finset.mem_erase.mp hu3').2
      have htri_bad : ∀ a b c : Fin (N + k + 2), a ∈ K_C5 → b ∈ K_C5 → c ∈ K_C5 → a < b → b < c → False := by
        intro a b c ha hb hc hab hbc
        have haK : a ∈ K := (Finset.mem_filter.mp ha).1
        have hbK : b ∈ K := (Finset.mem_filter.mp hb).1
        have hcK : c ∈ K := (Finset.mem_filter.mp hc).1
        have ha5 : a.val < N + 5 := (Finset.mem_filter.mp ha).2
        have hb5 : b.val < N + 5 := (Finset.mem_filter.mp hb).2
        have hc5 : c.val < N + 5 := (Finset.mem_filter.mp hc).2
        have haN : N ≤ a.val := hgeN a haK
        have hbN : N ≤ b.val := hgeN b hbK
        have hcN : N ≤ c.val := hgeN c hcK
        have eab := hclq a haK b hbK hab
        have ebc := hclq b hbK c hcK hbc
        have eac := hclq a haK c hcK (lt_trans hab hbc)
        rw [extVec_getD N k x a b hab] at eab
        rw [extVec_getD N k x b c hbc] at ebc
        rw [extVec_getD N k x a c (lt_trans hab hbc)] at eac
        have eab' : c5Adj (a.val - N) (b.val - N) = true := by
          simpa [gadgetAdj, show ¬ (b.val < N) by omega, show ¬ (a.val < N) by omega, hb5] using eab
        have ebc' : c5Adj (b.val - N) (c.val - N) = true := by
          simpa [gadgetAdj, show ¬ (c.val < N) by omega, show ¬ (b.val < N) by omega, hc5] using ebc
        have eac' : c5Adj (a.val - N) (c.val - N) = true := by
          simpa [gadgetAdj, show ¬ (c.val < N) by omega, show ¬ (a.val < N) by omega, hc5] using eac
        exact c5_no_triangle ⟨a.val - N, by omega⟩ ⟨b.val - N, by omega⟩ ⟨c.val - N, by omega⟩
          (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega)) ⟨eab', ebc', eac'⟩
      rcases lt_or_gt_of_ne h12 with h12lt | h21lt
      · rcases lt_or_gt_of_ne h31 with h31lt | h13lt
        · exact htri_bad u3 u1 u2 hu3C hu1 hu2 h31lt h12lt
        · rcases lt_or_gt_of_ne h32 with h32lt | h23lt
          · exact htri_bad u1 u3 u2 hu1 hu3C hu2 h13lt h32lt
          · exact htri_bad u1 u2 u3 hu1 hu2 hu3C h12lt h23lt
      · rcases lt_or_gt_of_ne h32 with h32lt | h23lt
        · exact htri_bad u3 u2 u1 hu3C hu2 hu1 h32lt h21lt
        · rcases lt_or_gt_of_ne h31 with h31lt | h13lt
          · exact htri_bad u2 u3 u1 hu2 hu3C hu1 h23lt h31lt
          · exact htri_bad u2 u1 u3 hu2 hu1 hu3C h21lt h13lt
  · rintro ⟨K, hcard, hclq⟩
    let lift : Fin N → Fin (N + k + 2) := fun u => ⟨u.val, by omega⟩
    have hinj : Function.Injective lift := fun a b h => Fin.ext (congrArg (fun z : Fin (N + k + 2) => z.val) h)
    refine ⟨K.image lift, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj, hcard]
    · intro i hi j hj hij
      rcases Finset.mem_image.mp hi with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hj with ⟨v, hv, rfl⟩
      rw [extVec_getD N k x (lift u) (lift v) hij]
      have hvN : (lift v).val < N := v.isLt
      simp only [hvN, ↓reduceDIte]
      exact hclq u hu v hv hij

private def remapWire (M_in M_big : ℕ) (c : ℕ → Bool) (r : ℕ) : ℕ :=
  if r < M_in then r
  else if r < M_big then (if c r = true then M_in + 1 else M_in)
  else r - M_big + (M_in + 2)

private def specializeCircuit (M_in M_big : ℕ) (c : ℕ → Bool) (C : Circuit) : Circuit where
  gates := [Gate.mk GateOp.or [], Gate.mk GateOp.and []] ++
    C.gates.map (fun g => Gate.mk g.op (g.inputs.map (remapWire M_in M_big c)))
  output := remapWire M_in M_big c C.output

private lemma specialize_mono2 (M_in M_big : ℕ) (c : ℕ → Bool) (C : Circuit)
    (hC : PEqualNP.MetaComplexity.Monotone2 C) :
    PEqualNP.MetaComplexity.Monotone2 (specializeCircuit M_in M_big c C) := by
  intro g hg
  simp only [specializeCircuit, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg
  rcases hg with (rfl | rfl) | ⟨g0, hg0, rfl⟩
  · exact ⟨by simp, by simp⟩
  · exact ⟨by simp, by simp⟩
  · rcases hC g0 hg0 with ⟨hop, hlen⟩
    exact ⟨hop, by simp [hlen]⟩

private lemma specialize_size (M_in M_big : ℕ) (c : ℕ → Bool) (C : Circuit) :
    (specializeCircuit M_in M_big c C).size = C.size + 2 := by
  simp [specializeCircuit, Circuit.size]

private def wiresStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private lemma foldl_wiresStep_spec (M_in M_big : ℕ) (hM : M_in ≤ M_big) (c : ℕ → Bool)
    (gs : List Gate) (wD wC : List Bool)
    (h_len : wD.length - (M_in + 2) = wC.length - M_big)
    (hwD_ge : M_in + 2 ≤ wD.length)
    (hwC_ge : M_big ≤ wC.length)
    (h_agree : ∀ r : ℕ, wD.getD (remapWire M_in M_big c r) false = wC.getD r false) :
    ∀ r : ℕ,
      ((gs.map (fun g => Gate.mk g.op (g.inputs.map (remapWire M_in M_big c)))).foldl wiresStep wD).getD
        (remapWire M_in M_big c r) false =
      (gs.foldl wiresStep wC).getD r false := by
  induction gs generalizing wD wC with
  | nil => exact h_agree
  | cons g gs ih =>
    simp only [List.map_cons, List.foldl_cons]
    let g' := Gate.mk g.op (g.inputs.map (remapWire M_in M_big c))
    have hval : g'.op.eval (g'.inputs.map fun i => wD.getD i false) =
        g.op.eval (g.inputs.map fun i => wC.getD i false) := by
      simp only [g', List.map_map, Function.comp_def]
      congr 1
      exact List.map_congr_left (fun r _ => h_agree r)
    apply ih (wiresStep wD g') (wiresStep wC g)
    · simp [wiresStep]; omega
    · simp [wiresStep]; omega
    · simp [wiresStep]; omega
    · intro r
      unfold wiresStep
      rw [hval]
      set b := g.op.eval (g.inputs.map fun i => wC.getD i false)
      by_cases hr_lt : r < wC.length
      · have hrm_lt : remapWire M_in M_big c r < wD.length := by
          unfold remapWire
          split_ifs <;> omega
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hrm_lt,
            List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hr_lt]
        have := h_agree r
        rw [List.getD_eq_getElem _ _ hrm_lt, List.getD_eq_getElem _ _ hr_lt] at this
        exact this
      · by_cases hr_eq : r = wC.length
        · subst hr_eq
          have hrm_eq : remapWire M_in M_big c wC.length = wD.length := by
            unfold remapWire
            have h1 : ¬ (wC.length < M_in) := by omega
            have h2 : ¬ (wC.length < M_big) := by omega
            simp only [h1, h2, ↓reduceIte]
            omega
          rw [hrm_eq]
          rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]
          simp
        · have hrm_gt : wD.length < remapWire M_in M_big c r := by
            unfold remapWire
            have h1 : ¬ (r < M_in) := by omega
            have h2 : ¬ (r < M_big) := by omega
            simp only [h1, h2, ↓reduceIte]
            omega
          rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

private lemma specialize_eval (M_in M_big : ℕ) (hM : M_in ≤ M_big) (c : ℕ → Bool) (C : Circuit)
    (x z : List Bool) (hx : x.length = M_in) (hz : z.length = M_big)
    (hlo : ∀ r < M_in, x.getD r false = z.getD r false)
    (hhi : ∀ r, M_in ≤ r → r < M_big → c r = z.getD r false) :
    (specializeCircuit M_in M_big c C).eval x = C.eval z := by
  unfold Circuit.eval Circuit.wires specializeCircuit
  dsimp only
  change ((([Gate.mk GateOp.or [], Gate.mk GateOp.and []] ++
    C.gates.map (fun g => Gate.mk g.op (g.inputs.map (remapWire M_in M_big c)))).foldl wiresStep x).getD
      (remapWire M_in M_big c C.output) false) = (C.gates.foldl wiresStep z).getD C.output false
  rw [List.foldl_append]
  let wD0 := ([Gate.mk GateOp.or [], Gate.mk GateOp.and []]).foldl wiresStep x
  have hwD0_eq : wD0 = x ++ [false, true] := by
    simp [wD0, wiresStep, GateOp.eval]
  have hwD0_len : wD0.length = M_in + 2 := by rw [hwD0_eq]; simp [hx]
  apply foldl_wiresStep_spec M_in M_big hM c C.gates wD0 z
  · rw [hwD0_len, hz]; omega
  · omega
  · omega
  · intro r
    unfold remapWire
    by_cases h1 : r < M_in
    · simp only [h1, ↓reduceIte]
      rw [hwD0_eq]
      have hlt : r < x.length := by omega
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt]
      have := hlo r h1
      rw [List.getD_eq_getElem _ _ hlt] at this
      exact this
    · by_cases h2 : r < M_big
      · simp only [h1, h2, ↓reduceIte]
        rw [← hhi r (by omega) h2, hwD0_eq]
        cases hc : c r
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [List.getD_eq_getElem _ _ (by simp [hx])]
          rw [List.getElem_append_right (by omega)]
          simp [hx]
        · simp only [↓reduceIte]
          rw [List.getD_eq_getElem _ _ (by simp [hx])]
          rw [List.getElem_append_right (by omega)]
          simp [hx]
      · simp only [h1, h2, ↓reduceIte]
        rw [List.getD_eq_default _ _ (by rw [hwD0_len]; omega),
            List.getD_eq_default _ _ (by rw [hz]; omega)]

theorem main : ∀ (N k e s : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
  3 ≤ k →
  PEqualNP.MetaComplexity.Monotone2 C → C.size ≤ s →
  (k - 3) * (k - 4) / 2 + 5 * (k - 3) + 5 ≤ e →
  (∀ z : Fin ((N + k + 2) * (N + k + 1) / 2) → Bool,
    (List.ofFn z).count true = e →
    ((∃ K : Finset (Fin (N + k + 2)), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
        (List.ofFn z).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) →
      C.eval (List.ofFn z) = true) ∧
    ((¬ ∃ K : Finset (Fin (N + k + 2)), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
        (List.ofFn z).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) →
      (¬ ∃ col : Fin (N + k + 2) → Fin (k - 1), ∀ i j : Fin (N + k + 2), (i : ℕ) < (j : ℕ) →
        (List.ofFn z).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → col i ≠ col j) →
      C.eval (List.ofFn z) = false)) →
  ∃ D : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 D ∧ D.size ≤ s + 2 ∧
    ∀ x : Fin (N * (N - 1) / 2) → Bool,
      (List.ofFn x).count true + ((k - 3) * (k - 4) / 2 + 5 * (k - 3) + 5) = e →
      (D.eval (List.ofFn x) = true ↔
        ∃ K : Finset (Fin N), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
          (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) := by
  intro N k e s C hk hCmono hCsz _ hCspec
  let M_in := N * (N - 1) / 2
  let M_big := (N + k + 2) * (N + k + 1) / 2
  have hM : M_in ≤ M_big := by
    have := tri_mono (a := N) (b := N + k + 2) (by omega)
    simpa [M_in, M_big, Nat.add_sub_cancel] using this
  let D := specializeCircuit M_in M_big (gadgetBit N k) C
  refine ⟨D, specialize_mono2 M_in M_big (gadgetBit N k) C hCmono, ?_, ?_⟩
  · rw [specialize_size]; omega
  · intro x hx_cnt
    let z := extVec N k x
    have hev : D.eval (List.ofFn x) = C.eval (List.ofFn z) := by
      apply specialize_eval M_in M_big hM (gadgetBit N k) C (List.ofFn x) (List.ofFn z)
      · simp [M_in]
      · simp [M_big]
      · intro r hr
        rw [List.getD_eq_getElem _ _ (by simp [M_in, hr]),
            List.getD_eq_getElem _ _ (by simp [M_big]; omega)]
        simp [z, extVec, M_in, hr]
      · intro r hr1 hr2
        rw [List.getD_eq_getElem _ _ (by simp [M_big, hr2])]
        have hnot : ¬ (r < M_in) := by omega
        simp [z, extVec, M_in, hnot]
    have hz_cnt : (List.ofFn z).count true = e := by
      rw [extVec_count N k hk x, hx_cnt]
    rcases hCspec z hz_cnt with ⟨hYes, hNo⟩
    have hiff := extVec_clique_iff N k hk x
    rw [hev]
    constructor
    · intro hCt
      by_contra hnoK
      have hnoKz : ¬ ∃ K : Finset (Fin (N + k + 2)), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
          (List.ofFn z).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true :=
        fun h => hnoK (hiff.mp h)
      have hCf := hNo hnoKz (extVec_not_colorable N k hk x)
      rw [hCf] at hCt
      exact Bool.false_ne_true hCt
    · intro hK
      exact hYes (hiff.mpr hK)

end PEqualNP.Outside.L_clb_780_aux

theorem PEqualNP.Outside.L_clb_780 : ∀ (N k e s : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
  3 ≤ k →
  PEqualNP.MetaComplexity.Monotone2 C → C.size ≤ s →
  (k - 3) * (k - 4) / 2 + 5 * (k - 3) + 5 ≤ e →
  (∀ z : Fin ((N + k + 2) * (N + k + 1) / 2) → Bool,
    (List.ofFn z).count true = e →
    ((∃ K : Finset (Fin (N + k + 2)), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
        (List.ofFn z).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) →
      C.eval (List.ofFn z) = true) ∧
    ((¬ ∃ K : Finset (Fin (N + k + 2)), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
        (List.ofFn z).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) →
      (¬ ∃ col : Fin (N + k + 2) → Fin (k - 1), ∀ i j : Fin (N + k + 2), (i : ℕ) < (j : ℕ) →
        (List.ofFn z).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → col i ≠ col j) →
      C.eval (List.ofFn z) = false)) →
  ∃ D : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 D ∧ D.size ≤ s + 2 ∧
    ∀ x : Fin (N * (N - 1) / 2) → Bool,
      (List.ofFn x).count true + ((k - 3) * (k - 4) / 2 + 5 * (k - 3) + 5) = e →
      (D.eval (List.ofFn x) = true ↔
        ∃ K : Finset (Fin N), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
          (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) := by
  exact PEqualNP.Outside.L_clb_780_aux.main
