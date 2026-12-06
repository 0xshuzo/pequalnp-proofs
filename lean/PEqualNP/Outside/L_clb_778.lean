import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_778 : (∀ (n d : ℕ) (M : (Fin n → Bool) → (Fin n → Bool) → ℝ) (A B : Finset (Fin n → Bool))
    (τ : (Fin n → Bool) → (Fin n → Bool) → Fin d → Bool) (K : ℝ),
  (∀ x y : Fin n → Bool, M x y ≠ 0 → x ∈ A ∧ y ∈ B) →
  (∀ t : Fin d, ∀ w : Fin d → Bool,
    (∀ x y y' : Fin n → Bool, (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
      τ x y t = τ x y' t) ∨
    (∀ x x' y : Fin n → Bool, (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
      τ x y t = τ x' y t)) →
  (∀ (s : Fin d → Bool) (a b : (Fin n → Bool) → ℝ), ∑ x, a x ^ 2 ≤ 1 → ∑ y, b y ^ 2 ≤ 1 →
    (∑ x, ∑ y, if τ x y = s then a x * M x y * b y else 0) ^ 2 ≤ K) →
  ∀ a b : (Fin n → Bool) → ℝ, ∑ x, a x ^ 2 ≤ 1 → ∑ y, b y ^ 2 ≤ 1 →
    (∑ x, ∑ y, a x * M x y * b y) ^ 2 ≤ (((A ×ˢ B).image (fun p => τ p.1 p.2)).card : ℝ) * K) ∧
(∀ (n : ℕ) (M : (Fin n → Bool) → (Fin n → Bool) → ℝ) (K : ℝ),
  (∀ x y : Fin n → Bool, M x y ≠ 0 → ∃! i : Fin n, x i = true ∧ y i = false) →
  (∀ (X Y : Finset (Fin n → Bool)) (i : Fin n), (∀ x ∈ X, x i = true) → (∀ y ∈ Y, y i = false) →
    ∀ a b : (Fin n → Bool) → ℝ, ∑ x, a x ^ 2 ≤ 1 → ∑ y, b y ^ 2 ≤ 1 →
      (∑ x ∈ X, ∑ y ∈ Y, a x * M x y * b y) ^ 2 ≤ K) →
  ∀ a b : (Fin n → Bool) → ℝ, ∑ x, a x ^ 2 ≤ 1 → ∑ y, b y ^ 2 ≤ 1 →
    (∑ x, ∑ y, a x * M x y * b y) ^ 2 ≤ (n : ℝ) ^ 2 * K) := by
  classical
  constructor
  · intro n d M A B τ K hsupp hprot hleaf a b ha hb
    have hK_nn : 0 ≤ K := by
      have h0 := hleaf (fun _ => false) (fun _ => 0) (fun _ => 0) (by simp) (by simp)
      simpa using h0
    have hcs2 : ∀ u v c0 c1 d0 d1 : ℝ, 0 ≤ c0 → 0 ≤ c1 → 0 ≤ d0 → 0 ≤ d1 →
        u ^ 2 ≤ c0 * d0 → v ^ 2 ≤ c1 * d1 → (u + v) ^ 2 ≤ (c0 + c1) * (d0 + d1) := by
      intro u v c0 c1 d0 d1 hc0 hc1 hd0 hd1 hu hv
      have hmul : (u * v) ^ 2 ≤ (c0 * d1) * (c1 * d0) := by
        have h1 : u ^ 2 * v ^ 2 ≤ (c0 * d0) * (c1 * d1) :=
          mul_le_mul hu hv (sq_nonneg v) (mul_nonneg hc0 hd0)
        nlinarith
      have h2uv_sq : (2 * u * v) ^ 2 ≤ (c0 * d1 + c1 * d0) ^ 2 := by
        nlinarith [sq_nonneg (c0 * d1 - c1 * d0)]
      have hsum_nn : 0 ≤ c0 * d1 + c1 * d0 := by nlinarith
      have h2uv : 2 * u * v ≤ c0 * d1 + c1 * d0 := by
        by_contra hlt
        push Not at hlt
        nlinarith
      nlinarith
    have hscale : ∀ (f : (Fin n → Bool) → (Fin n → Bool) → ℝ),
        (∀ a' b' : (Fin n → Bool) → ℝ, ∑ x, a' x ^ 2 ≤ 1 → ∑ y, b' y ^ 2 ≤ 1 →
          (∑ x, ∑ y, a' x * f x y * b' y) ^ 2 ≤ K) →
        ∀ a' b' : (Fin n → Bool) → ℝ,
          (∑ x, ∑ y, a' x * f x y * b' y) ^ 2 ≤ K * (∑ x, a' x ^ 2) * (∑ y, b' y ^ 2) := by
      intro f hf a' b'
      set P : ℝ := ∑ x, a' x ^ 2
      set Q : ℝ := ∑ y, b' y ^ 2
      have hP_nn : 0 ≤ P := Finset.sum_nonneg fun x _ => sq_nonneg (a' x)
      have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun y _ => sq_nonneg (b' y)
      by_cases hP0 : P = 0
      · have ha0 : ∀ x, a' x = 0 := fun x => by
          have := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => sq_nonneg (a' u)).mp hP0 x (Finset.mem_univ x)
          exact sq_eq_zero_iff.mp this
        simp [ha0, hP0]
      · by_cases hQ0 : Q = 0
        · have hb0 : ∀ y, b' y = 0 := fun y => by
            have := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => sq_nonneg (b' u)).mp hQ0 y (Finset.mem_univ y)
            exact sq_eq_zero_iff.mp this
          simp [hb0, hQ0]
        · have hP_pos : 0 < P := lt_of_le_of_ne hP_nn (Ne.symm hP0)
          have hQ_pos : 0 < Q := lt_of_le_of_ne hQ_nn (Ne.symm hQ0)
          let a1 : (Fin n → Bool) → ℝ := fun x => a' x / Real.sqrt P
          let b1 : (Fin n → Bool) → ℝ := fun y => b' y / Real.sqrt Q
          have ha1 : ∑ x, a1 x ^ 2 ≤ 1 := by
            dsimp only [a1]
            have h1 : ∑ x, (a' x / Real.sqrt P) ^ 2 = (∑ x, a' x ^ 2) / P := by
              rw [div_eq_mul_inv, Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [div_pow, Real.sq_sqrt hP_nn, div_eq_mul_inv]
            rw [h1, div_self hP0]
          have hb1 : ∑ y, b1 y ^ 2 ≤ 1 := by
            dsimp only [b1]
            have h1 : ∑ y, (b' y / Real.sqrt Q) ^ 2 = (∑ y, b' y ^ 2) / Q := by
              rw [div_eq_mul_inv, Finset.sum_mul]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [div_pow, Real.sq_sqrt hQ_nn, div_eq_mul_inv]
            rw [h1, div_self hQ0]
          have hbd := hf a1 b1 ha1 hb1
          have hrew : ∑ x, ∑ y, a1 x * f x y * b1 y =
              (∑ x, ∑ y, a' x * f x y * b' y) / (Real.sqrt P * Real.sqrt Q) := by
            rw [div_eq_mul_inv, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => ?_
            dsimp only [a1, b1]
            ring
          rw [hrew, div_pow, mul_pow, Real.sq_sqrt hP_nn, Real.sq_sqrt hQ_nn] at hbd
          have hPQ_pos : 0 < P * Q := mul_pos hP_pos hQ_pos
          have h1 := (div_le_iff₀ hPQ_pos).mp hbd
          linarith
    have hind : ∀ (d : ℕ) (M : (Fin n → Bool) → (Fin n → Bool) → ℝ) (A B : Finset (Fin n → Bool))
        (τ : (Fin n → Bool) → (Fin n → Bool) → Fin d → Bool),
        (∀ x y : Fin n → Bool, M x y ≠ 0 → x ∈ A ∧ y ∈ B) →
        (∀ t : Fin d, ∀ w : Fin d → Bool,
          (∀ x ∈ A, ∀ y ∈ B, ∀ y' ∈ B, (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
            τ x y t = τ x y' t) ∨
          (∀ x ∈ A, ∀ x' ∈ A, ∀ y ∈ B, (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
            τ x y t = τ x' y t)) →
        (∀ (s : Fin d → Bool) (a' b' : (Fin n → Bool) → ℝ), ∑ x, a' x ^ 2 ≤ 1 → ∑ y, b' y ^ 2 ≤ 1 →
          (∑ x, ∑ y, if τ x y = s then a' x * M x y * b' y else 0) ^ 2 ≤ K) →
        ∀ a' b' : (Fin n → Bool) → ℝ,
          (∑ x, ∑ y, a' x * M x y * b' y) ^ 2 ≤
            (((A ×ˢ B).image (fun p => τ p.1 p.2)).card : ℝ) * K * (∑ x, a' x ^ 2) * (∑ y, b' y ^ 2) := by
      intro d
      induction d with
      | zero =>
        intro M A B τ hsupp _ hleaf a' b'
        by_cases hAB : (A ×ˢ B).Nonempty
        · have hcard : ((A ×ˢ B).image (fun p => τ p.1 p.2)).card = 1 := by
            have heq : (A ×ˢ B).image (fun p => τ p.1 p.2) = {Fin.elim0} := by
              ext s
              simp only [Finset.mem_image, Finset.mem_singleton]
              constructor
              · rintro ⟨p, _, rfl⟩; funext t; exact Fin.elim0 t
              · rintro rfl; obtain ⟨p, hp⟩ := hAB; exact ⟨p, hp, funext fun t => Fin.elim0 t⟩
            rw [heq, Finset.card_singleton]
          rw [hcard, Nat.cast_one, one_mul]
          refine hscale M ?_ a' b'
          intro a1 b1 ha1 hb1
          have h1 := hleaf Fin.elim0 a1 b1 ha1 hb1
          have hrew : (∑ x, ∑ y, if τ x y = Fin.elim0 then a1 x * M x y * b1 y else 0) =
              ∑ x, ∑ y, a1 x * M x y * b1 y := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            have ht : τ x y = Fin.elim0 := funext fun t => Fin.elim0 t
            simp only [ht, ↓reduceIte]
          rwa [hrew] at h1
        · have hM0 : ∀ x y, M x y = 0 := by
            intro x y
            by_contra hne
            have ⟨hx, hy⟩ := hsupp x y hne
            exact hAB ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩⟩
          have hnn : 0 ≤ (((A ×ˢ B).image (fun p => τ p.1 p.2)).card : ℝ) * K *
              (∑ x, a' x ^ 2) * (∑ y, b' y ^ 2) :=
            mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hK_nn)
              (Finset.sum_nonneg fun x _ => sq_nonneg _)) (Finset.sum_nonneg fun y _ => sq_nonneg _)
          simpa [hM0] using hnn
      | succ d ih =>
        intro M A B τ hsupp hprot hleaf a' b'
        have h0 := hprot ⟨0, Nat.zero_lt_succ d⟩ (fun _ => false)
        have hvac : ∀ (x y : Fin n → Bool) (u : Fin (d + 1)), u < ⟨0, Nat.zero_lt_succ d⟩ →
            τ x y u = false := fun _ _ u hu => absurd hu (Nat.not_lt_zero u.1)
        by_cases hAB : (A ×ˢ B).Nonempty
        · obtain ⟨⟨x0, y0⟩, hxy0⟩ := hAB
          have hx0 : x0 ∈ A := (Finset.mem_product.mp hxy0).1
          have hy0 : y0 ∈ B := (Finset.mem_product.mp hxy0).2
          let τ' : (Fin n → Bool) → (Fin n → Bool) → Fin d → Bool := fun x y t => τ x y t.succ
          let consB : Bool → (Fin d → Bool) → (Fin (d + 1) → Bool) := fun c w u =>
            if h : u.1 = 0 then c else w ⟨u.1 - 1, by omega⟩
          have hcons0 : ∀ (c : Bool) (w : Fin d → Bool), consB c w 0 = c := fun c w => by
            dsimp only [consB]; simp
          have hcons_succ : ∀ (c : Bool) (w : Fin d → Bool) (u : Fin d), consB c w u.succ = w u := fun c w u => by
            dsimp only [consB]
            have hne : u.succ.1 ≠ 0 := Nat.succ_ne_zero u.1
            simp only [hne, ↓reduceDIte]
            congr 1
          have hcons_inj : ∀ c : Bool, Function.Injective (consB c) := fun c s1 s2 h => by
            funext u
            have := congrFun h u.succ
            rwa [hcons_succ, hcons_succ] at this
          rcases h0 with hAlice | hBob
          · let bit0 : (Fin n → Bool) → Bool := fun x => τ x y0 0
            have hbit0 : ∀ x ∈ A, ∀ y ∈ B, τ x y 0 = bit0 x := fun x hx y hy =>
              hAlice x hx y hy y0 hy0 (hvac x y) (hvac x y0)
            let A0 : Finset (Fin n → Bool) := A.filter fun x => bit0 x = false
            let A1 : Finset (Fin n → Bool) := A.filter fun x => bit0 x = true
            let M0 : (Fin n → Bool) → (Fin n → Bool) → ℝ := fun x y => if bit0 x = false then M x y else 0
            let M1 : (Fin n → Bool) → (Fin n → Bool) → ℝ := fun x y => if bit0 x = true then M x y else 0
            have hprot_sub : ∀ (A' : Finset (Fin n → Bool)) (c : Bool),
                A' ⊆ A → (∀ x ∈ A', ∀ y ∈ B, τ x y 0 = c) →
                ∀ t : Fin d, ∀ w : Fin d → Bool,
                  (∀ x ∈ A', ∀ y ∈ B, ∀ y' ∈ B, (∀ u < t, τ' x y u = w u) → (∀ u < t, τ' x y' u = w u) →
                    τ' x y t = τ' x y' t) ∨
                  (∀ x ∈ A', ∀ x' ∈ A', ∀ y ∈ B, (∀ u < t, τ' x y u = w u) → (∀ u < t, τ' x' y u = w u) →
                    τ' x y t = τ' x' y t) := by
              intro A' c hA' hc t w
              have hstep := hprot t.succ (consB c w)
              have hlift : ∀ x ∈ A', ∀ y ∈ B, (∀ u < t, τ' x y u = w u) →
                  ∀ u < t.succ, τ x y u = consB c w u := by
                intro x hx y hy hprev u hu
                revert hu
                refine Fin.cases ?_ ?_ u
                · intro _; rw [hcons0]; exact hc x hx y hy
                · intro u' hu'
                  rw [hcons_succ]
                  exact hprev u' (Fin.succ_lt_succ_iff.mp hu')
              rcases hstep with hAl | hBo
              · left; intro x hx y hy y' hy' h1 h2
                exact hAl x (hA' hx) y hy y' hy' (hlift x hx y hy h1) (hlift x hx y' hy' h2)
              · right; intro x hx x' hx' y hy h1 h2
                exact hBo x (hA' hx) x' (hA' hx') y hy (hlift x hx y hy h1) (hlift x' hx' y hy h2)
            have hleaf_sub : ∀ (c : Bool) (Mc : (Fin n → Bool) → (Fin n → Bool) → ℝ),
                (∀ x y, Mc x y = if bit0 x = c then M x y else 0) →
                ∀ (s : Fin d → Bool) (a1 b1 : (Fin n → Bool) → ℝ), ∑ x, a1 x ^ 2 ≤ 1 → ∑ y, b1 y ^ 2 ≤ 1 →
                  (∑ x, ∑ y, if τ' x y = s then a1 x * Mc x y * b1 y else 0) ^ 2 ≤ K := by
              intro c Mc hMc s a1 b1 ha1 hb1
              have h1 := hleaf (consB c s) a1 b1 ha1 hb1
              have hrew : (∑ x, ∑ y, if τ' x y = s then a1 x * Mc x y * b1 y else 0) =
                  ∑ x, ∑ y, if τ x y = consB c s then a1 x * M x y * b1 y else 0 := by
                refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
                by_cases hM : M x y = 0
                · simp [hMc x y, hM]
                · have ⟨hxA, hyB⟩ := hsupp x y hM
                  have h0eq : τ x y 0 = bit0 x := hbit0 x hxA y hyB
                  rw [hMc x y]
                  by_cases hbc : bit0 x = c
                  · simp only [hbc, ↓reduceIte]
                    have hiff : τ' x y = s ↔ τ x y = consB c s := by
                      constructor
                      · intro h; funext u; refine Fin.cases ?_ ?_ u
                        · rw [hcons0]; exact h0eq.trans hbc
                        · intro u'; rw [hcons_succ]; exact congrFun h u'
                      · intro h; funext u'; have := congrFun h u'.succ; rwa [hcons_succ] at this
                    by_cases hs : τ' x y = s
                    · simp only [hs, hiff.mp hs, ↓reduceIte]
                    · simp only [hs, mt hiff.mpr hs, ↓reduceIte]
                  · simp only [hbc, ↓reduceIte, mul_zero, zero_mul, ite_self]
                    have hne : τ x y ≠ consB c s := fun h => hbc (h0eq.symm.trans ((congrFun h 0).trans (hcons0 c s)))
                    simp only [hne, ↓reduceIte]
              rwa [hrew]
            let a0 : (Fin n → Bool) → ℝ := fun x => if bit0 x = false then a' x else 0
            let a1 : (Fin n → Bool) → ℝ := fun x => if bit0 x = true then a' x else 0
            have hbd0 := ih M0 A0 B τ'
              (fun x y h => by
                dsimp only [M0] at h
                by_cases hb0 : bit0 x = false
                · simp only [hb0, ↓reduceIte] at h
                  have ⟨hx, hy⟩ := hsupp x y h
                  exact ⟨Finset.mem_filter.mpr ⟨hx, hb0⟩, hy⟩
                · simp only [hb0] at h; exact absurd rfl h)
              (hprot_sub A0 false (Finset.filter_subset _ _) (fun x hx y hy =>
                (hbit0 x (Finset.mem_filter.mp hx).1 y hy).trans (Finset.mem_filter.mp hx).2))
              (hleaf_sub false M0 fun _ _ => rfl) a0 b'
            have hbd1 := ih M1 A1 B τ'
              (fun x y h => by
                dsimp only [M1] at h
                by_cases hb1 : bit0 x = true
                · simp only [hb1, ↓reduceIte] at h
                  have ⟨hx, hy⟩ := hsupp x y h
                  exact ⟨Finset.mem_filter.mpr ⟨hx, hb1⟩, hy⟩
                · simp only [hb1] at h; exact absurd rfl h)
              (hprot_sub A1 true (Finset.filter_subset _ _) (fun x hx y hy =>
                (hbit0 x (Finset.mem_filter.mp hx).1 y hy).trans (Finset.mem_filter.mp hx).2))
              (hleaf_sub true M1 fun _ _ => rfl) a1 b'
            have hsum_split : (∑ x, ∑ y, a' x * M x y * b' y) =
                (∑ x, ∑ y, a0 x * M0 x y * b' y) + (∑ x, ∑ y, a1 x * M1 x y * b' y) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun y _ => ?_
              dsimp only [a0, a1, M0, M1]
              cases bit0 x <;> simp
            have ha_split : (∑ x, a0 x ^ 2) + (∑ x, a1 x ^ 2) = ∑ x, a' x ^ 2 := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ => ?_
              dsimp only [a0, a1]
              cases bit0 x <;> simp
            have hcard_split : ((A0 ×ˢ B).image (fun p => τ' p.1 p.2)).card +
                ((A1 ×ˢ B).image (fun p => τ' p.1 p.2)).card ≤
                ((A ×ˢ B).image (fun p => τ p.1 p.2)).card := by
              let I0 := ((A0 ×ˢ B).image (fun p => τ' p.1 p.2)).image (consB false)
              let I1 := ((A1 ×ˢ B).image (fun p => τ' p.1 p.2)).image (consB true)
              have hdisj : Disjoint I0 I1 := Finset.disjoint_left.mpr fun s h1 h2 => by
                obtain ⟨s1, _, rfl⟩ := Finset.mem_image.mp h1
                obtain ⟨s2, _, heq⟩ := Finset.mem_image.mp h2
                have h0 := congrFun heq 0
                rw [hcons0, hcons0] at h0
                exact absurd h0 (by decide)
              have hsub : I0 ∪ I1 ⊆ (A ×ˢ B).image (fun p => τ p.1 p.2) := by
                refine Finset.union_subset ?_ ?_
                · intro s hs
                  obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
                  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hs'
                  have hx0 := Finset.mem_filter.mp (Finset.mem_product.mp hxy).1
                  have hyB := (Finset.mem_product.mp hxy).2
                  refine Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx0.1, hyB⟩, ?_⟩
                  funext u; refine Fin.cases ?_ ?_ u
                  · rw [hcons0]; exact (hbit0 x hx0.1 y hyB).trans hx0.2
                  · intro u'; rw [hcons_succ]
                · intro s hs
                  obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
                  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hs'
                  have hx1 := Finset.mem_filter.mp (Finset.mem_product.mp hxy).1
                  have hyB := (Finset.mem_product.mp hxy).2
                  refine Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx1.1, hyB⟩, ?_⟩
                  funext u; refine Fin.cases ?_ ?_ u
                  · rw [hcons0]; exact (hbit0 x hx1.1 y hyB).trans hx1.2
                  · intro u'; rw [hcons_succ]
              have hI0 : I0.card = ((A0 ×ˢ B).image (fun p => τ' p.1 p.2)).card :=
                Finset.card_image_of_injective _ (hcons_inj false)
              have hI1 : I1.card = ((A1 ×ˢ B).image (fun p => τ' p.1 p.2)).card :=
                Finset.card_image_of_injective _ (hcons_inj true)
              rw [← hI0, ← hI1, ← Finset.card_union_of_disjoint hdisj]
              exact Finset.card_le_card hsub
            rw [hsum_split]
            have hQ_nn : 0 ≤ ∑ y, b' y ^ 2 := Finset.sum_nonneg fun y _ => sq_nonneg _
            have hstep := hcs2 (∑ x, ∑ y, a0 x * M0 x y * b' y) (∑ x, ∑ y, a1 x * M1 x y * b' y)
              (((A0 ×ˢ B).image (fun p => τ' p.1 p.2)).card : ℝ)
              (((A1 ×ˢ B).image (fun p => τ' p.1 p.2)).card : ℝ)
              (K * (∑ x, a0 x ^ 2) * (∑ y, b' y ^ 2))
              (K * (∑ x, a1 x ^ 2) * (∑ y, b' y ^ 2))
              (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              (mul_nonneg (mul_nonneg hK_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hQ_nn)
              (mul_nonneg (mul_nonneg hK_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hQ_nn)
              (by linarith) (by linarith)
            have hcast_le : (((A0 ×ˢ B).image (fun p => τ' p.1 p.2)).card : ℝ) +
                (((A1 ×ˢ B).image (fun p => τ' p.1 p.2)).card : ℝ) ≤
                (((A ×ˢ B).image (fun p => τ p.1 p.2)).card : ℝ) := by exact_mod_cast hcard_split
            have hfactor : K * (∑ x, a0 x ^ 2) * (∑ y, b' y ^ 2) + K * (∑ x, a1 x ^ 2) * (∑ y, b' y ^ 2) =
                K * (∑ x, a' x ^ 2) * (∑ y, b' y ^ 2) := by rw [← ha_split]; ring
            rw [hfactor] at hstep
            have hnn_rhs : 0 ≤ K * (∑ x, a' x ^ 2) * (∑ y, b' y ^ 2) :=
              mul_nonneg (mul_nonneg hK_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hQ_nn
            have hmul_le := mul_le_mul_of_nonneg_right hcast_le hnn_rhs
            linarith
          · let bit0 : (Fin n → Bool) → Bool := fun y => τ x0 y 0
            have hbit0 : ∀ x ∈ A, ∀ y ∈ B, τ x y 0 = bit0 y := fun x hx y hy =>
              hBob x hx x0 hx0 y hy (hvac x y) (hvac x0 y)
            let B0 : Finset (Fin n → Bool) := B.filter fun y => bit0 y = false
            let B1 : Finset (Fin n → Bool) := B.filter fun y => bit0 y = true
            let M0 : (Fin n → Bool) → (Fin n → Bool) → ℝ := fun x y => if bit0 y = false then M x y else 0
            let M1 : (Fin n → Bool) → (Fin n → Bool) → ℝ := fun x y => if bit0 y = true then M x y else 0
            have hprot_sub : ∀ (B' : Finset (Fin n → Bool)) (c : Bool),
                B' ⊆ B → (∀ x ∈ A, ∀ y ∈ B', τ x y 0 = c) →
                ∀ t : Fin d, ∀ w : Fin d → Bool,
                  (∀ x ∈ A, ∀ y ∈ B', ∀ y' ∈ B', (∀ u < t, τ' x y u = w u) → (∀ u < t, τ' x y' u = w u) →
                    τ' x y t = τ' x y' t) ∨
                  (∀ x ∈ A, ∀ x' ∈ A, ∀ y ∈ B', (∀ u < t, τ' x y u = w u) → (∀ u < t, τ' x' y u = w u) →
                    τ' x y t = τ' x' y t) := by
              intro B' c hB' hc t w
              have hstep := hprot t.succ (consB c w)
              have hlift : ∀ x ∈ A, ∀ y ∈ B', (∀ u < t, τ' x y u = w u) →
                  ∀ u < t.succ, τ x y u = consB c w u := by
                intro x hx y hy hprev u hu
                revert hu
                refine Fin.cases ?_ ?_ u
                · intro _; rw [hcons0]; exact hc x hx y hy
                · intro u' hu'
                  rw [hcons_succ]
                  exact hprev u' (Fin.succ_lt_succ_iff.mp hu')
              rcases hstep with hAl | hBo
              · left; intro x hx y hy y' hy' h1 h2
                exact hAl x hx y (hB' hy) y' (hB' hy') (hlift x hx y hy h1) (hlift x hx y' hy' h2)
              · right; intro x hx x' hx' y hy h1 h2
                exact hBo x hx x' hx' y (hB' hy) (hlift x hx y hy h1) (hlift x' hx' y hy h2)
            have hleaf_sub : ∀ (c : Bool) (Mc : (Fin n → Bool) → (Fin n → Bool) → ℝ),
                (∀ x y, Mc x y = if bit0 y = c then M x y else 0) →
                ∀ (s : Fin d → Bool) (a1 b1 : (Fin n → Bool) → ℝ), ∑ x, a1 x ^ 2 ≤ 1 → ∑ y, b1 y ^ 2 ≤ 1 →
                  (∑ x, ∑ y, if τ' x y = s then a1 x * Mc x y * b1 y else 0) ^ 2 ≤ K := by
              intro c Mc hMc s a1 b1 ha1 hb1
              have h1 := hleaf (consB c s) a1 b1 ha1 hb1
              have hrew : (∑ x, ∑ y, if τ' x y = s then a1 x * Mc x y * b1 y else 0) =
                  ∑ x, ∑ y, if τ x y = consB c s then a1 x * M x y * b1 y else 0 := by
                refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
                by_cases hM : M x y = 0
                · simp [hMc x y, hM]
                · have ⟨hxA, hyB⟩ := hsupp x y hM
                  have h0eq : τ x y 0 = bit0 y := hbit0 x hxA y hyB
                  rw [hMc x y]
                  by_cases hbc : bit0 y = c
                  · simp only [hbc, ↓reduceIte]
                    have hiff : τ' x y = s ↔ τ x y = consB c s := by
                      constructor
                      · intro h; funext u; refine Fin.cases ?_ ?_ u
                        · rw [hcons0]; exact h0eq.trans hbc
                        · intro u'; rw [hcons_succ]; exact congrFun h u'
                      · intro h; funext u'; have := congrFun h u'.succ; rwa [hcons_succ] at this
                    by_cases hs : τ' x y = s
                    · simp only [hs, hiff.mp hs, ↓reduceIte]
                    · simp only [hs, mt hiff.mpr hs, ↓reduceIte]
                  · simp only [hbc, ↓reduceIte, mul_zero, zero_mul, ite_self]
                    have hne : τ x y ≠ consB c s := fun h => hbc (h0eq.symm.trans ((congrFun h 0).trans (hcons0 c s)))
                    simp only [hne, ↓reduceIte]
              rwa [hrew]
            let b0 : (Fin n → Bool) → ℝ := fun y => if bit0 y = false then b' y else 0
            let b1 : (Fin n → Bool) → ℝ := fun y => if bit0 y = true then b' y else 0
            have hbd0 := ih M0 A B0 τ'
              (fun x y h => by
                dsimp only [M0] at h
                by_cases hb0 : bit0 y = false
                · simp only [hb0, ↓reduceIte] at h
                  have ⟨hx, hy⟩ := hsupp x y h
                  exact ⟨hx, Finset.mem_filter.mpr ⟨hy, hb0⟩⟩
                · simp only [hb0] at h; exact absurd rfl h)
              (hprot_sub B0 false (Finset.filter_subset _ _) (fun x hx y hy =>
                (hbit0 x hx y (Finset.mem_filter.mp hy).1).trans (Finset.mem_filter.mp hy).2))
              (hleaf_sub false M0 fun _ _ => rfl) a' b0
            have hbd1 := ih M1 A B1 τ'
              (fun x y h => by
                dsimp only [M1] at h
                by_cases hb1 : bit0 y = true
                · simp only [hb1, ↓reduceIte] at h
                  have ⟨hx, hy⟩ := hsupp x y h
                  exact ⟨hx, Finset.mem_filter.mpr ⟨hy, hb1⟩⟩
                · simp only [hb1] at h; exact absurd rfl h)
              (hprot_sub B1 true (Finset.filter_subset _ _) (fun x hx y hy =>
                (hbit0 x hx y (Finset.mem_filter.mp hy).1).trans (Finset.mem_filter.mp hy).2))
              (hleaf_sub true M1 fun _ _ => rfl) a' b1
            have hsum_split : (∑ x, ∑ y, a' x * M x y * b' y) =
                (∑ x, ∑ y, a' x * M0 x y * b0 y) + (∑ x, ∑ y, a' x * M1 x y * b1 y) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun y _ => ?_
              dsimp only [b0, b1, M0, M1]
              cases bit0 y <;> simp
            have hb_split : (∑ y, b0 y ^ 2) + (∑ y, b1 y ^ 2) = ∑ y, b' y ^ 2 := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun y _ => ?_
              dsimp only [b0, b1]
              cases bit0 y <;> simp
            have hcard_split : ((A ×ˢ B0).image (fun p => τ' p.1 p.2)).card +
                ((A ×ˢ B1).image (fun p => τ' p.1 p.2)).card ≤
                ((A ×ˢ B).image (fun p => τ p.1 p.2)).card := by
              let I0 := ((A ×ˢ B0).image (fun p => τ' p.1 p.2)).image (consB false)
              let I1 := ((A ×ˢ B1).image (fun p => τ' p.1 p.2)).image (consB true)
              have hdisj : Disjoint I0 I1 := Finset.disjoint_left.mpr fun s h1 h2 => by
                obtain ⟨s1, _, rfl⟩ := Finset.mem_image.mp h1
                obtain ⟨s2, _, heq⟩ := Finset.mem_image.mp h2
                have h0 := congrFun heq 0
                rw [hcons0, hcons0] at h0
                exact absurd h0 (by decide)
              have hsub : I0 ∪ I1 ⊆ (A ×ˢ B).image (fun p => τ p.1 p.2) := by
                refine Finset.union_subset ?_ ?_
                · intro s hs
                  obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
                  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hs'
                  have hxA := (Finset.mem_product.mp hxy).1
                  have hy0 := Finset.mem_filter.mp (Finset.mem_product.mp hxy).2
                  refine Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hxA, hy0.1⟩, ?_⟩
                  funext u; refine Fin.cases ?_ ?_ u
                  · rw [hcons0]; exact (hbit0 x hxA y hy0.1).trans hy0.2
                  · intro u'; rw [hcons_succ]
                · intro s hs
                  obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
                  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hs'
                  have hxA := (Finset.mem_product.mp hxy).1
                  have hy1 := Finset.mem_filter.mp (Finset.mem_product.mp hxy).2
                  refine Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hxA, hy1.1⟩, ?_⟩
                  funext u; refine Fin.cases ?_ ?_ u
                  · rw [hcons0]; exact (hbit0 x hxA y hy1.1).trans hy1.2
                  · intro u'; rw [hcons_succ]
              have hI0 : I0.card = ((A ×ˢ B0).image (fun p => τ' p.1 p.2)).card :=
                Finset.card_image_of_injective _ (hcons_inj false)
              have hI1 : I1.card = ((A ×ˢ B1).image (fun p => τ' p.1 p.2)).card :=
                Finset.card_image_of_injective _ (hcons_inj true)
              rw [← hI0, ← hI1, ← Finset.card_union_of_disjoint hdisj]
              exact Finset.card_le_card hsub
            rw [hsum_split]
            have hP_nn : 0 ≤ ∑ x, a' x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
            have hstep := hcs2 (∑ x, ∑ y, a' x * M0 x y * b0 y) (∑ x, ∑ y, a' x * M1 x y * b1 y)
              (((A ×ˢ B0).image (fun p => τ' p.1 p.2)).card : ℝ)
              (((A ×ˢ B1).image (fun p => τ' p.1 p.2)).card : ℝ)
              (K * (∑ x, a' x ^ 2) * (∑ y, b0 y ^ 2))
              (K * (∑ x, a' x ^ 2) * (∑ y, b1 y ^ 2))
              (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              (mul_nonneg (mul_nonneg hK_nn hP_nn) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
              (mul_nonneg (mul_nonneg hK_nn hP_nn) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
              (by linarith) (by linarith)
            have hcast_le : (((A ×ˢ B0).image (fun p => τ' p.1 p.2)).card : ℝ) +
                (((A ×ˢ B1).image (fun p => τ' p.1 p.2)).card : ℝ) ≤
                (((A ×ˢ B).image (fun p => τ p.1 p.2)).card : ℝ) := by exact_mod_cast hcard_split
            have hfactor : K * (∑ x, a' x ^ 2) * (∑ y, b0 y ^ 2) + K * (∑ x, a' x ^ 2) * (∑ y, b1 y ^ 2) =
                K * (∑ x, a' x ^ 2) * (∑ y, b' y ^ 2) := by rw [← hb_split]; ring
            rw [hfactor] at hstep
            have hnn_rhs : 0 ≤ K * (∑ x, a' x ^ 2) * (∑ y, b' y ^ 2) :=
              mul_nonneg (mul_nonneg hK_nn hP_nn) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            have hmul_le := mul_le_mul_of_nonneg_right hcast_le hnn_rhs
            linarith
        · have hM0 : ∀ x y, M x y = 0 := by
            intro x y
            by_contra hne
            have ⟨hx, hy⟩ := hsupp x y hne
            exact hAB ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩⟩
          have hnn : 0 ≤ (((A ×ˢ B).image (fun p => τ p.1 p.2)).card : ℝ) * K *
              (∑ x, a' x ^ 2) * (∑ y, b' y ^ 2) :=
            mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hK_nn)
              (Finset.sum_nonneg fun x _ => sq_nonneg _)) (Finset.sum_nonneg fun y _ => sq_nonneg _)
          simpa [hM0] using hnn
    have hprot_res : ∀ t : Fin d, ∀ w : Fin d → Bool,
        (∀ x ∈ A, ∀ y ∈ B, ∀ y' ∈ B, (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
          τ x y t = τ x y' t) ∨
        (∀ x ∈ A, ∀ x' ∈ A, ∀ y ∈ B, (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
          τ x y t = τ x' y t) := by
      intro t w
      rcases hprot t w with hAl | hBo
      · left; exact fun x _ y _ y' _ h1 h2 => hAl x y y' h1 h2
      · right; exact fun x _ x' _ y _ h1 h2 => hBo x x' y h1 h2
    have hfin := hind d M A B τ hsupp hprot_res hleaf a b
    have hP_nn : 0 ≤ ∑ x, a x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hQ_nn : 0 ≤ ∑ y, b y ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hCK_nn : 0 ≤ (((A ×ˢ B).image (fun p => τ p.1 p.2)).card : ℝ) * K :=
      mul_nonneg (Nat.cast_nonneg _) hK_nn
    have hPQ_le1 : (∑ x, a x ^ 2) * (∑ y, b y ^ 2) ≤ 1 := by nlinarith
    calc (∑ x, ∑ y, a x * M x y * b y) ^ 2
        ≤ (((A ×ˢ B).image (fun p => τ p.1 p.2)).card : ℝ) * K * ((∑ x, a x ^ 2) * (∑ y, b y ^ 2)) := by linarith
      _ ≤ (((A ×ˢ B).image (fun p => τ p.1 p.2)).card : ℝ) * K * 1 := mul_le_mul_of_nonneg_left hPQ_le1 hCK_nn
      _ = (((A ×ˢ B).image (fun p => τ p.1 p.2)).card : ℝ) * K := mul_one _
  · intro n M K huniq hrect a b ha hb
    let X : Fin n → Finset (Fin n → Bool) := fun i => Finset.univ.filter fun x => x i = true
    let Y : Fin n → Finset (Fin n → Bool) := fun i => Finset.univ.filter fun y => y i = false
    let S : Fin n → ℝ := fun i => ∑ x ∈ X i, ∑ y ∈ Y i, a x * M x y * b y
    have hdecomp : (∑ x, ∑ y, a x * M x y * b y) = ∑ i : Fin n, S i := by
      have h1 : ∀ i : Fin n, S i = ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          if x i = true ∧ y i = false then a x * M x y * b y else 0 := by
        intro i
        dsimp only [S, X, Y]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x i = true
        · simp only [hx, true_and, ↓reduceIte]
          rw [Finset.sum_filter]
        · have hxf : x i = false := Bool.eq_false_iff.mpr hx
          simp [hxf]
      symm
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hM : M x y = 0
      · simp [hM]
      · obtain ⟨i0, hi0, huniq0⟩ := huniq x y hM
        rw [Finset.sum_eq_single i0]
        · simp only [hi0, and_self, ↓reduceIte]
        · intro i _ hne
          have hnot : ¬ (x i = true ∧ y i = false) := fun h => hne (huniq0 i h)
          simp only [hnot, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ i0) h
    rw [hdecomp]
    have hcs_aux : ∀ f : Fin n → ℝ,
        (∑ i : Fin n, f i) ^ 2 ≤ ((Finset.univ : Finset (Fin n)).card : ℝ) * ∑ i : Fin n, f i ^ 2 := by
      intro f
      have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (f i - f j) ^ 2 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
      have hexp : ∑ i : Fin n, ∑ j : Fin n, (f i - f j) ^ 2 =
          2 * (((Finset.univ : Finset (Fin n)).card : ℝ) * ∑ i : Fin n, f i ^ 2 - (∑ i : Fin n, f i) ^ 2) := by
        simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        have h1 : ∑ i : Fin n, ∑ j : Fin n, 2 * f i * f j = 2 * (∑ i : Fin n, f i) ^ 2 := by
          calc ∑ i : Fin n, ∑ j : Fin n, 2 * f i * f j
              = ∑ i : Fin n, ∑ j : Fin n, (2 * f i) * f j := Finset.sum_congr rfl fun i _ =>
                  Finset.sum_congr rfl fun j _ => by ring
            _ = ∑ i : Fin n, (2 * f i) * ∑ j : Fin n, f j := Finset.sum_congr rfl fun i _ =>
                  (Finset.mul_sum _ _ _).symm
            _ = (∑ i : Fin n, 2 * f i) * ∑ j : Fin n, f j := (Finset.sum_mul _ _ _).symm
            _ = 2 * (∑ i : Fin n, f i) ^ 2 := by rw [← Finset.mul_sum]; ring
        have h2 : ∑ i : Fin n, ((Finset.univ : Finset (Fin n)).card : ℝ) * f i ^ 2 =
            ((Finset.univ : Finset (Fin n)).card : ℝ) * ∑ i : Fin n, f i ^ 2 :=
          (Finset.mul_sum _ _ _).symm
        rw [h1, h2]; ring
      linarith
    have hcs := hcs_aux S
    have hS_le : ∀ i : Fin n, S i ^ 2 ≤ K := fun i =>
      hrect (X i) (Y i) i (fun x hx => (Finset.mem_filter.mp hx).2)
        (fun y hy => (Finset.mem_filter.mp hy).2) a b ha hb
    have hsum_le : ∑ i : Fin n, S i ^ 2 ≤ (n : ℝ) * K := by
      calc ∑ i : Fin n, S i ^ 2 ≤ ∑ _i : Fin n, K := Finset.sum_le_sum fun i _ => hS_le i
        _ = ((Finset.univ : Finset (Fin n)).card : ℝ) * K := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (n : ℝ) * K := by simp
    have hcard : ((Finset.univ : Finset (Fin n)).card : ℝ) = (n : ℝ) := by simp
    rw [hcard] at hcs
    calc (∑ i : Fin n, S i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, S i ^ 2 := hcs
      _ ≤ (n : ℝ) * ((n : ℝ) * K) := mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg n)
      _ = (n : ℝ) ^ 2 * K := by ring
