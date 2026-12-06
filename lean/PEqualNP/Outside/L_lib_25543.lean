import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25543 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  let E : Fin n × Fin n → Prop := fun e => e.1 < e.2 ∧ adj e.1 e.2 = true
  let V : Fin n × Fin n × Fin 3 → Fin n := fun p => if p.2.2 = 0 then p.1 else p.2.1
  let J : Fin n × Fin n × Fin 3 → Fin n × Fin n × Fin 3 → Prop := fun p q =>
    (E (p.1, p.2.1) ∧ p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 ≠ q.2.2) ∨
    (E (p.1, p.2.1) ∧ E (q.1, q.2.1) ∧ (p.1, p.2.1) ≠ (q.1, q.2.1) ∧ p.2.2 ≠ 2 ∧
      ∃ j : Fin 3, j ≠ 2 ∧ V (q.1, q.2.1, j) = V p ∧ q.2.2 ≠ j);
  (∃ c : Fin n × Fin n × Fin 3 → Fin 3, ∀ p q, J p q → c p ≠ c q) ↔
  (∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) := by
  intro n adj hsym hirr
  dsimp only
  constructor
  · rintro ⟨c, hc⟩
    have hfin3 : ∀ (f : Fin 3 → Fin 3) (x i : Fin 3),
        Function.Injective f → (∀ k, k ≠ i → x ≠ f k) → x = f i := by
      intro f x i hinj hne
      obtain ⟨k, hk⟩ := (Finite.injective_iff_surjective.mp hinj) x
      by_cases hki : k = i
      · rw [← hk, hki]
      · exact absurd hk.symm (hne k hki)
    have hagree : ∀ (u₁ v₁ u₂ v₂ : Fin n) (i₁ i₂ : Fin 3),
        (u₁ < v₁ ∧ adj u₁ v₁ = true) → (u₂ < v₂ ∧ adj u₂ v₂ = true) →
        i₁ ≠ 2 → i₂ ≠ 2 →
        (if i₁ = 0 then u₁ else v₁) = (if i₂ = 0 then u₂ else v₂) →
        c (u₁, v₁, i₁) = c (u₂, v₂, i₂) := by
      intro u₁ v₁ u₂ v₂ i₁ i₂ hE1 hE2 hi1 hi2 hV
      by_cases he : (u₁, v₁) = (u₂, v₂)
      · rcases Prod.mk.inj he with ⟨rfl, rfl⟩
        have hii : i₁ = i₂ := by
          fin_cases i₁ <;> fin_cases i₂ <;> simp at hi1 hi2 hV ⊢
          · exact absurd hV (ne_of_lt hE1.1)
          · exact absurd hV.symm (ne_of_lt hE1.1)
        rw [hii]
      · refine hfin3 (fun k => c (u₂, v₂, k)) (c (u₁, v₁, i₁)) i₂ ?_ ?_
        · intro a b hab
          by_contra hne
          exact hc (u₂, v₂, a) (u₂, v₂, b) (Or.inl ⟨hE2, rfl, rfl, hne⟩) hab
        · intro k hki
          exact hc (u₁, v₁, i₁) (u₂, v₂, k)
            (Or.inr ⟨hE1, hE2, he, hi1, i₂, hi2, hV.symm, hki⟩)
    let P : Fin n → Prop := fun x =>
      ∃ u v : Fin n, ∃ i : Fin 3, (u < v ∧ adj u v = true) ∧ i ≠ 2 ∧ (if i = 0 then u else v) = x
    let g : Fin n → Fin 3 := fun x =>
      if h : P x then c (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose) else 0
    have hg_eq : ∀ (u v : Fin n) (i : Fin 3),
        (u < v ∧ adj u v = true) → i ≠ 2 → g (if i = 0 then u else v) = c (u, v, i) := by
      intro u v i hE hi
      have hP : P (if i = 0 then u else v) := ⟨u, v, i, hE, hi, rfl⟩
      simp only [g, dif_pos hP]
      rcases hP.choose_spec.choose_spec.choose_spec with ⟨hE', hi', hV'⟩
      exact hagree _ _ u v _ i hE' hE hi' hi hV'
    refine ⟨g, ?_⟩
    intro u v huv
    have hne : u ≠ v := by
      intro h; subst h; rw [hirr] at huv; exact Bool.false_ne_true huv
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hE : u < v ∧ adj u v = true := ⟨hlt, huv⟩
      have hgu : g u = c (u, v, 0) := by simpa using hg_eq u v 0 hE (by decide)
      have hgv : g v = c (u, v, 1) := by simpa using hg_eq u v 1 hE (by decide)
      rw [hgu, hgv]
      exact hc (u, v, 0) (u, v, 1) (Or.inl ⟨hE, rfl, rfl, by simp⟩)
    · have hvu : adj v u = true := by rw [hsym]; exact huv
      have hE : v < u ∧ adj v u = true := ⟨hgt, hvu⟩
      have hgv : g v = c (v, u, 0) := by simpa using hg_eq v u 0 hE (by decide)
      have hgu : g u = c (v, u, 1) := by simpa using hg_eq v u 1 hE (by decide)
      rw [hgu, hgv]
      exact hc (v, u, 1) (v, u, 0) (Or.inl ⟨hE, rfl, rfl, by simp⟩)
  · rintro ⟨c, hc⟩
    let c' : Fin n × Fin n × Fin 3 → Fin 3 := fun p =>
      if p.2.2 = 0 then c p.1 else if p.2.2 = 1 then c p.2.1 else -(c p.1 + c p.2.1)
    have htri : ∀ a b : Fin 3, a ≠ b → ∀ i j : Fin 3, i ≠ j →
        (if i = 0 then a else if i = 1 then b else -(a + b)) ≠
        (if j = 0 then a else if j = 1 then b else -(a + b)) := by
      decide
    have hval : ∀ (u v : Fin n) (i : Fin 3), i ≠ 2 →
        c' (u, v, i) = c (if i = 0 then u else v) := by
      intro u v i hi
      fin_cases i <;> simp [c'] at hi ⊢
    refine ⟨c', ?_⟩
    intro p q hJ
    rcases hJ with ⟨hE, h1, h2, hne⟩ | ⟨_, hEq, _, hp2, j, hj2, hV, hqj⟩
    · have hcab : c p.1 ≠ c p.2.1 := hc p.1 p.2.1 hE.2
      change (if p.2.2 = 0 then c p.1 else if p.2.2 = 1 then c p.2.1 else -(c p.1 + c p.2.1)) ≠
             (if q.2.2 = 0 then c q.1 else if q.2.2 = 1 then c q.2.1 else -(c q.1 + c q.2.1))
      rw [← h1, ← h2]
      exact htri (c p.1) (c p.2.1) hcab p.2.2 q.2.2 hne
    · have hp_eq : c' p = c' (q.1, q.2.1, j) := by
        have h1 : c' p = c (if p.2.2 = 0 then p.1 else p.2.1) := by
          simpa using hval p.1 p.2.1 p.2.2 hp2
        have h2 := hval q.1 q.2.1 j hj2
        rw [h1, ← hV, ← h2]
      rw [hp_eq]
      have hcab : c q.1 ≠ c q.2.1 := hc q.1 q.2.1 hEq.2
      change (if j = 0 then c q.1 else if j = 1 then c q.2.1 else -(c q.1 + c q.2.1)) ≠
             (if q.2.2 = 0 then c q.1 else if q.2.2 = 1 then c q.2.1 else -(c q.1 + c q.2.1))
      exact htri (c q.1) (c q.2.1) hcab j q.2.2 hqj.symm
