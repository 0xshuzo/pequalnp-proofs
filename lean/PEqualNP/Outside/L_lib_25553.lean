import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25553_aux

open scoped Classical

private def swapFun (a b a' b' x : Fin 3) : Fin 3 :=
  if x = a then a' else if x = b then b' else -(a' + b')

private theorem swapFun_left_inv :
    ∀ (a b a' b' x : Fin 3), a ≠ b → a' ≠ b' →
      swapFun a' b' a b (swapFun a b a' b' x) = x := by
  decide

private theorem swapFun_apply_a (a b a' b' : Fin 3) :
    swapFun a b a' b' a = a' := by
  simp [swapFun]

private theorem swapFun_apply_b (a b a' b' : Fin 3) (h : a ≠ b) :
    swapFun a b a' b' b = b' := by
  simp [swapFun, Ne.symm h]

private theorem perm_of_ne (a b a' b' : Fin 3) (h1 : a ≠ b) (h2 : a' ≠ b') :
    ∃ π : Equiv.Perm (Fin 3), π a = a' ∧ π b = b' := by
  refine ⟨⟨swapFun a b a' b', swapFun a' b' a b,
    fun x => swapFun_left_inv a b a' b' x h1 h2,
    fun y => swapFun_left_inv a' b' a b y h2 h1⟩,
    swapFun_apply_a a b a' b', swapFun_apply_b a b a' b' h1⟩

private theorem fin3_third_unique :
    ∀ (p q y1 y2 : Fin 3), p ≠ q → y1 ≠ p → y1 ≠ q → y2 ≠ p → y2 ≠ q → y1 = y2 := by
  decide

private theorem perm_eq_of_eq_two (π₁ π₂ : Equiv.Perm (Fin 3)) (a b : Fin 3)
    (hab : a ≠ b) (ha : π₁ a = π₂ a) (hb : π₁ b = π₂ b) : π₁ = π₂ := by
  apply Equiv.ext
  intro x
  by_cases hxa : x = a
  · subst hxa; exact ha
  · by_cases hxb : x = b
    · subst hxb; exact hb
    · have hpq : π₁ a ≠ π₁ b := fun h => hab (π₁.injective h)
      have h1a : π₁ x ≠ π₁ a := fun h => hxa (π₁.injective h)
      have h1b : π₁ x ≠ π₁ b := fun h => hxb (π₁.injective h)
      have h2a : π₂ x ≠ π₁ a := by rw [ha]; exact fun h => hxa (π₂.injective h)
      have h2b : π₂ x ≠ π₁ b := by rw [hb]; exact fun h => hxb (π₂.injective h)
      exact fin3_third_unique (π₁ a) (π₁ b) (π₁ x) (π₂ x) hpq h1a h1b h2a h2b

end PEqualNP.Outside.L_lib_25553_aux

theorem PEqualNP.Outside.L_lib_25553 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ x y, adj x y = adj y x) → (∀ x, adj x x = false) →
  let P := fun c : Fin n → Fin 3 => ∀ x y, adj x y = true → c x ≠ c y
  let Coh := fun S : Finset (Fin n) =>
    ∀ c c' : Fin n → Fin 3, P c → P c' → ∃ π : Equiv.Perm (Fin 3), ∀ w ∈ S, c' w = π (c w)
  let Blk := fun B : Finset (Fin n) => Coh B ∧ ∀ S : Finset (Fin n), Coh S → B ⊆ S → S = B;
  (∃ c, P c) →
  (∀ B B' : Finset (Fin n), Blk B → Blk B' → B ≠ B' →
     ∀ u ∈ B ∩ B', ∀ v ∈ B ∩ B', ∀ c, P c → c u = c v) ∧
  (∀ u v, adj u v = true → ∃! B : Finset (Fin n), Blk B ∧ u ∈ B ∧ v ∈ B) := by
  intro n adj _ _
  dsimp only
  rintro ⟨c0, hc0⟩
  have hpart1 : ∀ B B' : Finset (Fin n),
      ((∀ c c' : Fin n → Fin 3,
          (∀ x y, adj x y = true → c x ≠ c y) →
          (∀ x y, adj x y = true → c' x ≠ c' y) →
          ∃ π : Equiv.Perm (Fin 3), ∀ w ∈ B, c' w = π (c w)) ∧
        ∀ S : Finset (Fin n),
          (∀ c c' : Fin n → Fin 3,
            (∀ x y, adj x y = true → c x ≠ c y) →
            (∀ x y, adj x y = true → c' x ≠ c' y) →
            ∃ π : Equiv.Perm (Fin 3), ∀ w ∈ S, c' w = π (c w)) →
          B ⊆ S → S = B) →
      ((∀ c c' : Fin n → Fin 3,
          (∀ x y, adj x y = true → c x ≠ c y) →
          (∀ x y, adj x y = true → c' x ≠ c' y) →
          ∃ π : Equiv.Perm (Fin 3), ∀ w ∈ B', c' w = π (c w)) ∧
        ∀ S : Finset (Fin n),
          (∀ c c' : Fin n → Fin 3,
            (∀ x y, adj x y = true → c x ≠ c y) →
            (∀ x y, adj x y = true → c' x ≠ c' y) →
            ∃ π : Equiv.Perm (Fin 3), ∀ w ∈ S, c' w = π (c w)) →
          B' ⊆ S → S = B') →
      B ≠ B' →
      ∀ u ∈ B ∩ B', ∀ v ∈ B ∩ B', ∀ c : Fin n → Fin 3, (∀ x y, adj x y = true → c x ≠ c y) → c u = c v := by
    intro B B' hB hB' hne u hu v hv c hc
    by_contra huv
    have huB : u ∈ B := (Finset.mem_inter.mp hu).1
    have huB' : u ∈ B' := (Finset.mem_inter.mp hu).2
    have hvB : v ∈ B := (Finset.mem_inter.mp hv).1
    have hvB' : v ∈ B' := (Finset.mem_inter.mp hv).2
    have hCohU : ∀ c1 c2 : Fin n → Fin 3,
        (∀ x y, adj x y = true → c1 x ≠ c1 y) →
        (∀ x y, adj x y = true → c2 x ≠ c2 y) →
        ∃ π : Equiv.Perm (Fin 3), ∀ w ∈ B ∪ B', c2 w = π (c1 w) := by
      intro c1 c2 hc1 hc2
      rcases hB.1 c c1 hc hc1 with ⟨τ, hτ⟩
      have h1ne : c1 u ≠ c1 v := by
        rw [hτ u huB, hτ v hvB]
        exact fun h => huv (τ.injective h)
      rcases hB.1 c1 c2 hc1 hc2 with ⟨π1, hπ1⟩
      rcases hB'.1 c1 c2 hc1 hc2 with ⟨π2, hπ2⟩
      have hπeq : π1 = π2 := PEqualNP.Outside.L_lib_25553_aux.perm_eq_of_eq_two π1 π2 (c1 u) (c1 v) h1ne
        ((hπ1 u huB).symm.trans (hπ2 u huB'))
        ((hπ1 v hvB).symm.trans (hπ2 v hvB'))
      refine ⟨π1, fun w hw => ?_⟩
      rcases Finset.mem_union.mp hw with hwB | hwB'
      · exact hπ1 w hwB
      · rw [hπeq]; exact hπ2 w hwB'
    have h1 := hB.2 (B ∪ B') hCohU Finset.subset_union_left
    have h2 := hB'.2 (B ∪ B') hCohU Finset.subset_union_right
    exact hne (h1.symm.trans h2)
  refine ⟨hpart1, ?_⟩
  intro u v huv
  have hcoh : ∀ c c' : Fin n → Fin 3,
      (∀ x y, adj x y = true → c x ≠ c y) →
      (∀ x y, adj x y = true → c' x ≠ c' y) →
      ∃ π : Equiv.Perm (Fin 3), ∀ w ∈ ({u, v} : Finset (Fin n)), c' w = π (c w) := by
    intro c c' hc hc'
    rcases PEqualNP.Outside.L_lib_25553_aux.perm_of_ne (c u) (c v) (c' u) (c' v)
      (hc u v huv) (hc' u v huv) with ⟨π, hπu, hπv⟩
    refine ⟨π, fun w hw => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hπu.symm
    · exact hπv.symm
  classical
  let M : Finset (Finset (Fin n)) := Finset.univ.filter fun S =>
    ({u, v} : Finset (Fin n)) ⊆ S ∧
    ∀ c c' : Fin n → Fin 3,
      (∀ x y, adj x y = true → c x ≠ c y) →
      (∀ x y, adj x y = true → c' x ≠ c' y) →
      ∃ π : Equiv.Perm (Fin 3), ∀ w ∈ S, c' w = π (c w)
  have hM : M.Nonempty := ⟨{u, v}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.refl _, hcoh⟩⟩
  rcases Finset.exists_max_image M Finset.card hM with ⟨B, hBM, hBmax⟩
  rcases (Finset.mem_filter.mp hBM).2 with ⟨huvB, hBCoh⟩
  have hBlkB : (∀ c c' : Fin n → Fin 3,
      (∀ x y, adj x y = true → c x ≠ c y) →
      (∀ x y, adj x y = true → c' x ≠ c' y) →
      ∃ π : Equiv.Perm (Fin 3), ∀ w ∈ B, c' w = π (c w)) ∧
      ∀ S : Finset (Fin n),
        (∀ c c' : Fin n → Fin 3,
          (∀ x y, adj x y = true → c x ≠ c y) →
          (∀ x y, adj x y = true → c' x ≠ c' y) →
          ∃ π : Equiv.Perm (Fin 3), ∀ w ∈ S, c' w = π (c w)) →
        B ⊆ S → S = B := by
    refine ⟨hBCoh, fun S hSCoh hBS => ?_⟩
    have hSM : S ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huvB.trans hBS, hSCoh⟩
    exact (Finset.eq_of_subset_of_card_le hBS (hBmax S hSM)).symm
  refine ⟨B, ⟨hBlkB, huvB (by simp), huvB (by simp)⟩, ?_⟩
  rintro B' ⟨hBlkB', huB', hvB'⟩
  by_contra hne
  have heq := hpart1 B' B hBlkB' hBlkB hne u (Finset.mem_inter.mpr ⟨huB', huvB (by simp)⟩)
    v (Finset.mem_inter.mpr ⟨hvB', huvB (by simp)⟩) c0 hc0
  exact hc0 u v huv heq
