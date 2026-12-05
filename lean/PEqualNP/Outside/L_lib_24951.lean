import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24951_aux

private lemma cut_vertex_card (n : ℕ) (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)) (a : Fin n)
    (ha : a ∈ S)
    (hcut : ∀ u v, u ∈ S → u ≠ a → v ∉ S → adj u v = false ∧ adj v u = false) :
    (Finset.univ.filter fun c : Fin n → Fin 3 => ∀ u v, adj u v = true → c u ≠ c v).card * 3 ^ n =
    (Finset.univ.filter fun c : Fin n → Fin 3 => ∀ u v, u ∈ S → v ∈ S → adj u v = true → c u ≠ c v).card *
    (Finset.univ.filter fun c : Fin n → Fin 3 =>
        ∀ u v, (u ∉ S ∨ u = a) → (v ∉ S ∨ v = a) → adj u v = true → c u ≠ c v).card := by
  let CG : Finset (Fin n → Fin 3) :=
    Finset.univ.filter fun c => ∀ u v, adj u v = true → c u ≠ c v
  let CS : Finset (Fin n → Fin 3) :=
    Finset.univ.filter fun c => ∀ u v, u ∈ S → v ∈ S → adj u v = true → c u ≠ c v
  let CT : Finset (Fin n → Fin 3) :=
    Finset.univ.filter fun c => ∀ u v, (u ∉ S ∨ u = a) → (v ∉ S ∨ v = a) → adj u v = true → c u ≠ c v
  have hpow : (Finset.univ : Finset (Fin n → Fin 3)).card = 3 ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  change CG.card * 3 ^ n = CS.card * CT.card
  rw [← hpow, ← Finset.card_product, ← Finset.card_product]
  let fwd : (Fin n → Fin 3) × (Fin n → Fin 3) → (Fin n → Fin 3) × (Fin n → Fin 3) :=
    fun p =>
      (fun u => if u ∈ S then p.1 u + p.2 a else p.2 u,
       fun u => if u ∈ S ∧ u ≠ a then p.2 u else p.1 u)
  apply Finset.card_bij (fun p _ => fwd p)
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_univ, and_true, CG, CS, CT, Finset.mem_filter,
      true_and, fwd] at hp ⊢
    refine ⟨?_, ?_⟩
    · intro u v hu hv huv
      simp only [hu, hv, ite_true]
      intro heq
      exact hp u v huv (add_right_cancel heq)
    · intro u v hu hv huv
      have hnu : ¬ (u ∈ S ∧ u ≠ a) := by rintro ⟨h1, h2⟩; rcases hu with h | rfl; exact h h1; exact h2 rfl
      have hnv : ¬ (v ∈ S ∧ v ≠ a) := by rintro ⟨h1, h2⟩; rcases hv with h | rfl; exact h h1; exact h2 rfl
      simp only [hnu, hnv, ite_false]
      exact hp u v huv
  · intro p1 _ p2 _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    have hca : p1.1 a = p2.1 a := by
      have := congrFun h2 a
      simpa [fwd] using this
    have hga : p1.2 a = p2.2 a := by
      have := congrFun h1 a
      simp only [fwd, ha, ite_true, hca] at this
      exact add_left_cancel this
    apply Prod.ext <;> funext u
    · by_cases hu : u ∈ S
      · have := congrFun h1 u
        simp only [fwd, hu, ite_true, hga] at this
        exact add_right_cancel this
      · have := congrFun h2 u
        simpa [fwd, hu] using this
    · by_cases hu : u ∈ S
      · by_cases hua : u = a
        · rw [hua, hga]
        · have := congrFun h2 u
          simpa [fwd, hu, hua] using this
      · have := congrFun h1 u
        simpa [fwd, hu] using this
  · intro q hq
    simp only [Finset.mem_product, CS, CT, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨hq1, hq2⟩
    let δ : Fin 3 := q.1 a - q.2 a
    let c : Fin n → Fin 3 := fun u => if u ∈ S then q.1 u - δ else q.2 u
    let g : Fin n → Fin 3 := fun u => if u = a then δ else if u ∈ S then q.2 u else q.1 u
    refine ⟨(c, g), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_univ, and_true, CG, Finset.mem_filter, true_and]
      intro u v huv
      by_cases hu : u ∈ S
      · by_cases hv : v ∈ S
        · simp only [c, hu, hv, ite_true]
          intro heq
          exact hq1 u v hu hv huv (sub_left_inj.mp heq)
        · by_cases hua : u = a
          · rw [hua] at huv ⊢
            have hca : c a = q.2 a := by simp [c, ha, δ]
            have hcv : c v = q.2 v := by simp [c, hv]
            rw [hca, hcv]
            exact hq2 a v (Or.inr rfl) (Or.inl hv) huv
          · have hno := (hcut u v hu hua hv).1
            rw [huv] at hno; cases hno
      · by_cases hv : v ∈ S
        · by_cases hva : v = a
          · rw [hva] at huv ⊢
            have hcu : c u = q.2 u := by simp [c, hu]
            have hca : c a = q.2 a := by simp [c, ha, δ]
            rw [hcu, hca]
            exact hq2 u a (Or.inl hu) (Or.inr rfl) huv
          · have hno := (hcut v u hv hva hu).2
            rw [huv] at hno; cases hno
        · simp only [c, hu, hv, ite_false]
          exact hq2 u v (Or.inl hu) (Or.inl hv) huv
    · apply Prod.ext <;> funext u
      · dsimp only [fwd]
        by_cases hu : u ∈ S
        · simp only [hu, ite_true, c, g, sub_add_cancel]
        · have hua : u ≠ a := fun h => hu (h ▸ ha)
          simp only [hu, hua, ite_false, g]
      · dsimp only [fwd]
        by_cases hu : u ∈ S
        · by_cases hua : u = a
          · rw [hua]; simp [c, ha, δ]
          · simp [g, hu, hua]
        · simp [c, hu]

lemma main_proof :
∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)) (a : Fin n), a ∈ S →
  (∀ u v, u ∈ S → u ≠ a → v ∉ S → adj u v = false ∧ adj v u = false) →
  (Finset.univ.filter fun c : Fin n → Fin 3 => ∀ u v, adj u v = true → c u ≠ c v).card * 3 ^ n =
  (Finset.univ.filter fun c : Fin n → Fin 3 => ∀ u v, u ∈ S → v ∈ S → adj u v = true → c u ≠ c v).card *
  (Finset.univ.filter fun c : Fin n → Fin 3 =>
      ∀ u v, (u ∉ S ∨ u = a) → (v ∉ S ∨ v = a) → adj u v = true → c u ≠ c v).card := by
  intro n adj S a ha hcut
  exact cut_vertex_card n adj S a ha hcut

end PEqualNP.Outside.L_lib_24951_aux

theorem PEqualNP.Outside.L_lib_24951 :
∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)) (a : Fin n), a ∈ S →
  (∀ u v, u ∈ S → u ≠ a → v ∉ S → adj u v = false ∧ adj v u = false) →
  (Finset.univ.filter fun c : Fin n → Fin 3 => ∀ u v, adj u v = true → c u ≠ c v).card * 3 ^ n =
  (Finset.univ.filter fun c : Fin n → Fin 3 => ∀ u v, u ∈ S → v ∈ S → adj u v = true → c u ≠ c v).card *
  (Finset.univ.filter fun c : Fin n → Fin 3 =>
      ∀ u v, (u ∉ S ∨ u = a) → (v ∉ S ∨ v = a) → adj u v = true → c u ≠ c v).card :=
  PEqualNP.Outside.L_lib_24951_aux.main_proof
