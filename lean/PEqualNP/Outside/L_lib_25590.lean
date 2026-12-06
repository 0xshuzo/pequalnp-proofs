import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25590 : (∀ k : ℕ, 1 ≤ k →
  let A : Fin (2 * k + 1) → Fin (2 * k + 1) → Prop := fun u v =>
    (u.val + 1) % (2 * k + 1) = v.val ∨ (v.val + 1) % (2 * k + 1) = u.val
  ∀ S : Finset (Fin (2 * k + 1)),
    (k < S.card → ∃ u ∈ S, ∃ v ∈ S, A u v) ∧
    (S.card = k → (∀ u ∈ S, ∀ v ∈ S, ¬ A u v) → ∀ w, w ∉ S → ∃ u ∈ S, A w u)) := by
  classical
  intro k hk
  let A : Fin (2 * k + 1) → Fin (2 * k + 1) → Prop := fun u v =>
    (u.val + 1) % (2 * k + 1) = v.val ∨
      (v.val + 1) % (2 * k + 1) = u.val
  change ∀ S : Finset (Fin (2 * k + 1)),
    (k < S.card → ∃ u ∈ S, ∃ v ∈ S, A u v) ∧
    (S.card = k → (∀ u ∈ S, ∀ v ∈ S, ¬ A u v) →
      ∀ w, w ∉ S → ∃ u ∈ S, A w u)

  let next : Fin (2 * k + 1) → Fin (2 * k + 1) :=
    fun u => ⟨(u.val + 1) % (2 * k + 1),
      Nat.mod_lt _ (by omega)⟩

  have hnext (u : Fin (2 * k + 1)) :
      (next u).val =
        if u.val + 1 < 2 * k + 1 then u.val + 1 else 0 := by
    by_cases h : u.val + 1 < 2 * k + 1
    · simp [next, h, Nat.mod_eq_of_lt h]
    · have hu := u.isLt
      have he : u.val + 1 = 2 * k + 1 := by omega
      simp [next, he]

  have hinj : Function.Injective next := by
    intro u v huv
    have he : (next u).val = (next v).val :=
      congrArg Fin.val huv
    rw [hnext u, hnext v] at he
    apply Fin.ext
    have hu' := u.isLt
    have hv' := v.isLt
    by_cases hu : u.val + 1 < 2 * k + 1 <;>
      by_cases hv : v.val + 1 < 2 * k + 1 <;>
      simp [hu, hv] at he <;> omega

  have hsym (u v : Fin (2 * k + 1)) :
      A u v → A v u := by
    rintro (h | h)
    · exact Or.inr h
    · exact Or.inl h

  have hloop (u : Fin (2 * k + 1)) : ¬ A u u := by
    have hne : (next u).val ≠ u.val := by
      rw [hnext u]
      have hu := u.isLt
      split <;> omega
    rintro (h | h)
    · exact hne h
    · exact hne h

  have hbound (T : Finset (Fin (2 * k + 1)))
      (hT : ∀ u ∈ T, ∀ v ∈ T, ¬ A u v) :
      T.card ≤ k := by
    have hd : Disjoint T (T.image next) := by
      apply Finset.disjoint_left.mpr
      intro v hv hvi
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hvi
      exact hT u hu (next u) hv (Or.inl rfl)
    have hc : (T ∪ T.image next).card ≤ 2 * k + 1 := by
      simpa using (Finset.card_le_univ (T ∪ T.image next))
    rw [Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective T hinj] at hc
    omega

  intro S
  constructor
  · intro hcard
    by_contra hn
    have hind : ∀ u ∈ S, ∀ v ∈ S, ¬ A u v := by
      intro u hu v hv huv
      exact hn ⟨u, hu, v, hv, huv⟩
    have hb := hbound S hind
    omega
  · intro hcard hind w hw
    by_contra hn
    have hwS : ∀ u ∈ S, ¬ A w u := by
      intro u hu hwu
      exact hn ⟨u, hu, hwu⟩
    have hi : ∀ u ∈ insert w S, ∀ v ∈ insert w S,
        ¬ A u v := by
      intro u hu v hv
      rcases Finset.mem_insert.mp hu with hue | hus
      · rcases Finset.mem_insert.mp hv with hve | hvs
        · rw [hue, hve]
          exact hloop w
        · rw [hue]
          exact hwS v hvs
      · rcases Finset.mem_insert.mp hv with hve | hvs
        · rw [hve]
          intro huw
          exact hwS u hus (hsym u w huw)
        · exact hind u hus v hvs
    have hb := hbound (insert w S) hi
    rw [Finset.card_insert_of_notMem hw] at hb
    omega
