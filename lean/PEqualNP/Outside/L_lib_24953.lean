import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24953

theorem two_dvd_card_of_inv {α : Type} (s : Finset α) (f : α → α)
    (hs : ∀ x ∈ s, f x ∈ s) (hf : ∀ x ∈ s, f (f x) = x) (hne : ∀ x ∈ s, f x ≠ x) :
    2 ∣ s.card := by
  have h : (∑ _x ∈ s, (1 : ZMod 2)) = 0 :=
    Finset.sum_involution (fun x _ => f x) (fun _ _ => by decide)
      (fun x hx _ => hne x hx) (fun x hx => hs x hx) (fun x hx => hf x hx)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact (ZMod.natCast_eq_zero_iff _ _).1 h

theorem swap_fix (x : Fin 3) (h : Equiv.swap (1 : Fin 3) 2 x = x) : x = 0 := by
  revert x h; decide

theorem swap_zero : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide

end PEqualNP.Outside.L_lib_24953

open PEqualNP.Outside.L_lib_24953 in
theorem PEqualNP.Outside.L_lib_24953 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)) (a : Fin n), a ∈ S →
    (∀ u v, u ∈ S → u ≠ a → v ∉ S → adj u v = false ∧ adj v u = false) →
    (∃ u v, u ∈ S ∧ v ∈ S ∧ adj u v = true) →
    (∃ u v, (u ∉ S ∨ u = a) ∧ (v ∉ S ∨ v = a) ∧ adj u v = true) →
    12 ∣ (Finset.univ.filter fun c : Fin n → Fin 3 => ∀ u v, adj u v = true → c u ≠ c v).card
  ) := by
  intro n adj S a ha hcut hS hT
  obtain ⟨u1, v1, hu1, hv1, he1⟩ := hS
  obtain ⟨u2, v2, hu2, hv2, he2⟩ := hT

  have side : ∀ u v, adj u v = true →
      (u ∈ S ∧ v ∈ S) ∨ ((u ∉ S ∨ u = a) ∧ (v ∉ S ∨ v = a)) := by
    intro u v huv
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · exact Or.inl ⟨hu, hv⟩
    · by_cases hua : u = a
      · exact Or.inr ⟨Or.inr hua, Or.inl hv⟩
      · rw [(hcut u v hu hua hv).1] at huv
        exact absurd huv (by decide)
    · by_cases hva : v = a
      · exact Or.inr ⟨Or.inl hu, Or.inr hva⟩
      · rw [(hcut v u hv hva hu).2] at huv
        exact absurd huv (by decide)
    · exact Or.inr ⟨Or.inl hu, Or.inl hv⟩

  let A := Finset.univ.filter (fun α : Fin n → Fin 3 => (∀ v, v ∉ S → α v = 0) ∧ α a = 0 ∧
      ∀ u v, u ∈ S → v ∈ S → adj u v = true → α u ≠ α v)

  let B := Finset.univ.filter (fun β : Fin n → Fin 3 => (∀ v, v ∈ S → β v = 0) ∧
      ∀ u v, (u ∉ S ∨ u = a) → (v ∉ S ∨ v = a) → adj u v = true → β u ≠ β v)
  have hA : 2 ∣ A.card := by
    refine two_dvd_card_of_inv A (fun α => fun v => Equiv.swap (1 : Fin 3) 2 (α v)) ?_ ?_ ?_
    · intro α hα
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
      obtain ⟨h1, h2, h3⟩ := hα
      refine ⟨fun v hv => by rw [h1 v hv]; exact swap_zero, by rw [h2]; exact swap_zero, ?_⟩
      intro u v hu hv huv h
      exact h3 u v hu hv huv ((Equiv.swap (1 : Fin 3) 2).injective h)
    · intro α _
      funext v
      exact Equiv.swap_apply_self _ _ _
    · intro α hα heq
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hα
      have h0 : ∀ v, α v = 0 := fun v => swap_fix _ (congrFun heq v)
      exact hα.2.2 u1 v1 hu1 hv1 he1 (by rw [h0, h0])
  have hB : 2 ∣ B.card := by
    refine two_dvd_card_of_inv B (fun β => fun v => Equiv.swap (1 : Fin 3) 2 (β v)) ?_ ?_ ?_
    · intro β hβ
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
      obtain ⟨h1, h2⟩ := hβ
      refine ⟨fun v hv => by rw [h1 v hv]; exact swap_zero, ?_⟩
      intro u v hu hv huv h
      exact h2 u v hu hv huv ((Equiv.swap (1 : Fin 3) 2).injective h)
    · intro β _
      funext v
      exact Equiv.swap_apply_self _ _ _
    · intro β hβ heq
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hβ
      have h0 : ∀ v, β v = 0 := fun v => swap_fix _ (congrFun heq v)
      exact hβ.2 u2 v2 hu2 hv2 he2 (by rw [h0, h0])

  have key : ((Finset.univ : Finset (Fin 3)) ×ˢ (A ×ˢ B)).card =
      (Finset.univ.filter fun c : Fin n → Fin 3 => ∀ u v, adj u v = true → c u ≠ c v).card := by
    refine Finset.card_nbij'
      (fun p => fun v => Equiv.swap (0 : Fin 3) p.1 (if v ∈ S then p.2.1 v else p.2.2 v))
      (fun c => (c a, fun v => if v ∈ S then Equiv.swap (0 : Fin 3) (c a) (c v) else 0,
        fun v => if v ∈ S then 0 else Equiv.swap (0 : Fin 3) (c a) (c v))) ?_ ?_ ?_ ?_
    · rintro ⟨k, α, β⟩ hp
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, A, B, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.coe_univ, Set.mem_univ] at hp
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      obtain ⟨⟨hα1, hα2, hα3⟩, ⟨hβ1, hβ2⟩⟩ := hp
      intro u v huv h
      have h' := (Equiv.swap (0 : Fin 3) k).injective h
      rcases side u v huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [ite_eq_left hu, ite_eq_left hv] at h'
        exact hα3 u v hu hv huv h'
      · have hγ : ∀ w, (w ∉ S ∨ w = a) → (if w ∈ S then α w else β w) = β w := by
          intro w hw
          by_cases hwS : w ∈ S
          · rcases hw with hw | hw
            · exact absurd hwS hw
            · subst hw
              rw [ite_eq_left hwS, hα2, hβ1 _ ha]
          · rw [ite_eq_right hwS]
        rw [hγ u hu, hγ v hv] at h'
        exact hβ2 u v hu hv huv h'
    · intro c hc
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, A, B, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.coe_univ, Set.mem_univ]
      refine ⟨⟨fun v hv => ite_eq_right hv, by rw [ite_eq_left ha, Equiv.swap_apply_right], ?_⟩,
        ⟨fun v hv => ite_eq_left hv, ?_⟩⟩
      · intro u v hu hv huv h
        rw [ite_eq_left hu, ite_eq_left hv] at h
        exact hc u v huv ((Equiv.swap (0 : Fin 3) (c a)).injective h)
      · have hγ : ∀ w, (w ∉ S ∨ w = a) →
            (if w ∈ S then (0 : Fin 3) else Equiv.swap (0 : Fin 3) (c a) (c w)) =
              Equiv.swap (0 : Fin 3) (c a) (c w) := by
          intro w hw
          by_cases hwS : w ∈ S
          · rcases hw with hw | hw
            · exact absurd hwS hw
            · subst hw
              rw [ite_eq_left hwS, Equiv.swap_apply_right]
          · rw [ite_eq_right hwS]
        intro u v hu hv huv h
        rw [hγ u hu, hγ v hv] at h
        exact hc u v huv ((Equiv.swap (0 : Fin 3) (c a)).injective h)
    · rintro ⟨k, α, β⟩ hp
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, A, B, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.coe_univ, Set.mem_univ] at hp
      obtain ⟨⟨hα1, hα2, _⟩, ⟨hβ1, _⟩⟩ := hp
      have hk : Equiv.swap (0 : Fin 3) k (if a ∈ S then α a else β a) = k := by
        rw [ite_eq_left ha, hα2, Equiv.swap_apply_left]
      dsimp only
      rw [hk]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · funext v
        by_cases hv : v ∈ S
        · simp only [ite_eq_left hv, Equiv.swap_apply_self]
        · simp only [ite_eq_right hv, hα1 v hv]
      · funext v
        by_cases hv : v ∈ S
        · simp only [ite_eq_left hv, hβ1 v hv]
        · simp only [ite_eq_right hv, Equiv.swap_apply_self]
    · intro c _
      funext v
      dsimp only
      by_cases hv : v ∈ S
      · simp only [ite_eq_left hv, Equiv.swap_apply_self]
      · simp only [ite_eq_right hv, Equiv.swap_apply_self]
  rw [← key, Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  obtain ⟨x, hx⟩ := hA
  obtain ⟨y, hy⟩ := hB
  rw [hx, hy]
  exact ⟨x * y, by ring⟩
