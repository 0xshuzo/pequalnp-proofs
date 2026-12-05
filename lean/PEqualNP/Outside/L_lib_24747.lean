import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24747

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_lib_24747

theorem PEqualNP.Outside.L_lib_24747 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (v : Fin n),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (∀ x y, x ≠ y → adj v x = true → adj v y = true → adj x y = true) →
    3 * (Finset.univ.filter fun c : Fin n → Fin 3 => ∀ x y, adj x y = true → c x ≠ c y).card =
    (3 - (Finset.univ.filter fun y : Fin n => adj v y = true).card) *
      (Finset.univ.filter fun c : Fin n → Fin 3 => ∀ x y, x ≠ v → y ≠ v → adj x y = true → c x ≠ c y).card
  ) := by
  intro n adj v hsym hirr hcl
  set A := (Finset.univ.filter fun c : Fin n → Fin 3 => ∀ x y, adj x y = true → c x ≠ c y) with hA
  set B := (Finset.univ.filter fun c : Fin n → Fin 3 =>
    ∀ x y, x ≠ v → y ≠ v → adj x y = true → c x ≠ c y) with hB
  set N := (Finset.univ.filter fun y : Fin n => adj v y = true) with hN
  set d := N.card with hd

  let f : (Fin n → Fin 3) → (Fin n → Fin 3) := fun c => Function.update c v 0
  set B0 := B.filter (fun c => c v = 0) with hB0
  have hvN : ∀ x, adj v x = true → x ≠ v := by
    intro x hx hxv
    rw [hxv, hirr] at hx
    exact Bool.false_ne_true hx
  have memB : ∀ c, c ∈ B ↔ ∀ x y, x ≠ v → y ≠ v → adj x y = true → c x ≠ c y := by
    intro c; rw [hB, Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have memA : ∀ c, c ∈ A ↔ ∀ x y, adj x y = true → c x ≠ c y := by
    intro c; rw [hA, Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have upd_off : ∀ (g : Fin n → Fin 3) (k : Fin 3) x, x ≠ v → Function.update g v k x = g x :=
    fun g k x hx => Function.update_of_ne hx _ _
  have hfB : ∀ c ∈ B, f c ∈ B0 := by
    intro c hc
    rw [hB0, Finset.mem_filter]
    refine ⟨(memB _).2 fun x y hx hy hxy => ?_, by simp [f]⟩
    simp only [f, upd_off c 0 x hx, upd_off c 0 y hy]
    exact (memB c).1 hc x y hx hy hxy
  have hfA : ∀ c ∈ A, f c ∈ B0 := by
    intro c hc
    apply hfB
    rw [memB]
    intro x y _ _ hxy
    exact (memA c).1 hc x y hxy
  have hinj : ∀ g : Fin n → Fin 3, Function.Injective (fun k : Fin 3 => Function.update g v k) := by
    intro g a b h
    have := congrFun h v
    simpa using this
  have hback : ∀ (c g : Fin n → Fin 3), f c = g → c = Function.update g v (c v) := by
    intro c g hfc
    funext x
    by_cases hx : x = v
    · rw [hx]; simp
    · rw [upd_off g _ x hx, ← hfc]; simp only [f, upd_off c 0 x hx]
  have hfwd : ∀ (g : Fin n → Fin 3) (k : Fin 3), g v = 0 → f (Function.update g v k) = g := by
    intro g k hg0
    simp only [f, Function.update_idem]
    rw [← hg0]
    exact Function.update_eq_self v g

  have fibB : ∀ g ∈ B0, (B.filter fun c => f c = g).card = 3 := by
    intro g hg
    rw [hB0, Finset.mem_filter] at hg
    have h1 : B.filter (fun c => f c = g) = Finset.univ.image (fun k : Fin 3 => Function.update g v k) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, hfc⟩
        exact ⟨c v, (hback c g hfc).symm⟩
      · rintro ⟨k, rfl⟩
        refine ⟨(memB _).2 fun x y hx hy hxy => ?_, hfwd g k hg.2⟩
        rw [upd_off g k x hx, upd_off g k y hy]
        exact (memB g).1 hg.1 x y hx hy hxy
    rw [h1, Finset.card_image_of_injective _ (hinj g)]
    simp

  have fibA : ∀ g ∈ B0, (A.filter fun c => f c = g).card = 3 - d := by
    intro g hg
    rw [hB0, Finset.mem_filter] at hg
    set K := Finset.univ.filter (fun k : Fin 3 => ∀ x, adj v x = true → g x ≠ k) with hK
    have h1 : A.filter (fun c => f c = g) = K.image (fun k : Fin 3 => Function.update g v k) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_image, hK, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hc, hfc⟩
        refine ⟨c v, fun x hx => ?_, (hback c g hfc).symm⟩
        have hxv := hvN x hx
        have hcx : c x = g x := by
          have := congrFun hfc x
          simpa [f, Function.update_of_ne hxv] using this
        have h := (memA c).1 hc v x hx
        rw [hcx] at h
        exact fun e => h e.symm
      · rintro ⟨k, hk, rfl⟩
        refine ⟨(memA _).2 fun x y hxy => ?_, hfwd g k hg.2⟩
        by_cases hx : x = v <;> by_cases hy : y = v
        · rw [hx, hy, hirr] at hxy
          exact absurd hxy Bool.false_ne_true
        · rw [hx] at hxy ⊢
          rw [Function.update_self, upd_off g k y hy]
          exact fun e => hk y hxy e.symm
        · rw [hy] at hxy ⊢
          rw [Function.update_self, upd_off g k x hx]
          exact hk x (by rw [hsym]; exact hxy)
        · rw [upd_off g k x hx, upd_off g k y hy]
          exact (memB g).1 hg.1 x y hx hy hxy
    have h2 : K = Finset.univ \ N.image g := by
      ext k
      simp [hK, hN]
    have h3 : (N.image g).card = d := by
      rw [hd]
      apply Finset.card_image_of_injOn
      intro x hx y hy hxy
      by_contra hne
      simp only [Finset.mem_coe, hN, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact (memB g).1 hg.1 x y (hvN x hx) (hvN y hy) (hcl x y hne hx hy) hxy
    rw [h1, Finset.card_image_of_injective _ (hinj g), h2, Finset.card_sdiff, Finset.inter_univ, h3]
    simp
  have cB : B.card = B0.card * 3 := by
    rw [Finset.card_eq_sum_card_fiberwise hfB, Finset.sum_congr rfl fibB, Finset.sum_const, smul_eq_mul]
  have cA : A.card = B0.card * (3 - d) := by
    rw [Finset.card_eq_sum_card_fiberwise hfA, Finset.sum_congr rfl fibA, Finset.sum_const, smul_eq_mul]
  rw [cA, cB]
  ring
