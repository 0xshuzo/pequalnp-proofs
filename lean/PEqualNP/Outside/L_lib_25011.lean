import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25011

theorem L_lib_25011_col (n : ℕ) (G H : Fin n → Fin n → Bool) (p : Fin n → ℕ)
    (hHs : ∀ u v, H u v = H v u) (hHi : ∀ u, H u u = false)
    (hGs : ∀ u v, G u v = G v u) (hGH : ∀ u v, G u v = true → H u v = true)
    (hp : ∀ u v, u ≠ v → p u ≠ p v)
    (hpeo : ∀ v x y, x ≠ y → H v x = true → H v y = true → p v < p x → p v < p y → H x y = true)
    (hK4 : ¬ ∃ a x y z : Fin n, G a x = true ∧ G a y = true ∧ G a z = true ∧
        G x y = true ∧ G x z = true ∧ G y z = true)
    (hT : ¬ ∃ a b c : Fin n, G a c = true ∧ G a b = false ∧ G b c = false ∧
        H a b = true ∧ H b c = true) :
    ∃ col : Fin n → Fin 3, ∀ u v, G u v = true → col u ≠ col v := by
  classical
  have key : ∀ s : Finset (Fin n), ∃ col : Fin n → Fin 3, ∀ u ∈ s, ∀ v ∈ s, H u v = true →
      (G u v = true → col u ≠ col v) ∧ (G u v = false → col u = col v) := by
    intro s
    induction s using Finset.induction_on_max_value (fun x => OrderDual.toDual (p x)) with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | insert a s has hmin ih =>
      obtain ⟨col, hcol⟩ := ih
      have hlt : ∀ x ∈ s, p a < p x := by
        intro x hx
        have h1 : p a ≤ p x := hmin x hx
        have h2 : p a ≠ p x := hp a x (fun h => has (h ▸ hx))
        omega

      have hcl : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → H a x = true → H a y = true → H x y = true :=
        fun x hx y hy hxy h1 h2 => hpeo a x y hxy h1 h2 (hlt x hx) (hlt y hy)

      have hex : ∃ c : Fin 3, ∀ u ∈ s, H a u = true →
          (G a u = true → col u ≠ c) ∧ (G a u = false → col u = c) := by
        by_cases hw : ∃ w ∈ s, H a w = true ∧ G a w = false
        · obtain ⟨w, hws, hHw, hGw⟩ := hw
          refine ⟨col w, fun u hu hHu => ⟨fun hGu heq => ?_, fun hGu => ?_⟩⟩
          · have huw : u ≠ w := by rintro rfl; simp [hGu] at hGw
            have hHuw := hcl u hu w hws huw hHu hHw
            have hGuw : G u w = false := by
              by_contra hc
              simp only [Bool.not_eq_false] at hc
              exact (hcol u hu w hws hHuw).1 hc heq
            exact hT ⟨a, w, u, hGu, hGw, by rw [hGs]; exact hGuw, hHw, by rw [hHs]; exact hHuw⟩
          · by_cases huw : u = w
            · rw [huw]
            have hHuw := hcl u hu w hws huw hHu hHw
            cases hGuw : G u w
            · exact (hcol u hu w hws hHuw).2 hGuw
            · exact absurd ⟨u, a, w, hGuw, by rw [hGs]; exact hGu, hGw, by rw [hHs]; exact hHu, hHw⟩ hT
        · have hw' : ∀ u ∈ s, H a u = true → G a u = true := by
            intro u hu hHu
            cases h : G a u
            · exact absurd ⟨u, hu, hHu, h⟩ hw
            · rfl
          by_contra hno
          have hall : ∀ c : Fin 3, ∃ u ∈ s, H a u = true ∧ G a u = true ∧ col u = c := by
            intro c
            by_contra hnc
            apply hno
            refine ⟨c, fun u hu hHu => ⟨fun _ hcu => hnc ⟨u, hu, hHu, hw' u hu hHu, hcu⟩,
              fun h => by simp [hw' u hu hHu] at h⟩⟩
          obtain ⟨x, hx, hHx, hGx, hcx⟩ := hall 0
          obtain ⟨y, hy, hHy, hGy, hcy⟩ := hall 1
          obtain ⟨z, hz, hHz, hGz, hcz⟩ := hall 2
          have hGpair : ∀ u ∈ s, ∀ v ∈ s, H a u = true → H a v = true → col u ≠ col v →
              G u v = true := by
            intro u hu v hv hHu hHv hne
            have huv : u ≠ v := by rintro rfl; exact hne rfl
            have hH := hcl u hu v hv huv hHu hHv
            cases h : G u v
            · exact absurd ((hcol u hu v hv hH).2 h) hne
            · rfl
          exact hK4 ⟨a, x, y, z, hGx, hGy, hGz,
            hGpair x hx y hy hHx hHy (by rw [hcx, hcy]; decide),
            hGpair x hx z hz hHx hHz (by rw [hcx, hcz]; decide),
            hGpair y hy z hz hHy hHz (by rw [hcy, hcz]; decide)⟩
      obtain ⟨c, hc⟩ := hex
      refine ⟨Function.update col a c, ?_⟩
      have hupd : ∀ u ∈ s, Function.update col a c u = col u := by
        intro u hu
        rw [Function.update_of_ne (by rintro rfl; exact has hu)]
      intro u hu v hv hH
      rw [Finset.mem_insert] at hu hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · simp [hHi] at hH
      · rw [Function.update_self, hupd v hv]
        obtain ⟨h1, h2⟩ := hc v hv hH
        exact ⟨fun h => (h1 h).symm, fun h => (h2 h).symm⟩
      · rw [Function.update_self, hupd u hu]
        rw [hHs] at hH
        rw [hGs]
        exact hc u hu hH
      · rw [hupd u hu, hupd v hv]
        exact hcol u hu v hv hH
  obtain ⟨col, hcol⟩ := key Finset.univ
  exact ⟨col, fun u v h => (hcol u (Finset.mem_univ _) v (Finset.mem_univ _) (hGH u v h)).1 h⟩

end PEqualNP.Outside.L_lib_25011

theorem PEqualNP.Outside.L_lib_25011 : (
  ∀ (n : ℕ) (adj H : Fin n → Fin n → Bool) (p : Fin n → ℕ),
    (∀ u w, adj u w = adj w u) → (∀ u, adj u u = false) →
    (∀ u w, H u w = H w u) → (∀ u, H u u = false) → (∀ u w, adj u w = true → H u w = true) →
    (∀ u v, u ≠ v → p u ≠ p v) →
    (∀ v x y, x ≠ y → H v x = true → H v y = true → p v < p x → p v < p y → H x y = true) →
    (∀ a b c, H a b = true → H b c = true → H a c = true → adj a b = false → adj b c = false → False) →
    ((∃ col : Fin n → Fin 3, ∀ u v, adj u v = true → col u ≠ col v) ↔
     ¬ ∃ f : Fin 4 → Fin n, ∀ i j, i ≠ j → adj (f i) (f j) = true)
  ) := by
  intro n adj H p hGs hGi hHs hHi hGH hp hpeo hT
  constructor
  · rintro ⟨col, hcol⟩ ⟨f, hf⟩
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (col ∘ f) (by simp)
    exact hcol (f i) (f j) (hf i j hij) heq
  · intro hno
    apply PEqualNP.Outside.L_lib_25011.L_lib_25011_col n adj H p hHs hHi hGs hGH hp hpeo
    · rintro ⟨a, x, y, z, hax, hay, haz, hxy, hxz, hyz⟩
      apply hno
      refine ⟨![a, x, y, z], ?_⟩
      intro i j hij
      have hxa : adj x a = true := by rw [hGs]; exact hax
      have hya : adj y a = true := by rw [hGs]; exact hay
      have hza : adj z a = true := by rw [hGs]; exact haz
      have hyx : adj y x = true := by rw [hGs]; exact hxy
      have hzx : adj z x = true := by rw [hGs]; exact hxz
      have hzy : adj z y = true := by rw [hGs]; exact hyz
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption
    · rintro ⟨a, b, c, hac, hab, hbc, hHab, hHbc⟩
      exact hT a b c hHab hHbc (hGH a c hac) hab hbc
