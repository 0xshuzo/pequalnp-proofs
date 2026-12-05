import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24730

theorem main (n : ℕ) (adj H : Fin n → Fin n → Bool) (p : Fin n → ℕ)
    (sa : ∀ u v, adj u v = adj v u) (la : ∀ u, adj u u = false)
    (sH : ∀ u v, H u v = H v u) (lH : ∀ u, H u u = false) (aH : ∀ u v, adj u v = true → H u v = true)
    (pi : ∀ u v, u ≠ v → p u ≠ p v)
    (peo : ∀ v x y, x ≠ y → H v x = true → H v y = true → p v < p x → p v < p y → H x y = true)
    (tri : ∀ a b c, H a b = true → H b c = true → adj a c = true → adj a b = false → adj b c = false → False)
    (k4 : ¬ ∃ f : Fin 4 → Fin n, ∀ i j, i ≠ j → adj (f i) (f j) = true) :
    ∀ S : Finset (Fin n), ∃ col : Fin n → Fin 3,
      (∀ u ∈ S, ∀ w ∈ S, adj u w = true → col u ≠ col w) ∧
      (∀ u ∈ S, ∀ w ∈ S, H u w = true → adj u w = false → col u = col w) := by
  intro S
  refine Finset.strongInductionOn S ?_
  intro S ih
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 0, by simp, by simp⟩
  obtain ⟨v, hvS, hvmin⟩ := S.exists_min_image p hne
  obtain ⟨col, hc1, hc2⟩ := ih (S.erase v) (Finset.erase_ssubset hvS)
  have hrank : ∀ u ∈ S, u ≠ v → p v < p u :=
    fun u hu huv => lt_of_le_of_ne (hvmin u hu) (pi v u (Ne.symm huv))

  have clique : ∀ x ∈ S, ∀ y ∈ S, x ≠ v → y ≠ v → x ≠ y → H v x = true → H v y = true → H x y = true :=
    fun x hx y hy hxv hyv hxy h1 h2 => peo v x y hxy h1 h2 (hrank x hx hxv) (hrank y hy hyv)
  obtain ⟨c, hcA, hcK⟩ : ∃ c : Fin 3, (∀ u ∈ S.erase v, adj v u = true → col u ≠ c) ∧
      (∀ u ∈ S.erase v, H v u = true → adj v u = false → col u = c) := by
    by_cases hK : ∃ k ∈ S.erase v, H v k = true ∧ adj v k = false
    ·
      obtain ⟨k, hk, hHk, hak⟩ := hK
      have hkS := Finset.mem_of_mem_erase hk
      have hkv := Finset.ne_of_mem_erase hk
      refine ⟨col k, fun u hu hau => ?_, fun u hu hHu hau => ?_⟩
      · have huS := Finset.mem_of_mem_erase hu
        have huv := Finset.ne_of_mem_erase hu
        have huk : u ≠ k := by
          rintro rfl
          rw [hau] at hak
          exact Bool.noConfusion hak
        have hHuk := clique u huS k hkS huv hkv huk (aH v u hau) hHk
        have hauk : adj u k = true := by
          by_contra h
          rw [Bool.not_eq_true] at h
          exact tri v k u hHk (by rw [sH]; exact hHuk) hau hak (by rw [sa]; exact h)
        exact hc1 u hu k hk hauk
      · have huS := Finset.mem_of_mem_erase hu
        have huv := Finset.ne_of_mem_erase hu
        by_cases huk : u = k
        · rw [huk]
        · have hHuk := clique u huS k hkS huv hkv huk hHu hHk
          have hauk : adj u k = false := by
            by_contra h
            rw [Bool.not_eq_false] at h
            exact tri u v k (by rw [sH]; exact hHu) hHk h (by rw [sa]; exact hau) hak
          exact hc2 u hu k hk hHuk hauk
    ·
      obtain ⟨c, hc⟩ : ∃ c : Fin 3, ∀ u ∈ S.erase v, adj v u = true → col u ≠ c := by
        by_contra hno
        push Not at hno
        choose u hu hvu hcu using hno
        have uu : ∀ a b : Fin 3, a ≠ b → adj (u a) (u b) = true := by
          intro a b hab
          have hne : u a ≠ u b := fun h => hab (by rw [← hcu a, ← hcu b, h])
          have hH := clique (u a) (Finset.mem_of_mem_erase (hu a)) (u b) (Finset.mem_of_mem_erase (hu b))
            (Finset.ne_of_mem_erase (hu a)) (Finset.ne_of_mem_erase (hu b)) hne (aH v _ (hvu a))
            (aH v _ (hvu b))
          by_contra h
          rw [Bool.not_eq_true] at h
          exact hab (by rw [← hcu a, ← hcu b]; exact hc2 _ (hu a) _ (hu b) hH h)
        apply k4
        refine ⟨![v, u 0, u 1, u 2], fun i j hij => ?_⟩
        fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
          first | exact hvu _ | (rw [sa]; exact hvu _) | exact uu _ _ (by decide)
      exact ⟨c, hc, fun u hu hHu hau => (hK ⟨u, hu, hHu, hau⟩).elim⟩
  refine ⟨Function.update col v c, fun u hu w hw huw => ?_, fun u hu w hw hHuw hauw => ?_⟩
  · by_cases huv : u = v
    · subst huv
      have hwv : w ≠ u := by
        rintro rfl
        rw [la] at huw
        exact Bool.noConfusion huw
      rw [Function.update_self, Function.update_of_ne hwv]
      exact (hcA w (Finset.mem_erase.2 ⟨hwv, hw⟩) huw).symm
    · by_cases hwv : w = v
      · subst hwv
        rw [Function.update_self, Function.update_of_ne huv]
        exact hcA u (Finset.mem_erase.2 ⟨huv, hu⟩) (by rw [sa]; exact huw)
      · rw [Function.update_of_ne huv, Function.update_of_ne hwv]
        exact hc1 u (Finset.mem_erase.2 ⟨huv, hu⟩) w (Finset.mem_erase.2 ⟨hwv, hw⟩) huw
  · by_cases huv : u = v
    · subst huv
      have hwv : w ≠ u := by
        rintro rfl
        rw [lH] at hHuw
        exact Bool.noConfusion hHuw
      rw [Function.update_self, Function.update_of_ne hwv]
      exact (hcK w (Finset.mem_erase.2 ⟨hwv, hw⟩) hHuw hauw).symm
    · by_cases hwv : w = v
      · subst hwv
        rw [Function.update_self, Function.update_of_ne huv]
        exact hcK u (Finset.mem_erase.2 ⟨huv, hu⟩) (by rw [sH]; exact hHuw) (by rw [sa]; exact hauw)
      · rw [Function.update_of_ne huv, Function.update_of_ne hwv]
        exact hc2 u (Finset.mem_erase.2 ⟨huv, hu⟩) w (Finset.mem_erase.2 ⟨hwv, hw⟩) hHuw hauw

end PEqualNP.Outside.L_lib_24730

theorem PEqualNP.Outside.L_lib_24730 : (
  ∀ (n : ℕ) (adj H : Fin n → Fin n → Bool) (p : Fin n → ℕ),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (∀ u v, H u v = H v u) → (∀ u, H u u = false) → (∀ u v, adj u v = true → H u v = true) →
    (∀ u v, u ≠ v → p u ≠ p v) →
    (∀ v x y, x ≠ y → H v x = true → H v y = true → p v < p x → p v < p y → H x y = true) →
    (∀ a b c, H a b = true → H b c = true → adj a c = true → adj a b = false → adj b c = false → False) →
    (¬ ∃ f : Fin 4 → Fin n, ∀ i j, i ≠ j → adj (f i) (f j) = true) →
    ∃ col : Fin n → Fin 3, (∀ u v, adj u v = true → col u ≠ col v) ∧ (∀ u v, H u v = true → adj u v = false → col u = col v)
  ) := by
  intro n adj H p sa la sH lH aH pi peo tri k4
  obtain ⟨col, h1, h2⟩ := PEqualNP.Outside.L_lib_24730.main n adj H p sa la sH lH aH pi peo tri k4 Finset.univ
  exact ⟨col, fun u v h => h1 u (Finset.mem_univ _) v (Finset.mem_univ _) h,
    fun u v h h' => h2 u (Finset.mem_univ _) v (Finset.mem_univ _) h h'⟩
