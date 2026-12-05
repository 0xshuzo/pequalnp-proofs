import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25458 :
∀ (n m : ℕ) (c : ℕ → Fin 3),
  (∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true → c u ≠ c v) →
  (∀ c' : ℕ → Fin 3,
      (∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true → c' u ≠ c' v) →
      ∃ π : Equiv.Perm (Fin 3), ∀ v : ℕ, v < n → c' v = π (c v)) →
  ∀ (P : ℕ → Prop) (rk : ℕ → ℕ),
    (∀ v : ℕ, v < n → P v →
      ∃ x y : ℕ, ∀ w : ℕ, w < n → PEqualNP.UniformTemplate.adj m v w = true → (¬ P w ∨ rk v ≤ rk w) → (w = x ∨ w = y)) →
    ∀ c' : ℕ → Fin 3,
      (∀ a b : ℕ, a < n → b < n → ¬ P a → ¬ P b → PEqualNP.UniformTemplate.adj m a b = true → c' a ≠ c' b) →
      ∃ π : Equiv.Perm (Fin 3), ∀ w : ℕ, w < n → ¬ P w → c' w = π (c w) := by
  classical
  intro n m c hc uniq P rk peel d hd
  have symmAdj (v w : ℕ) : PEqualNP.UniformTemplate.adj m v w =
      PEqualNP.UniformTemplate.adj m w v := by
    simp only [PEqualNP.UniformTemplate.adj, PEqualNP.UniformTemplate.pairIdx]
    rw [min_comm v w, max_comm v w, bne_comm]
  have extn (S : Finset ℕ) (hs : ∀ x ∈ S, x < n) :
      ∃ f : ℕ → Fin 3, (∀ x ∈ S, ¬ P x → f x = d x) ∧
        ∀ a ∈ S, ∀ b ∈ S, PEqualNP.UniformTemplate.adj m a b = true → f a ≠ f b := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases h : (S.filter P).Nonempty
      · obtain ⟨v, hv, hmin⟩ := (S.filter P).exists_min_image rk h
        obtain ⟨hvs, hp⟩ := Finset.mem_filter.mp hv
        obtain ⟨x,y,hxy⟩ := peel v (hs v hvs) hp
        obtain ⟨f,hf,hproper⟩ := ih (S.erase v) (Finset.erase_ssubset hvs)
          (fun a ha => hs a (Finset.mem_of_mem_erase ha))
        have spare (i j : Fin 3) : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
          fin_cases i <;> fin_cases j <;> decide
        obtain ⟨k,hkx,hky⟩ := spare (f x) (f y)
        have diff (w : ℕ) (hw : w ∈ S) (he : PEqualNP.UniformTemplate.adj m v w = true) :
            k ≠ f w := by
          have hr : ¬ P w ∨ rk v ≤ rk w := by
            by_cases hw' : P w
            · exact Or.inr (hmin w (Finset.mem_filter.mpr ⟨hw,hw'⟩))
            · exact Or.inl hw'
          rcases hxy w (hs w hw) he hr with rfl | rfl
          · exact hkx
          · exact hky
        refine ⟨fun a => if a = v then k else f a, ?_, ?_⟩
        · intro a ha hpa
          have hav : a ≠ v := fun e => hpa (e ▸ hp)
          simpa [hav] using hf a (Finset.mem_erase.mpr ⟨hav,ha⟩) hpa
        · intro a ha b hb he
          by_cases hav : a = v <;> by_cases hbv : b = v
          · subst a; subst b; simp [PEqualNP.UniformTemplate.adj] at he
          · subst a; simpa [hbv] using diff b hb he
          · subst b; rw [symmAdj] at he; simpa [hav] using (diff a ha he).symm
          · simpa [hav,hbv] using hproper a (Finset.mem_erase.mpr ⟨hav,ha⟩)
              b (Finset.mem_erase.mpr ⟨hbv,hb⟩) he
      · have hn (a : ℕ) (ha : a ∈ S) : ¬ P a :=
          fun hp => h ⟨a, Finset.mem_filter.mpr ⟨ha,hp⟩⟩
        exact ⟨d, fun _ _ _ => rfl, fun a ha b hb => hd a b (hs a ha) (hs b hb) (hn a ha) (hn b hb)⟩
  obtain ⟨f,hf,hprop⟩ := extn (Finset.range n) (fun _ hx => Finset.mem_range.mp hx)
  obtain ⟨π,hπ⟩ := uniq f (fun a b ha hb => hprop a (Finset.mem_range.mpr ha) b (Finset.mem_range.mpr hb))
  exact ⟨π,fun w hw hp => (hf w (Finset.mem_range.mpr hw) hp).symm.trans (hπ w hw)⟩
