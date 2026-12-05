import PEqualNP.Defs
import Mathlib

theorem PEqualNP.Outside.L_lib_25359 :
∀ (n k : ℕ) (adj : ℕ → ℕ → Bool) (M : ℕ → Bool),
  (∀ a b, adj a b = adj b a) →
  (∀ x y w, x < n → y < n → w < n → M x = true → M y = true → M w = false → adj x w = adj y w) →
  (∃ d : ℕ → Fin k, ∀ a b, a < n → b < n → M a = true → M b = true → adj a b = true → d a ≠ d b) →
  (∀ j, j < k → ¬ ∃ d : ℕ → Fin j, ∀ a b, a < n → b < n → M a = true → M b = true → adj a b = true → d a ≠ d b) →
  ((∃ c : ℕ → Fin 3, ∀ a b, a < n → b < n → adj a b = true → c a ≠ c b) ↔
    ∃ c : ℕ → Fin 3, (∀ a b, a < n → b < n → M a = false → M b = false → adj a b = true → c a ≠ c b) ∧
      ∃ S : Finset (Fin 3), S.card + k ≤ 3 ∧
        ∀ w x, w < n → x < n → M w = false → M x = true → adj x w = true → c w ∈ S) := by
  intro n k adj M hsym hsame hd hmin
  classical
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun a b ha hb _ _ hab => hc a b ha hb hab, ?_⟩
    let S : Finset (Fin 3) := Finset.univ.filter (fun t => ∃ w x, w < n ∧ x < n ∧ M w = false ∧
      M x = true ∧ adj x w = true ∧ c w = t)
    have hdisj : ∀ y, y < n → M y = true → c y ∉ S := by
      intro y hy hMy hmem
      obtain ⟨_, w, x, hw, hx, hMw, hMx, hxw, hcw⟩ := Finset.mem_filter.1 hmem
      have h1 : adj y w = true := by rw [← hsame x y w hx hy hw hMx hMy hMw]; exact hxw
      exact hc y w hy hw h1 hcw.symm
    have hne : Sᶜ.Nonempty := by
      by_cases hex : ∃ y, y < n ∧ M y = true
      · obtain ⟨y, hy, hMy⟩ := hex
        exact ⟨c y, Finset.mem_compl.2 (hdisj y hy hMy)⟩
      · refine ⟨0, Finset.mem_compl.2 ?_⟩
        intro hmem
        obtain ⟨_, w, x, hw, hx, hMw, hMx, hxw, hcw⟩ := Finset.mem_filter.1 hmem
        exact hex ⟨x, hx, hMx⟩
    have hpos : 0 < Sᶜ.card := Finset.card_pos.2 hne
    have hk : k ≤ Sᶜ.card := by
      by_contra hlt
      push_neg at hlt
      apply hmin _ hlt
      refine ⟨fun a => if h : c a ∈ Sᶜ then Sᶜ.equivFin ⟨c a, h⟩ else ⟨0, hpos⟩, ?_⟩
      intro a b ha hb hMa hMb hab
      have hA : c a ∈ Sᶜ := Finset.mem_compl.2 (hdisj a ha hMa)
      have hB : c b ∈ Sᶜ := Finset.mem_compl.2 (hdisj b hb hMb)
      simp only [dif_pos hA, dif_pos hB]
      intro e
      have e2 := congrArg Subtype.val (Sᶜ.equivFin.injective e)
      exact hc a b ha hb hab e2
    have hcard : Sᶜ.card = 3 - S.card := by rw [Finset.card_compl, Fintype.card_fin]
    have hS : S.card ≤ 3 := by simpa using Finset.card_le_univ S
    refine ⟨S, by omega, fun w x hw hx hMw hMx hxw =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, w, x, hw, hx, hMw, hMx, hxw, rfl⟩⟩
  · rintro ⟨c, hc, S, hSk, hS⟩
    obtain ⟨d, hdd⟩ := hd
    have hcard : Sᶜ.card = 3 - S.card := by rw [Finset.card_compl, Fintype.card_fin]
    have hk : k ≤ Sᶜ.card := by omega
    let f : Fin k → Fin 3 := fun i => (Sᶜ.equivFin.symm (Fin.castLE hk i)).1
    have hfS : ∀ i, f i ∉ S := fun i => Finset.mem_compl.1 (Sᶜ.equivFin.symm (Fin.castLE hk i)).2
    have hfi : Function.Injective f := by
      intro i j e
      exact Fin.castLE_injective hk (Sᶜ.equivFin.symm.injective (Subtype.ext e))
    refine ⟨fun a => if M a = true then f (d a) else c a, ?_⟩
    intro a b ha hb hab
    dsimp only
    cases hMa : M a <;> cases hMb : M b
    · rw [if_neg (by decide), if_neg (by decide)]
      exact hc a b ha hb hMa hMb hab
    · rw [if_neg (by decide), if_pos rfl]
      have hin : c a ∈ S := hS a b ha hb hMa hMb (by rw [hsym]; exact hab)
      intro e
      exact hfS (d b) (e ▸ hin)
    · rw [if_pos rfl, if_neg (by decide)]
      have hin : c b ∈ S := hS b a hb ha hMb hMa hab
      intro e
      exact hfS (d a) (e ▸ hin)
    · rw [if_pos rfl, if_pos rfl]
      intro e
      exact hdd a b ha hb hMa hMb hab (hfi e)
