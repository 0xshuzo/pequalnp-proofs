import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26043 : ∀ (Cl : List (List ℕ)) (C : List ℕ) (N y : ℕ),
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let varsL : List (List ℕ) → Finset ℕ → Finset ℕ := fun F S =>
    S.biUnion (fun c => (Finset.range ((F.getD c []).length)).image (fun p => (F.getD c []).getD p 0 / 2))
  let lev : List (List ℕ) → ℕ → Prop := fun F k =>
    ∀ X : Finset ℕ, X ⊆ Finset.range F.length → X.card ≤ (varsL F X).card + k
  (∀ d : ℕ, d < Cl.length → ∀ p : ℕ, p < (Cl.getD d []).length → (Cl.getD d []).getD p 0 / 2 < N) →
  N ≤ y →
  (∃ p : ℕ, p < C.length ∧ C.getD p 0 / 2 = y) →
  ((∀ k : ℕ, ((lev Cl k) ↔ (lev (Cl ++ [C]) k))) ∧
   ((∃ p : ℕ, p < C.length ∧ ∃ q : ℕ, q < C.length ∧ C.getD p 0 / 2 = y ∧ C.getD q 0 ≠ C.getD p 0) →
      ((bad Cl) ↔ (bad (Cl ++ [C]))))) := by
  intro Cl C N y naeL bad varsL lev hCl hNy hyC
  have hget : ∀ c, c < Cl.length → (Cl ++ [C]).getD c [] = Cl.getD c [] := by
    intro c hc
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hc]
  have hgetm : (Cl ++ [C]).getD Cl.length [] = C := by
    simp [List.getD_eq_getElem?_getD]
  have hvars : ∀ X : Finset ℕ, X ⊆ Finset.range Cl.length → varsL (Cl ++ [C]) X = varsL Cl X := by
    intro X hX
    apply Finset.biUnion_congr rfl
    intro c hc
    rw [hget c (Finset.mem_range.1 (hX hc))]
  have hyno : ∀ X : Finset ℕ, X ⊆ Finset.range Cl.length → y ∉ varsL Cl X := by
    intro X hX hy
    simp only [varsL, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at hy
    obtain ⟨c, hc, p, hp, hpy⟩ := hy
    have := hCl c (Finset.mem_range.1 (hX hc)) p hp
    omega
  have hlen : (Cl ++ [C]).length = Cl.length + 1 := by simp
  refine ⟨fun k => ⟨fun h X hX => ?_, fun h X hX => ?_⟩, fun hpq => ?_⟩
  · by_cases hm : Cl.length ∈ X
    · have hX' : X.erase Cl.length ⊆ Finset.range Cl.length := by
        intro c hc
        have h1 := Finset.ne_of_mem_erase hc
        have h2 := Finset.mem_range.1 (hX (Finset.mem_of_mem_erase hc))
        rw [hlen] at h2
        exact Finset.mem_range.2 (by omega)
      have h1 := h _ hX'
      have hsub : insert y (varsL (Cl ++ [C]) (X.erase Cl.length)) ⊆ varsL (Cl ++ [C]) X := by
        intro v hv
        rcases Finset.mem_insert.1 hv with hv | hv
        · subst hv
          obtain ⟨p, hp, hpy⟩ := hyC
          simp only [varsL, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
          exact ⟨Cl.length, hm, p, by rw [hgetm]; exact hp, by rw [hgetm]; exact hpy⟩
        · exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset _ _) hv
      have hc1 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by rw [hvars _ hX']; exact hyno _ hX'), hvars _ hX'] at hc1
      have hc2 := Finset.card_erase_add_one hm
      omega
    · have hX' : X ⊆ Finset.range Cl.length := by
        intro c hc
        have h2 := Finset.mem_range.1 (hX hc)
        rw [hlen] at h2
        have : c ≠ Cl.length := fun e => hm (e ▸ hc)
        exact Finset.mem_range.2 (by omega)
      rw [hvars _ hX']
      exact h X hX'
  · have hX' : X ⊆ Finset.range (Cl ++ [C]).length := by
      intro c hc
      have := Finset.mem_range.1 (hX hc)
      rw [hlen]; exact Finset.mem_range.2 (by omega)
    have := h X hX'
    rw [hvars _ hX] at this
    exact this
  · simp only [bad]
    apply not_congr
    constructor
    · rintro ⟨A, hA⟩
      obtain ⟨p, hp, q, hq, hpy, hqp⟩ := hpq
      let val : (ℕ → Bool) → ℕ → Bool := fun B l => B (l / 2) != (l % 2 == 1)
      have hcl : ∀ B : ℕ → Bool, (∀ v, v < N → B v = A v) → ∀ c, c < Cl.length → naeL (Cl ++ [C]) B c := by
        intro B hB c hc
        obtain ⟨p', hp', q', hq', hne⟩ := hA c hc
        refine ⟨p', ?_, q', ?_, ?_⟩
        · rw [hget c hc]; exact hp'
        · rw [hget c hc]; exact hq'
        · rw [hget c hc, hB _ (hCl c hc p' hp'), hB _ (hCl c hc q' hq')]
          exact hne
      have hC : ∀ B : ℕ → Bool, val B (C.getD p 0) ≠ val B (C.getD q 0) → naeL (Cl ++ [C]) B Cl.length := by
        intro B hB
        refine ⟨p, ?_, q, ?_, ?_⟩
        · rw [hgetm]; exact hp
        · rw [hgetm]; exact hq
        · rw [hgetm]; exact hB
      by_cases hgood : val A (C.getD p 0) ≠ val A (C.getD q 0)
      · refine ⟨A, fun c hc => ?_⟩
        rw [hlen] at hc
        rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | hc
        · exact hcl A (fun _ _ => rfl) c hc
        · subst hc; exact hC A hgood
      · push Not at hgood
        let B : ℕ → Bool := Function.update A y (!A y)
        have hBA : ∀ v, v ≠ y → B v = A v := fun v hv => Function.update_of_ne hv _ _
        have hBy : B y = !A y := Function.update_self _ _ _
        refine ⟨B, fun c hc => ?_⟩
        rw [hlen] at hc
        rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | hc
        · exact hcl B (fun v hv => hBA v (by omega)) c hc
        · subst hc
          apply hC B
          by_cases hqy : C.getD q 0 / 2 = y
          · have hpar : C.getD p 0 % 2 ≠ C.getD q 0 % 2 := by
              intro e; apply hqp; omega
            simp only [val, hpy, hqy]
            have h1 := Nat.mod_two_eq_zero_or_one (C.getD p 0)
            have h2 := Nat.mod_two_eq_zero_or_one (C.getD q 0)
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all
          · simp only [val] at hgood ⊢
            rw [hpy, hBy, hBA _ hqy]
            rw [hpy] at hgood
            rw [← hgood]
            cases A y <;> cases (C.getD p 0 % 2 == 1) <;> simp
    · rintro ⟨A, hA⟩
      refine ⟨A, fun c hc => ?_⟩
      have hc' : c < (Cl ++ [C]).length := by rw [hlen]; omega
      obtain ⟨p', hp', q', hq', hne⟩ := hA c hc'
      rw [hget c hc] at hp' hq' hne
      exact ⟨p', hp', q', hq', hne⟩
