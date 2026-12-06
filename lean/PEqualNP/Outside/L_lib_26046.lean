import PEqualNP.Defs
import Mathlib.Data.List.GetD

theorem PEqualNP.Outside.L_lib_26046 : (∀ (Cl Pd : List (List ℕ)) (N : ℕ),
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
  (∀ d : ℕ, d < Pd.length → ∀ p : ℕ, p < (Pd.getD d []).length → N ≤ (Pd.getD d []).getD p 0 / 2) →
  ((∀ j k : ℕ, lev Cl j → lev Pd k → lev (Cl ++ Pd) (j + k)) ∧
   (∀ k : ℕ, lev (Cl ++ Pd) k → (lev Cl k ∧ lev Pd k)) ∧
   ((bad (Cl ++ Pd)) ↔ (bad Cl ∨ bad Pd)))) := by
  classical
  intro Cl Pd N naeL bad varsL lev hCl hPd
  let shift := fun d : ℕ => Cl.length + d
  have leftRow (d) (hd : d < Cl.length) :=
    List.getD_append Cl Pd [] d hd
  have rightRow (d) : (Cl ++ Pd).getD (shift d) [] = Pd.getD d [] := by
    rw [List.getD_append_right _ _ _ _ (Nat.le_add_right Cl.length d)]
    simp
  have shiftCard (Y : Finset ℕ) : (Y.image shift).card = Y.card :=
    Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
  have leftVars (X : Finset ℕ) (hX : X ⊆ Finset.range Cl.length) :
      varsL (Cl ++ Pd) X = varsL Cl X := by
    apply Finset.biUnion_congr rfl
    intro d hd
    rw [leftRow d (Finset.mem_range.mp (hX hd))]
  have rightVars (Y : Finset ℕ) :
      varsL (Cl ++ Pd) (Y.image shift) = varsL Pd Y := by
    dsimp only [varsL]
    rw [Finset.image_biUnion]
    simp only [rightRow]
  have separated (X Y : Finset ℕ) (hX : X ⊆ Finset.range Cl.length)
      (hY : Y ⊆ Finset.range Pd.length) : Disjoint (varsL Cl X) (varsL Pd Y) := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    simp only [varsL, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at hv hw
    obtain ⟨c, hc, p, hp, rfl⟩ := hv
    obtain ⟨d, hd, q, hq, he⟩ := hw
    have := hCl c (Finset.mem_range.mp (hX hc)) p hp
    have := hPd d (Finset.mem_range.mp (hY hd)) q hq
    omega
  constructor
  · intro j k hj hk S hS
    let X := S.filter (· < Cl.length)
    let Y := (Finset.range Pd.length).filter (fun d => shift d ∈ S)
    have hX : X ⊆ Finset.range Cl.length := fun _ h =>
      Finset.mem_range.mpr (Finset.mem_filter.mp h).2
    have hY : Y ⊆ Finset.range Pd.length := Finset.filter_subset _ _
    have splitS : S = X ∪ Y.image shift := by
      ext c
      simp only [X, Y, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_range]
      constructor
      · intro hc
        by_cases h : c < Cl.length
        · exact Or.inl ⟨hc, h⟩
        · have hb := Finset.mem_range.mp (hS hc)
          rw [List.length_append] at hb
          have he : shift (c - Cl.length) = c := by dsimp [shift]; omega
          exact Or.inr ⟨c - Cl.length, ⟨by omega, by rwa [he]⟩, he⟩
      · rintro (⟨hc, _⟩ | ⟨d, ⟨_, hd⟩, rfl⟩)
        · exact hc
        · exact hd
    have dis : Disjoint X (Y.image shift) := by
      apply Finset.disjoint_left.mpr
      intro c hc hw
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hw
      have := Finset.mem_range.mp (hX hc)
      dsimp [shift] at this
      omega
    have unionVars : varsL (Cl ++ Pd) S = varsL Cl X ∪ varsL Pd Y := by
      rw [splitS, show varsL (Cl ++ Pd) (X ∪ Y.image shift) =
        varsL (Cl ++ Pd) X ∪ varsL (Cl ++ Pd) (Y.image shift) from Finset.union_biUnion,
        leftVars X hX, rightVars]
    rw [unionVars, Finset.card_union_of_disjoint (separated X Y hX hY),
      splitS, Finset.card_union_of_disjoint dis, shiftCard]
    have := hj X hX
    have := hk Y hY
    omega
  constructor
  · intro k hk
    constructor
    · intro X hX
      rw [← leftVars X hX]
      apply hk
      exact hX.trans (Finset.range_mono (by simp))
    · intro Y hY
      rw [← rightVars Y, ← shiftCard Y]
      apply hk
      intro c hc
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
      simpa [shift] using Finset.mem_range.mp (hY hd)
  · have sat : (∃ A, ∀ c, c < (Cl ++ Pd).length → naeL (Cl ++ Pd) A c) ↔
        (∃ A, ∀ c, c < Cl.length → naeL Cl A c) ∧
        (∃ A, ∀ c, c < Pd.length → naeL Pd A c) := by
      constructor
      · rintro ⟨A, hA⟩
        constructor
        · refine ⟨A, fun c hc => ?_⟩
          have h := hA c (by simp; omega)
          simpa only [naeL, leftRow c hc] using h
        · refine ⟨A, fun d hd => ?_⟩
          have h := hA (shift d) (by simpa [shift] using hd)
          simpa only [naeL, rightRow] using h
      · rintro ⟨⟨A, hA⟩, ⟨B, hB⟩⟩
        refine ⟨fun v => if v < N then A v else B v, fun c hc => ?_⟩
        by_cases h : c < Cl.length
        · obtain ⟨p, hp, q, hq, hpq⟩ := hA c h
          dsimp only [naeL]
          rw [leftRow c h]
          refine ⟨p, hp, q, hq, ?_⟩
          simpa only [hCl c h p hp, hCl c h q hq, ite_true] using hpq
        · let d := c - Cl.length
          have he : shift d = c := by dsimp [shift, d]; omega
          have hd : d < Pd.length := by simp only [List.length_append] at hc; dsimp [d]; omega
          obtain ⟨p, hp, q, hq, hpq⟩ := hB d hd
          dsimp only [naeL]
          rw [← he, rightRow]
          refine ⟨p, hp, q, hq, ?_⟩
          simpa only [Nat.not_lt.mpr (hPd d hd p hp), Nat.not_lt.mpr (hPd d hd q hq),
            ite_false] using hpq
    dsimp only [bad]
    rw [sat]
    tauto
