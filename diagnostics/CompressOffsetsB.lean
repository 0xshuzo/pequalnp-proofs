import Mathlib

namespace PEqualNP.Outside.L_pcx_613_aux

private lemma compressNatOffsets (n : ℕ) : ∀ S : Finset ℕ, S.card = n →
    ∃ F : ℕ → ℕ, F 0 = 0 ∧ (∀ a b, a ≤ b → F a ≤ F b ∧ F b + a ≤ F a + b) ∧
      (∀ a, F a ≤ 2 * n) ∧ ∀ a ∈ S, F a % 3 = a % 3 := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard
    by_cases hn : S.Nonempty
    · let t := S.max' hn
      have ht : t ∈ S := S.max'_mem hn
      let U := S.erase t
      have hc : U.card = S.card - 1 := Finset.card_erase_of_mem ht
      have hpos : 0 < S.card := Finset.card_pos.mpr hn
      obtain ⟨f, f0, fstep, fbound, fmod⟩ := ih U.card (by omega) U rfl
      let T := insert 0 U
      have hT : T.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
      let p := T.max' hT
      have hp : p ∈ T := T.max'_mem hT
      have hp' : p = 0 ∨ p ∈ U := Finset.mem_insert.mp hp
      have hpt : p ≤ t := by
        rcases hp' with hz | hm
        · omega
        · exact S.le_max' p (Finset.mem_of_mem_erase hm)
      have hpmod : f p % 3 = p % 3 := by
        rcases hp' with hz | hm
        · simp [hz, f0]
        · exact fmod p hm
      let r := (t - p) % 3
      have hr : r ≤ 2 := by dsimp [r]; omega
      have hrt : r ≤ t - p := Nat.mod_le _ _
      let G := fun z : ℕ => f (min z p) + min (z-p) r
      refine ⟨G, by simp [G, f0], ?_, ?_, ?_⟩
      · intro a b hab
        obtain ⟨h₁, h₂⟩ := fstep (min a p) (min b p) (min_le_min_right p hab)
        dsimp only [G]
        constructor <;> omega
      · intro a
        have hu := fbound (min a p)
        dsimp only [G]
        omega
      · intro a ha
        by_cases hat : a = t
        · subst a
          simp only [G, min_eq_right hpt, min_eq_right hrt]
          dsimp only [r]
          omega
        · have hau : a ∈ U := Finset.mem_erase.mpr ⟨hat, ha⟩
          have hap : a ≤ p := T.le_max' a (Finset.mem_insert_of_mem hau)
          simpa [G, min_eq_left hap, Nat.sub_eq_zero_of_le hap] using fmod a hau
    · refine ⟨fun _ => 0, rfl, ?_, by simp, ?_⟩
      · intro a b hab
        simp [hab]
      · intro a ha
        exact (hn ⟨a, ha⟩).elim

lemma compressTerminalOffsets {k : ℕ} (x : Fin k → ℤ) :
    ∃ F : ℤ → ℤ, F 0 = 0 ∧ Monotone F ∧
      (∀ a b : ℤ, a ≤ b → F b - F a ≤ b - a) ∧
      (∀ z, |F z| ≤ (2 * k : ℕ)) ∧ ∀ i, F (x i) % 3 = x i % 3 := by
  classical
  let half := fun (v : Fin k → ℤ) => (Finset.univ.image (fun i => (v i).toNat))
  have cardBound (v : Fin k → ℤ) : (half v).card ≤ k := by
    calc
      (half v).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := by simp
  let y := fun i => -x i
  obtain ⟨f, f0, fs, fb, fm⟩ := compressNatOffsets _ (half x) rfl
  obtain ⟨g, g0, gs, gb, gm⟩ := compressNatOffsets _ (half y) rfl
  let F := fun z : ℤ => if 0 ≤ z then (f z.toNat : ℤ) else -(g (-z).toNat : ℤ)
  have step (a b : ℤ) (h : a ≤ b) : F a ≤ F b ∧ F b - F a ≤ b - a := by
    by_cases ha : 0 ≤ a
    · have hb : 0 ≤ b := by omega
      obtain ⟨h₁,h₂⟩ := fs a.toNat b.toNat (by omega)
      simp only [F, if_pos ha, if_pos hb]
      constructor <;> omega
    · by_cases hb : 0 ≤ b
      · obtain ⟨_, h₁⟩ := fs 0 b.toNat (Nat.zero_le _)
        obtain ⟨_, h₂⟩ := gs 0 (-a).toNat (Nat.zero_le _)
        simp only [F, if_neg ha, if_pos hb]
        constructor <;> omega
      · obtain ⟨h₁,h₂⟩ := gs (-b).toNat (-a).toNat (by omega)
        simp only [F, if_neg ha, if_neg hb]
        constructor <;> omega
  refine ⟨F, by simp [F, f0], fun a b h => (step a b h).1,
    fun a b h => (step a b h).2, ?_, ?_⟩
  · intro z
    have h₁ := fb z.toNat
    have h₂ := gb (-z).toNat
    have h₃ := cardBound x
    have h₄ := cardBound y
    rw [abs_le]
    dsimp only [F]
    split_ifs <;> constructor <;> omega
  · intro i
    have hm₁ := fm (x i).toNat (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hm₂ := gm (y i).toNat (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    dsimp only [y] at hm₂
    dsimp only [F]
    split_ifs <;> omega

end PEqualNP.Outside.L_pcx_613_aux
