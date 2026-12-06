import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26049 : ∀ (Cl : List (List ℕ)) (n : ℕ),
  let m : ℕ := Cl.length
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let nae : (ℕ → Bool) → ℕ → Prop := fun A c =>
    ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
      (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))
  0 < n →
  (∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → lit c p / 2 < n) →
  (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < m → nae A c) →
  (∀ c : ℕ, c < m → ∃ A : ℕ → Bool, ∀ d : ℕ, d < m → d ≠ c → nae A d) →
  m ≤ 2 ^ (n - 1) := by
  intro Cl n m len lit nae hn hvar hunsat hmin
  have hcongr : ∀ A B : ℕ → Bool, (∀ v, v < n → A v = B v) → ∀ d, d < m →
      (nae A d ↔ nae B d) := by
    intro A B hAB d hd
    simp only [nae]
    constructor
    · rintro ⟨p, hp, q, hq, h⟩
      exact ⟨p, hp, q, hq, by rwa [← hAB _ (hvar d hd p hp), ← hAB _ (hvar d hd q hq)]⟩
    · rintro ⟨p, hp, q, hq, h⟩
      exact ⟨p, hp, q, hq, by rwa [hAB _ (hvar d hd p hp), hAB _ (hvar d hd q hq)]⟩
  have hxor : ∀ (A : ℕ → Bool) (b : Bool) (d : ℕ), nae (fun v => xor b (A v)) d ↔ nae A d := by
    intro A b d
    have key : ∀ x y s t : Bool,
        ((xor b x != s) ≠ (xor b y != t)) ↔ ((x != s) ≠ (y != t)) := by
      revert b; decide
    exact exists_congr fun p => and_congr_right fun _ => exists_congr fun q =>
      and_congr_right fun _ => key _ _ _ _
  have hA : ∀ c : Fin m, ∃ A : ℕ → Bool, (∀ d, d < m → d ≠ c.1 → nae A d) ∧ ¬ nae A c.1 := by
    intro c
    obtain ⟨A, hA⟩ := hmin c.1 c.2
    refine ⟨A, hA, fun hc => hunsat ⟨A, fun d hd => ?_⟩⟩
    by_cases h : d = c.1
    · subst h; exact hc
    · exact hA d hd h
  choose A hAo hAc using hA
  let g : Fin m × Bool → (Fin n → Bool) := fun cb i => xor cb.2 (A cb.1 i.1)
  have hinj : Function.Injective g := by
    rintro ⟨c, b⟩ ⟨c', b'⟩ h
    have hpt : ∀ v, v < n → xor b (A c v) = xor b' (A c' v) := fun v hv => congrFun h ⟨v, hv⟩
    have hcc : c = c' := by
      by_contra hne
      have h1 : ¬ nae (fun v => xor b (A c v)) c.1 := by rw [hxor]; exact hAc c
      have h2 : nae (fun v => xor b' (A c' v)) c.1 := by
        rw [hxor]; exact hAo c' c.1 c.2 (fun h => hne (Fin.ext h))
      exact h1 ((hcongr _ _ hpt c.1 c.2).2 h2)
    subst hcc
    have h0 := hpt 0 hn
    obtain rfl : b = b' := by revert h0; cases b <;> cases b' <;> simp
    rfl
  have hcard := Fintype.card_le_of_injective g hinj
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fun] at hcard
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ] at hcard ⊢
  omega
