import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26083

theorem getD_map (L : List ℕ) (f : ℕ → ℕ) (p : ℕ) (hp : p < L.length) :
    (L.map f).getD p 0 = f (L.getD p 0) := by
  simp [List.getD_eq_getElem?_getD, hp]

end PEqualNP.Outside.L_lib_26083

theorem PEqualNP.Outside.L_lib_26083 : (
  ∀ (Cl Cp : List (List ℕ)) (g : ℕ → ℕ) (x a b : ℕ),
    let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
      ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
        (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
        (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
    let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
    let cutting : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F g =>
      Cp.length = F.length ∧ ∀ c : ℕ, c < Cp.length → (Cp.getD c []).map (fun l => 2 * g (l / 2) + l % 2) = F.getD c []
    cutting Cp Cl g → a < Cl.length → b < Cl.length →
    (∃ p : ℕ, p < (Cl.getD a []).length ∧ (Cl.getD a []).getD p 0 / 2 = x) →
    (∃ p : ℕ, p < (Cl.getD a []).length ∧ (Cl.getD a []).getD p 0 / 2 ≠ x) →
    (∃ p : ℕ, p < (Cl.getD b []).length ∧ (Cl.getD b []).getD p 0 / 2 = x) →
    (∃ p : ℕ, p < (Cl.getD b []).length ∧ (Cl.getD b []).getD p 0 / 2 ≠ x) →
    (∀ p q : ℕ, p < (Cl.getD a []).length → q < (Cl.getD b []).length →
       (Cl.getD a []).getD p 0 / 2 = x → (Cl.getD b []).getD q 0 / 2 = x →
       (Cp.getD a []).getD p 0 / 2 ≠ (Cp.getD b []).getD q 0 / 2) →
    (∃ A : ℕ → Bool, ∀ c : ℕ, c < Cl.length → c ≠ a → c ≠ b →
       ∃ p : ℕ, p < (Cl.getD c []).length ∧ ∃ q : ℕ, q < (Cl.getD c []).length ∧
         (Cl.getD c []).getD p 0 / 2 ≠ x ∧ (Cl.getD c []).getD q 0 / 2 ≠ x ∧
         (A ((Cl.getD c []).getD p 0 / 2) != ((Cl.getD c []).getD p 0 % 2 == 1)) ≠
         (A ((Cl.getD c []).getD q 0 / 2) != ((Cl.getD c []).getD q 0 % 2 == 1))) →
    ¬ bad Cp
  ) := by
  intro Cl Cp g x a b naeL bad cutting hcut ha hb hxa hya hxb hyb hdist hA
  obtain ⟨hlen, hmap⟩ := hcut
  obtain ⟨pa, hpa, hxa⟩ := hxa
  obtain ⟨pa', hpa', hya⟩ := hya
  obtain ⟨pb, hpb, hxb⟩ := hxb
  obtain ⟨pb', hpb', hyb⟩ := hyb
  obtain ⟨A, hA⟩ := hA

  have key : ∀ c, c < Cl.length → ∀ p, p < (Cl.getD c []).length →
      p < (Cp.getD c []).length ∧
      (Cl.getD c []).getD p 0 / 2 = g ((Cp.getD c []).getD p 0 / 2) ∧
      ((Cl.getD c []).getD p 0 % 2 == 1) = ((Cp.getD c []).getD p 0 % 2 == 1) := by
    intro c hc p hp
    have h := hmap c (hlen ▸ hc)
    rw [← h] at hp ⊢
    rw [List.length_map] at hp
    rw [PEqualNP.Outside.L_lib_26083.getD_map _ _ _ hp]
    refine ⟨hp, by omega, ?_⟩
    congr 1
    omega
  have hdist' := hdist pa pb hpa hpb hxa hxb
  obtain ⟨hpaC, hxaV, _⟩ := key a ha pa hpa
  obtain ⟨hpa'C, hyaV, hyaS⟩ := key a ha pa' hpa'
  obtain ⟨hpbC, hxbV, _⟩ := key b hb pb hpb
  obtain ⟨hpb'C, hybV, hybS⟩ := key b hb pb' hpb'
  set ua := (Cp.getD a []).getD pa 0 / 2 with hua
  set ub := (Cp.getD b []).getD pb 0 / 2 with hub
  set va : Bool := !(A (g ((Cp.getD a []).getD pa' 0 / 2)) != ((Cp.getD a []).getD pa' 0 % 2 == 1))
      != ((Cp.getD a []).getD pa 0 % 2 == 1) with hva
  set vb : Bool := !(A (g ((Cp.getD b []).getD pb' 0 / 2)) != ((Cp.getD b []).getD pb' 0 % 2 == 1))
      != ((Cp.getD b []).getD pb 0 % 2 == 1) with hvb
  let B : ℕ → Bool := fun u => if u = ua then va else if u = ub then vb else A (g u)
  have hB : ∀ u, g u ≠ x → B u = A (g u) := by
    intro u hu
    have h1 : u ≠ ua := by rintro rfl; exact hu (hxaV ▸ hxa)
    have h2 : u ≠ ub := by rintro rfl; exact hu (hxbV ▸ hxb)
    simp [B, h1, h2]
  have hgya : g ((Cp.getD a []).getD pa' 0 / 2) ≠ x := by rw [← hyaV]; exact hya
  have hgyb : g ((Cp.getD b []).getD pb' 0 / 2) ≠ x := by rw [← hybV]; exact hyb
  have hBa : B ua = va := by simp [B]
  have hBb : B ub = vb := by simp [B, Ne.symm hdist']
  intro hbad
  apply hbad
  refine ⟨B, fun c hc => ?_⟩
  have hcl : c < Cl.length := hlen ▸ hc
  by_cases hca : c = a
  · rw [hca]
    refine ⟨pa, hpaC, pa', hpa'C, ?_⟩
    rw [hB _ hgya, hBa, hva]
    cases A (g ((Cp.getD a []).getD pa' 0 / 2)) <;> cases ((Cp.getD a []).getD pa' 0 % 2 == 1) <;>
      cases ((Cp.getD a []).getD pa 0 % 2 == 1) <;> decide
  by_cases hcb : c = b
  · rw [hcb]
    refine ⟨pb, hpbC, pb', hpb'C, ?_⟩
    rw [hB _ hgyb, hBb, hvb]
    cases A (g ((Cp.getD b []).getD pb' 0 / 2)) <;> cases ((Cp.getD b []).getD pb' 0 % 2 == 1) <;>
      cases ((Cp.getD b []).getD pb 0 % 2 == 1) <;> decide
  obtain ⟨p, hp, q, hq, hpx, hqx, hne⟩ := hA c hcl hca hcb
  obtain ⟨hpC, hpV, hpS⟩ := key c hcl p hp
  obtain ⟨hqC, hqV, hqS⟩ := key c hcl q hq
  refine ⟨p, hpC, q, hqC, ?_⟩
  rw [hB _ (hpV ▸ hpx), hB _ (hqV ▸ hqx), ← hpV, ← hqV, ← hpS, ← hqS]
  exact hne
