import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25747_aux

def tick (a : ℤ) (b : Bool) : Bool := (a.natAbs % 2 == 1) && b
def signed (a : ℤ) (b : Bool) : ℤ := a*(if b=true then -1 else 1)

theorem one_term (a : ℤ) (b : Bool) :
    (signed a b-a+2*(tick a b).toNat)%4=0 := by
  have hr : a.natAbs % 2 < 2 := Nat.mod_lt _ (by decide)
  cases b
  · simp [signed,tick]
  · have he : (a.natAbs % 2 == 1).toNat = a.natAbs % 2 := by
      by_cases hp : a.natAbs % 2=1
      · simp [hp]
      · rw [show a.natAbs % 2=0 by omega]
        rfl
    simp only [signed,tick,Bool.and_true,if_pos rfl,ite_true]
    rw [he]
    rcases Int.natAbs_eq a with h|h <;> omega

theorem row_mod {I : Type} (jobs : List I) (f : I → ℤ) (b : I → Bool) :
    ((jobs.map (fun i => signed (f i) (b i))).sum-(jobs.map f).sum+
      2*((jobs.filter (fun i => tick (f i) (b i))).length:ℤ)) % 4=0 := by
  induction jobs with
  | nil => simp
  | cons i l ih =>
    have hm := one_term (f i) (b i)
    cases ht : tick (f i) (b i) <;> simp [ht] at hm ⊢ <;> omega

theorem even_correction (a : ℤ) (c : ℕ) (ha : a.natAbs % 2=0)
    (hc : c % 2 = if a.natAbs % 4=2 then 1 else 0) : (a-2*(c:ℤ)) % 4=0 := by
  rcases Int.natAbs_eq a with hs|hs <;> by_cases he : a.natAbs % 4=2 <;>
    simp only [he,if_true,if_false] at hc <;> omega

theorem row_ok {I : Type} (jobs : List I) (f : I → ℤ) (b : I → Bool)
    (he : (jobs.map f).sum.natAbs % 2=0)
    (hc : (jobs.filter (fun i => tick (f i) (b i))).length % 2 =
      if (jobs.map f).sum.natAbs % 4=2 then 1 else 0) :
    ((jobs.map (fun i => signed (f i) (b i))).sum) % 4=0 := by
  have h₀ := row_mod jobs f b
  have h₁ := even_correction _ _ he hc
  omega

theorem toggles : ∀ (a b c d : Bool), (c != d)≠(a != b) →
    (a=b → c≠d) ∧ (a≠b → c=d) := by decide +kernel

end PEqualNP.Outside.L_lib_25747_aux

theorem PEqualNP.Outside.L_lib_25747 :
    ∀ (R C : ℕ) (X : List (List ℕ)) (RW : List (List (List ℕ))) (OC : List ℕ) (B : List ℕ),
  let D : ℕ → ℕ → ℕ := fun i j => (X.getD i []).getD j 0
  let rw : ℕ → ℕ → ℕ → ℕ := fun i j x => ((RW.getD i []).getD j []).getD x 0
  let rn : ℕ → ℕ → ℕ := fun i j => (((RW.getD i []).getD j []).length - 1) / 2
  let rk : ℕ → ℕ → ℕ → ℕ := fun i j t => rw i j (2 * t + 1)
  let rc : ℕ → ℕ → ℕ → ℤ := fun i j t => (rw i j (2 * t + 2) : ℤ) - 4
  let sm : ℕ → ℕ → ℤ := fun i j => ((List.range (rn i j)).map (fun t => rc i j t)).sum
  let ok : (ℕ → Bool) → Prop := fun s =>
    ∀ i : ℕ, i < R → ∀ j : ℕ, j < C → i + 1 < R → j + 1 < C → D i j = 0 →
      ((List.range (rn i j)).map (fun t => rc i j t * (if s (rk i j t) = true then -1 else 1))).sum % 4 = 0
  (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → i + 1 < R → j + 1 < C → D i j = 0 →
     (sm i j).natAbs % 2 = 0 ∧
     (∀ b : ℕ, b < B.length →
        ((List.range (rn i j)).filter (fun t => ((rc i j t).natAbs % 2 == 1) && (B.getD b 0).testBit (rk i j t))).length % 2
          = (if (sm i j).natAbs % 4 = 2 then 1 else 0))) →
  0 < B.length →
  (∀ x : ℕ, x < OC.length → ∀ y : ℕ, y < x → OC.getD x 0 ≠ OC.getD y 0 →
     ∃ b : ℕ, b < B.length ∧
       ((B.getD b 0).testBit (OC.getD x 0) != (B.getD b 0).testBit (OC.getD y 0)) ≠ ((B.getD 0 0).testBit (OC.getD x 0) != (B.getD 0 0).testBit (OC.getD y 0))) →
  (∃ s : ℕ → Bool, ok s) ∧
  (∀ x : ℕ, x < OC.length → ∀ y : ℕ, y < x → OC.getD x 0 ≠ OC.getD y 0 →
     (∃ s : ℕ → Bool, ok s ∧ s (OC.getD x 0) = s (OC.getD y 0)) ∧ (∃ s : ℕ → Bool, ok s ∧ s (OC.getD x 0) ≠ s (OC.getD y 0))) := by
  intro R C X RW OC B D raw rn rk rc sm ok hrow hb hsep
  let bits (i : ℕ) (j : ℕ) := (B.getD i 0).testBit j
  have good (b : ℕ) (hB : b < B.length) : ok (bits b) := by
    intro i hi j hj hi' hj' he
    obtain ⟨h₀,h₁⟩ := hrow i hi j hj hi' hj' he
    exact PEqualNP.Outside.L_lib_25747_aux.row_ok (List.range (rn i j)) (rc i j)
      (fun t => bits b (rk i j t)) h₀ (h₁ b hB)
  refine ⟨⟨bits 0,good 0 hb⟩,?_⟩
  intro x hx y hy hxy
  obtain ⟨b,hB,hne⟩ := hsep x hx y hy hxy
  obtain ⟨hp,hq⟩ := PEqualNP.Outside.L_lib_25747_aux.toggles
    (bits 0 (OC.getD x 0)) (bits 0 (OC.getD y 0))
    (bits b (OC.getD x 0)) (bits b (OC.getD y 0)) hne
  by_cases he : bits 0 (OC.getD x 0)=bits 0 (OC.getD y 0)
  · exact ⟨⟨bits 0,good 0 hb,he⟩,⟨bits b,good b hB,hp he⟩⟩
  · exact ⟨⟨bits b,good b hB,hq he⟩,⟨bits 0,good 0 hb,he⟩⟩
