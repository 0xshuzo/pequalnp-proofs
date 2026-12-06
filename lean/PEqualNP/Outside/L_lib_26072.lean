import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26072_aux

def s (a : ℕ) : ℤ := if a % 2=0 then 1 else -1

def code (a b : ℕ) := 2*(a/2)+(a % 2+b % 2) % 2

lemma code_div (a b : ℕ) : code a b / 2=a/2 := by unfold code; omega

lemma code_sign (a b : ℕ) : s (code a b)=s b*s a := by
  unfold s code
  split_ifs <;> norm_num <;> omega

end PEqualNP.Outside.L_lib_26072_aux

theorem PEqualNP.Outside.L_lib_26072 :
    ∀ (Cl Cp : List (List ℕ)) (f g : ℕ → ℕ) (w : ℕ → ℕ → ℤ) (y : ℕ → ℤ),
  let sgn : ℕ → ℤ := fun l => if l % 2 = 0 then (1 : ℤ) else -1
  let rowL : List (List ℕ) → (ℕ → ℕ → ℤ) → (ℕ → ℤ) → ℕ → ℤ := fun F w y c =>
    ∑ p ∈ Finset.range ((F.getD c []).length), w c p * sgn ((F.getD c []).getD p 0) * y ((F.getD c []).getD p 0 / 2)
  (∀ c : ℕ, c < Cp.length → (g c < Cl.length ∧ (Cp.getD c []).length = (Cl.getD (g c) []).length ∧
     ∀ p : ℕ, p < (Cl.getD (g c) []).length →
       2 * (f ((Cp.getD c []).getD p 0 / 2) / 2) + (f ((Cp.getD c []).getD p 0 / 2) % 2 + (Cp.getD c []).getD p 0 % 2) % 2 =
         (Cl.getD (g c) []).getD p 0)) →
  (∀ d : ℕ, d < Cl.length → rowL Cl w y d = 0) →
  ((∀ c : ℕ, c < Cp.length → rowL Cp (fun d p => w (g d) p) (fun u => sgn (f u) * y (f u / 2)) c = 0) ∧
   (∀ u : ℕ, (y (f u / 2) ≠ 0 → sgn (f u) * y (f u / 2) ≠ 0))) := by
  intro Cl Cp f g w y sgn rowL hmap hz
  constructor
  · intro c hc
    obtain ⟨hd,hlen,hp⟩ := hmap c hc
    rw [← hz (g c) hd]
    dsimp only [rowL]
    rw [hlen]
    apply Finset.sum_congr rfl
    intro p hp'
    let a := (Cp.getD c []).getD p 0
    let b := f (a/2)
    let d := (Cl.getD (g c) []).getD p 0
    have e : L_lib_26072_aux.code b a=d := hp p (Finset.mem_range.mp hp')
    change w (g c) p * L_lib_26072_aux.s a * (L_lib_26072_aux.s b * y (b/2)) =
      w (g c) p * L_lib_26072_aux.s d * y (d/2)
    rw [← e,L_lib_26072_aux.code_sign,L_lib_26072_aux.code_div]
    ring
  · intro u h
    apply mul_ne_zero _ h
    dsimp only [sgn]
    split_ifs <;> decide
