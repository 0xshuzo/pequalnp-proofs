import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25757_aux

def Check (x y z a b c d : Fin 3) : Prop :=
  y≠a ∧ z≠a ∧ x≠b ∧ z≠b ∧ x≠c ∧ y≠c ∧ x≠d ∧ y≠d ∧ a≠b ∧ a≠d ∧ b≠c

lemma checkIff : ∀ x y z : Fin 3,
    (∃ a b c d : Fin 3, Check x y z a b c d) ↔ (x.val+y.val+z.val) % 3=0 := by
  unfold Check
  decide +kernel

end PEqualNP.Outside.L_lib_25757_aux

open PEqualNP.Outside.L_lib_25757_aux

theorem PEqualNP.Outside.L_lib_25757 :
    ∀ (x y z f : ℕ) (cx cy cz : Fin 3), x ≠ y → y ≠ z → x ≠ z →
  (x < f ∨ f + 3 < x) → (y < f ∨ f + 3 < y) → (z < f ∨ f + 3 < z) →
  let Gd : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun x y z f a b =>
    (a = y ∧ b = f) ∨ (a = z ∧ b = f) ∨ (a = x ∧ b = f + 1) ∨ (a = z ∧ b = f + 1) ∨
    (a = x ∧ b = f + 2) ∨ (a = y ∧ b = f + 2) ∨ (a = x ∧ b = f + 3) ∨ (a = y ∧ b = f + 3) ∨
    (a = f ∧ b = f + 1) ∨ (a = f ∧ b = f + 3) ∨ (a = f + 1 ∧ b = f + 2)
  ((∃ col : ℕ → Fin 3, col x = cx ∧ col y = cy ∧ col z = cz ∧ ∀ a b : ℕ, Gd x y z f a b → col a ≠ col b) ↔
   ((cx.val + cy.val + cz.val) % 3 = 0)) := by
  intro x y z f cx cy cz hxy hyz hxz hx hy hz Gd
  rw [← checkIff]
  constructor
  · rintro ⟨col,A,B,C,H⟩
    refine ⟨col f,col (f+1),col (f+2),col (f+3),?_⟩
    rw [← A,← B,← C]
    refine ⟨H y f ?_,H z f ?_,H x (f+1) ?_,H z (f+1) ?_,H x (f+2) ?_,H y (f+2) ?_,
      H x (f+3) ?_,H y (f+3) ?_,H f (f+1) ?_,H f (f+3) ?_,H (f+1) (f+2) ?_⟩
    all_goals simp [Gd]
  · rintro ⟨a,b,c,d,h⟩
    let col (u : ℕ) : Fin 3 :=
      if u=x then cx else if u=y then cy else if u=z then cz else
      if u=f then a else if u=f+1 then b else if u=f+2 then c else d
    have A : col x=cx := by simp [col]
    have B : col y=cy := by simp [col,hxy.symm]
    have C : col z=cz := by simp [col,hxz.symm,hyz.symm]
    have he : ∀ i ≤ 3, f+i≠x ∧ f+i≠y ∧ f+i≠z := by
      intro i hi
      omega
    have D : col f=a := by
      obtain ⟨hf₁,hf₂,hf₃⟩ : f≠x ∧ f≠y ∧ f≠z := by simpa only [Nat.add_zero] using he 0 (by decide)
      simp [col,hf₁,hf₂,hf₃]
    have E : col (f+1)=b := by
      have h := he 1 (by decide)
      simp [col,h.1,h.2.1,h.2.2]
    have I : col (f+2)=c := by
      have h := he 2 (by decide)
      simp [col,h.1,h.2.1,h.2.2]
    have J : col (f+3)=d := by
      have h := he 3 (by decide)
      simp [col,h.1,h.2.1,h.2.2]
    refine ⟨col,A,B,C,?_⟩
    intro u v huv
    unfold Gd at huv
    unfold Check at h
    rcases huv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals simp only [A,B,C,D,E,I,J]; tauto
