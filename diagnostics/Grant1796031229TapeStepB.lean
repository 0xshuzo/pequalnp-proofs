import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_32582.TapeStep
open scoped BigOperators

variable {S A T : Type*}

def grouped (p : A → Equiv.Perm S) (s : T → S) (y : S) :
    {q : A×T // p q.1 (s q.2) = y} ≃
      Σ a : A, {t : T // s t = (p a).symm y} where
  toFun q := ⟨q.val.1,q.val.2, (p q.val.1).eq_symm_apply.mpr q.property⟩
  invFun q := ⟨(q.1,q.2.val), (p q.1).eq_symm_apply.mp q.2.property⟩
  left_inv := by rintro ⟨⟨a,t⟩,h⟩; rfl
  right_inv := by rintro ⟨a,t,h⟩; rfl

theorem recurrence [Fintype A] [Finite T] (p : A → Equiv.Perm S) (s : T → S) (y : S) :
    Nat.card {q : A×T // p q.1 (s q.2)=y} =
      ∑ a : A, Nat.card {t : T // s t=(p a).symm y} := by
  classical
  rw [Nat.card_congr (grouped p s y),Nat.card_sigma]

def lazyAction (p : A → Equiv.Perm S) (a : Bool × A) : Equiv.Perm S :=
  if a.1 then p a.2 else Equiv.refl S

theorem lazy_recurrence [Fintype A] [Finite T] (p : A → Equiv.Perm S)
    (s : T → S) (y : S) (rev : ∀ a, (p a).symm y = p a y) :
    Nat.card {q : (Bool×A)×T // lazyAction p q.1 (s q.2)=y} =
      ∑ a : A, (Nat.card {t : T // s t=y} + Nat.card {t : T // s t=p a y}) := by
  classical
  rw [recurrence, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [lazyAction, if_neg (by decide : ¬(false = true)), ↓reduceIte, Equiv.refl_symm, Equiv.refl_apply, rev]
  rw [Finset.sum_add_distrib]
  omega

/-- Exact normalized relative discrepancies obey the arithmetic averaging
operation. The idle and active alternatives each consume equally many tapes. -/
theorem normalized [Fintype A] [Nonempty A] (N n : ℝ) (hn : n≠0)
    (m : S → ℝ) (p : A → S → S) (y : S) (m' : ℝ)
    (h : m' = ∑ a : A, (m y + m (p a y))) :
    N*m' / (2*(Fintype.card A:ℝ)*n) - 1 =
      (∑ a : A, ((N*m y/n-1)+(N*m (p a y)/n-1))) / (2*(Fintype.card A:ℝ)) := by
  classical
  have hp : (Fintype.card A:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  rw [h]
  have lin (a:A) : (N*m y/n-1)+(N*m (p a y)/n-1) =
      (N/n)*(m y+m (p a y))-2 := by ring
  simp_rw [lin]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp
  <;> ring

end PEqualNP.Outside.L_meta_32582.TapeStep
