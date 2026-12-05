import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_25274_aux

abbrev P {k : ℕ} (n : ℕ) (c : Fin (n + 1) → Fin k) : Prop :=
  ∀ u v : Fin (n + 1), u.val + 1 = v.val → c u ≠ c v

theorem P_succ (n k : ℕ) (d : Fin (n + 2) → Fin k) :
    P (n + 1) d ↔ P n (Fin.init d) ∧ d (Fin.last (n + 1)) ≠ d (Fin.castSucc (Fin.last n)) := by
  constructor
  · intro h
    refine ⟨fun u v huv => h (Fin.castSucc u) (Fin.castSucc v) huv, fun e => ?_⟩
    exact h (Fin.castSucc (Fin.last n)) (Fin.last (n + 1)) (by simp) e.symm
  · rintro ⟨h1, h2⟩ u v huv
    by_cases hv : v.val = n + 1
    · have hu : u = Fin.castSucc (Fin.last n) := Fin.ext (by simp; omega)
      have hv' : v = Fin.last (n + 1) := Fin.ext (by simp; omega)
      subst hu
      subst hv'
      exact fun e => h2 e.symm
    · have hu' : u.val < n + 1 := by omega
      have hv'' : v.val < n + 1 := by omega
      exact h1 ⟨u.val, hu'⟩ ⟨v.val, hv''⟩ huv

def e (n k : ℕ) : {d : Fin (n + 2) → Fin k // P (n + 1) d} ≃
    Σ c : {c : Fin (n + 1) → Fin k // P n c}, {x : Fin k // x ≠ c.1 (Fin.last n)} where
  toFun d := ⟨⟨Fin.init d.1, ((P_succ n k d.1).1 d.2).1⟩, ⟨d.1 (Fin.last (n + 1)), ((P_succ n k d.1).1 d.2).2⟩⟩
  invFun p := ⟨Fin.snoc p.1.1 p.2.1, (P_succ n k _).2
    ⟨by simpa only [Fin.init_snoc] using p.1.2, by simpa only [Fin.snoc_last, Fin.snoc_castSucc] using p.2.2⟩⟩
  left_inv d := Subtype.ext (Fin.snoc_init_self d.1)
  right_inv p := by
    apply Sigma.subtype_ext
    · exact Subtype.ext (Fin.init_snoc (α := fun _ => Fin k) _ _)
    · exact Fin.snoc_last (α := fun _ => Fin k) _ _

theorem card_ne (k : ℕ) (a : Fin k) : Fintype.card {x : Fin k // x ≠ a} = k - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

theorem count (n k : ℕ) : Fintype.card {c : Fin (n + 1) → Fin k // P n c} = k * (k - 1) ^ n := by
  induction n with
  | zero =>
    have h : ∀ c : Fin 1 → Fin k, P 0 c := by
      intro c u v huv
      have := u.isLt
      have := v.isLt
      omega
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv h)]
    simp
  | succ n ih =>
    rw [Fintype.card_congr (e n k), Fintype.card_sigma]
    simp only [card_ne]
    rw [Finset.sum_const, Finset.card_univ, ih, smul_eq_mul, pow_succ]
    ring

end PEqualNP.Outside.L_lib_25274_aux

theorem PEqualNP.Outside.L_lib_25274 :
∀ n k : ℕ,
  (Finset.univ.filter fun c : Fin (n + 1) → Fin k => ∀ u v : Fin (n + 1), u.val + 1 = v.val → c u ≠ c v).card = k * (k - 1) ^ n := by
  intro n k
  rw [← PEqualNP.Outside.L_lib_25274_aux.count n k, Fintype.card_subtype]
