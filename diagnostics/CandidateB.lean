import PEqualNP.Defs

open scoped BigOperators

namespace PEqualNP.Outside.L_lib_7415

theorem sign_trivial (u : ℤˣ) (a : ZMod 2) : u • a = a := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Units.neg_smul, one_smul, CharTwo.neg_eq]

theorem above {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (different : τ ≠ σ) :
    ∃ j : Fin n, j.val < (σ.symm (τ j)).val := by
  classical
  by_contra absent
  push_neg at absent
  have sums : (∑ j : Fin n, (σ.symm (τ j)).val) = ∑ j : Fin n, j.val :=
    (τ.trans σ.symm).sum_comp (fun j => j.val)
  apply different
  apply Equiv.ext
  intro j
  have vv : (σ.symm (τ j)).val = j.val := by
    by_contra mismatch
    have strict : (σ.symm (τ j)).val < j.val := lt_of_le_of_ne (absent j) mismatch
    have smaller := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin n)))
      (fun a _ => absent a) ⟨j, Finset.mem_univ _, strict⟩
    omega
  calc
    τ j = σ (σ.symm (τ j)) := (σ.apply_symm_apply _).symm
    _ = σ j := congrArg σ (Fin.ext vv)

theorem outside_prefix (n i : ℕ) (U : Finset (Fin n)) (τ : Equiv.Perm (Fin n))
    (inside : i < n) (card : U.card ≤ i) :
    ∃ j : Fin n, j.val ≤ i ∧ τ j ∉ U := by
  classical
  by_contra full
  push_neg at full
  let embed (j : Fin (i+1)) : Fin n := ⟨j.val, by omega⟩
  let f (j : Fin (i+1)) : ↥U := ⟨τ (embed j), full (embed j) (by change j.val ≤ i; omega)⟩
  have inj : Function.Injective f := by
    intro a b same
    have eq : τ (embed a)=τ (embed b) := congrArg Subtype.val same
    exact Fin.ext (congrArg (fun x : Fin n => x.val) (τ.injective eq))
  have small : i+1 ≤ U.card := by simpa using Fintype.card_le_of_injective f inj
  omega

end PEqualNP.Outside.L_lib_7415

theorem PEqualNP.Outside.L_lib_7415 : (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 2)) (σ : Equiv.Perm (Fin n)),
  (∀ j : Fin n, M (σ j) j = (1 : ZMod 2)) →
  (∀ j k : Fin n, j.val < k.val → M (σ k) j = (0 : ZMod 2)) →
  M.det = (1 : ZMod 2)) ∧
(∀ (n i : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 2)) (U : Finset (Fin n)),
  i < n →
  U.card ≤ i →
  (∀ r : Fin n, r ∉ U → ∀ j : Fin n, j.val ≤ i → M r j = (0 : ZMod 2)) →
  M.det = (0 : ZMod 2)) := by
  classical
  constructor
  · intro n M σ diagonal below
    rw [Matrix.det_apply]
    simp only [PEqualNP.Outside.L_lib_7415.sign_trivial]
    rw [Finset.sum_eq_single σ]
    · simp [diagonal]
    · intro τ _ different
      obtain ⟨j,hj⟩ := PEqualNP.Outside.L_lib_7415.above σ τ different
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simpa only [Equiv.apply_symm_apply] using below j (σ.symm (τ j)) hj
    · intro impossible
      exact False.elim (impossible (Finset.mem_univ σ))
  · intro n i M U inside card support
    rw [Matrix.det_apply]
    simp only [PEqualNP.Outside.L_lib_7415.sign_trivial]
    apply Finset.sum_eq_zero
    intro τ _
    obtain ⟨j,hj,out⟩ := PEqualNP.Outside.L_lib_7415.outside_prefix n i U τ inside card
    exact Finset.prod_eq_zero (Finset.mem_univ j) (support (τ j) out j hj)
