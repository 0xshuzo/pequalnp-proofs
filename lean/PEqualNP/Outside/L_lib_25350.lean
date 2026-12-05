import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25350 :
  ∀ k : ℕ, 1 ≤ k →
    let sp : Fin (2 * k + 1) → Fin (2 * k + 1) → Bool := fun (u v : Fin (2 * k + 1)) =>
        if u ≠ v ∧ ((u.val ≤ k ∧ v.val ≤ k ∧ ¬ (u.val = 0 ∧ v.val = 1) ∧ ¬ (u.val = 1 ∧ v.val = 0)) ∨
            ((u.val = 0 ∨ k < u.val) ∧ (v.val = 0 ∨ k < v.val) ∧
              ¬ (u.val = 0 ∧ v.val = k + 1) ∧ ¬ (u.val = k + 1 ∧ v.val = 0)) ∨
            (u.val = 1 ∧ v.val = k + 1) ∨ (u.val = k + 1 ∧ v.val = 1)) then true else false
    ¬ ∃ c : Fin (2 * k + 1) → Fin k, ∀ u v, sp u v = true → c u ≠ c v := by
  intro k hk sp
  rintro ⟨c, hc⟩
  have adjn : ∀ (u v : ℕ) (hu : u < 2 * k + 1) (hv : v < 2 * k + 1), u ≠ v →
      ((u ≤ k ∧ v ≤ k ∧ ¬ (u = 0 ∧ v = 1) ∧ ¬ (u = 1 ∧ v = 0)) ∨
          ((u = 0 ∨ k < u) ∧ (v = 0 ∨ k < v) ∧ ¬ (u = 0 ∧ v = k + 1) ∧ ¬ (u = k + 1 ∧ v = 0)) ∨
          (u = 1 ∧ v = k + 1) ∨ (u = k + 1 ∧ v = 1)) → c ⟨u, hu⟩ ≠ c ⟨v, hv⟩ := by
    intro u v hu hv h1 h2
    apply hc
    show (if _ then true else false) = true
    exact if_pos ⟨fun e => h1 (congrArg Fin.val e), h2⟩
  have hf : Function.Injective (fun i : Fin k => c ⟨i.val + 1, by have := i.isLt; omega⟩) := by
    intro i j h
    by_contra hij
    have hv : i.val ≠ j.val := fun e => hij (Fin.ext e)
    have hi := i.isLt
    have hj := j.isLt
    exact adjn (i.val + 1) (j.val + 1) (by omega) (by omega) (by omega) (by omega) h
  obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.mp hf) (c ⟨0, by omega⟩)
  have hi0 : i.val = 0 := by
    by_contra hne
    have := i.isLt
    exact adjn 0 (i.val + 1) (by omega) (by omega) (by omega) (by omega) hi.symm
  have hg : Function.Injective (fun i : Fin k => c ⟨k + 1 + i.val, by have := i.isLt; omega⟩) := by
    intro i j h
    by_contra hij
    have hv : i.val ≠ j.val := fun e => hij (Fin.ext e)
    have hi := i.isLt
    have hj := j.isLt
    exact adjn (k + 1 + i.val) (k + 1 + j.val) (by omega) (by omega) (by omega) (by omega) h
  obtain ⟨i', hi'⟩ := (Finite.injective_iff_surjective.mp hg) (c ⟨0, by omega⟩)
  have hi0' : i'.val = 0 := by
    by_contra hne
    have := i'.isLt
    exact adjn 0 (k + 1 + i'.val) (by omega) (by omega) (by omega) (by omega) hi'.symm
  have e1 : c ⟨1, by omega⟩ = c ⟨0, by omega⟩ := by
    have h1 : (⟨i.val + 1, by have := i.isLt; omega⟩ : Fin (2 * k + 1)) = ⟨1, by omega⟩ :=
      Fin.ext (by show i.val + 1 = 1; omega)
    rw [← h1]
    exact hi
  have e2 : c ⟨k + 1, by omega⟩ = c ⟨0, by omega⟩ := by
    have h1 : (⟨k + 1 + i'.val, by have := i'.isLt; omega⟩ : Fin (2 * k + 1)) = ⟨k + 1, by omega⟩ :=
      Fin.ext (by show k + 1 + i'.val = k + 1; omega)
    rw [← h1]
    exact hi'
  exact adjn 1 (k + 1) (by omega) (by omega) (by omega) (by omega) (e1.trans e2.symm)
