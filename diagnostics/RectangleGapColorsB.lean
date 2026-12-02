import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_pcx_619

namespace PEqualNP.Outside.L_pcx_620.GapWalk

theorem colors {W B r : ℕ} (q : Fin (r+1) → Fin (W+1))
    (start : Fin (r+1) → Fin 3) (p : Fin r → ℕ)
    (hp : ∀ i, p i ≤ (q i.succ).val - (q i.castSucc).val)
    (allowed : ∀ i : Fin r, ((start i.castSucc).val + p i +
      2 * (((q i.succ).val - (q i.castSucc).val) - p i)) % 3 = (start i.succ).val)
    (H : ℕ → ℕ → ℤ)
    (hzero : H (q 0).val 0 = ((start 0).val : ℤ))
    (hg : ∀ i : Fin r, H (q i.succ).val 0 - H (q i.castSucc).val 0 =
      2 * (p i : ℤ) - ((q i.succ).val - (q i.castSucc).val : ℕ))
    (hunit : ∀ a b c d : ℕ, Nat.dist a c + Nat.dist b d = 1 →
      |H a b - H c d| = 1) :
    ∃ (f : Fin (W+1) × Fin (B+1) → Fin 3) (height : Fin (W+1) × Fin (B+1) → ℤ),
      (∀ u v, Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val = 1 →
        |height u - height v| = 1 ∧ f u ≠ f v) ∧
      (∀ i, f (q i, 0) = start i) ∧
      (∀ v, ((f v).val : ℤ) = height v % 3) ∧
      ∀ i : Fin r, height (q i.succ, 0) - height (q i.castSucc, 0) =
        2 * (p i : ℤ) - ((q i.succ).val - (q i.castSucc).val : ℕ) := by
  let height := fun v : Fin (W+1) × Fin (B+1) => H v.1.val v.2.val
  let f := fun v : Fin (W+1) × Fin (B+1) =>
    (⟨(height v % 3).toNat, by omega⟩ : Fin 3)
  have spec (v) : ((f v).val : ℤ) = height v % 3 := by
    change ((height v % 3).toNat : ℤ) = _
    omega
  have terminal : ∀ i, H (q i).val 0 % 3 = ((start i).val : ℤ) := by
    intro i
    refine Fin.induction ?_ (fun j ih => ?_) i
    · rw [hzero]
      have bound := (start 0).isLt
      omega
    · let s := (q j.succ).val - (q j.castSucc).val
      let v := (start j.castSucc).val + p j + 2 * (s - p j)
      have hc : (v : ℤ) % 3 = ((start j.succ).val : ℤ) := by exact_mod_cast allowed j
      have hh := hg j
      change H (q j.succ).val 0 - H (q j.castSucc).val 0 = 2 * (p j : ℤ) - (s : ℤ) at hh
      have bound : p j ≤ s := hp j
      let k : ℤ := (H (q j.castSucc).val 0) / 3 + (p j : ℤ) - (s : ℤ)
      have heq : H (q j.succ).val 0 = (v : ℤ) + k * 3 := by
        dsimp only [v, k]
        push_cast [Nat.cast_sub bound]
        omega
      rw [heq]
      simpa using hc
  refine ⟨f, height, ?_, ?_, spec, ?_⟩
  · intro u v h
    have hu : |height u - height v| = 1 := hunit _ _ _ _ h
    refine ⟨hu, ?_⟩
    intro e
    have hv : height u % 3 = height v % 3 := by rw [← spec u, ← spec v, e]
    rw [abs_eq (by decide : (0:ℤ) ≤ 1)] at hu
    omega
  · intro i
    apply Fin.ext
    have hs := spec (q i, (0 : Fin (B+1)))
    change ((f (q i, 0)).val : ℤ) = H (q i).val 0 % 3 at hs
    have hi := terminal i
    omega
  · exact hg

end PEqualNP.Outside.L_pcx_620.GapWalk
