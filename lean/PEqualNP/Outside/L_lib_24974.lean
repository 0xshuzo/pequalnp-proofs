import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_24974_aux

open PEqualNP.UniformTemplate

def tri (n : ℕ) : ℕ := n * (n - 1) / 2

private theorem tri_succ (n : ℕ) : tri n.succ = tri n + n := by
  cases n with
  | zero => rfl
  | succ v =>
    simp only [tri, Nat.succ_sub_one]
    have h : v.succ.succ * v.succ = v.succ * v + 2 * v.succ := by
      simp only [Nat.succ_eq_add_one]
      ring
    rw [h]
    simp only [Nat.succ_eq_add_one]
    omega

private theorem index_lt {u v n : ℕ} (huv : u < v) (hv : v < n) :
    tri v + u < tri n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [tri_succ]
    by_cases h : v < n
    · have hlt := ih h
      omega
    · have he : v = n := by omega
      subst v
      omega

private theorem index_exists (n k : ℕ) (hk : k < tri n) :
    ∃ u v : ℕ, u < v ∧ v < n ∧ k = tri v + u := by
  induction n with
  | zero =>
    change k < 0 at hk
    omega
  | succ n ih =>
    by_cases h : k < tri n
    · obtain ⟨u, v, huv, hv, he⟩ := ih h
      exact ⟨u, v, huv, by omega, he⟩
    · rw [tri_succ] at hk
      exact ⟨k - tri n, n, by omega, Nat.lt_succ_self n, by omega⟩

private theorem pairIdx_of_lt {u v : ℕ} (h : u < v) :
    pairIdx u v = tri v + u := by
  simp [pairIdx, tri, min_eq_left h.le, max_eq_right h.le]

private theorem pairIdx_lt {u v n : ℕ} (hu : u < n) (hv : v < n) (hne : u ≠ v) :
    pairIdx u v < tri n := by
  by_cases h : u < v
  · rw [pairIdx_of_lt h]
    exact index_lt h hv
  · have hvu : v < u := by omega
    have he : pairIdx u v = tri u + v := by
      simp [pairIdx, tri, min_eq_right hvu.le, max_eq_left hvu.le]
    rw [he]
    exact index_lt hvu hu

private theorem adj_of_lt (m : ℕ) {u v : ℕ} (h : u < v) :
    adj m u v = Nat.testBit m (tri v + u) := by
  unfold adj
  rw [pairIdx_of_lt h]
  simp [ne_of_lt h]

private theorem low_bit (m t k : ℕ) (hk : k < t) :
    Nat.testBit (m % 2 ^ t) k = Nat.testBit m k := by
  simp [Nat.testBit_mod_two_pow, hk]

theorem residues_eq {n m m' : ℕ}
    (h : ∀ u v : ℕ, u < n → v < n → adj m u v = adj m' u v) :
    m % 2 ^ tri n = m' % 2 ^ tri n := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < tri n
  · obtain ⟨u, v, huv, hv, he⟩ := index_exists n k hk
    have hb := h u v (lt_trans huv hv) hv
    rw [adj_of_lt m huv, adj_of_lt m' huv] at hb
    rw [low_bit m _ _ hk, low_bit m' _ _ hk, he]
    exact hb
  · simp [Nat.testBit_mod_two_pow, hk]

theorem adj_eq {n m m' : ℕ}
    (h : m % 2 ^ tri n = m' % 2 ^ tri n) :
    ∀ u v : ℕ, u < n → v < n → adj m u v = adj m' u v := by
  intro u v hu hv
  by_cases he : u = v
  · subst v
    simp [adj]
  · have hk := pairIdx_lt hu hv he
    have hb : Nat.testBit (m % 2 ^ tri n) (pairIdx u v) =
        Nat.testBit (m' % 2 ^ tri n) (pairIdx u v) :=
      congrArg (fun x => Nat.testBit x (pairIdx u v)) h
    rw [low_bit m _ _ hk, low_bit m' _ _ hk] at hb
    unfold adj
    rw [hb]

end PEqualNP.Outside.L_lib_24974_aux

theorem PEqualNP.Outside.L_lib_24974 : (∀ (n m m' : ℕ),
  (∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = PEqualNP.UniformTemplate.adj m' u v) ↔
    m % 2 ^ (n * (n - 1) / 2) = m' % 2 ^ (n * (n - 1) / 2)) := by
  intro n m m'
  exact ⟨PEqualNP.Outside.L_lib_24974_aux.residues_eq,
    PEqualNP.Outside.L_lib_24974_aux.adj_eq⟩
