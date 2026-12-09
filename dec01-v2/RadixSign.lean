import Mathlib

namespace DyadicEnvelope

abbrev Poly := List ℤ

def eval : Poly → ℝ → ℝ
  | [], _ => 0
  | c::cs, x => c+x*eval cs x

end DyadicEnvelope
namespace DyadicEnvelope

def evalZ : Poly → ℤ → ℤ
  | [], _ => 0
  | c::p, x => c+x*evalZ p x

def mag : Poly → ℤ
  | [] => 0
  | c::p => |c|+mag p

def digits (base bound value : ℤ) : ℕ → Bool
  | 0 => true
  | n+1 => decide (value%base≤bound) && digits base bound (value/base) n

private theorem mag_pos (p : Poly) : 0≤mag p := by
  induction p with
  | nil => rfl
  | cons c p ih => exact add_nonneg (abs_nonneg _) ih

private theorem digit_sound (p : Poly) (B M : ℤ) (n : ℕ) (N : p.length≤n)
    (hM : mag p≤M) (hB : 2*M<B) (ok : digits B M (evalZ p B) n=true) :
    ∀ c∈p, 0≤c := by
  induction p generalizing n with
  | nil => simp
  | cons c p ih =>
    cases n with
    | zero => simp at N
    | succ n =>
      obtain ⟨hmod,htail⟩ := Bool.and_eq_true_iff.mp ok
      have size := mag_pos p
      change |c|+mag p≤M at hM
      have abs := abs_le.mp (show |c|≤M by omega)
      have bpos : 0<B := by omega
      have modEq : (evalZ (c::p) B)%B=c%B := by simp [evalZ,Int.add_emod]
      have small := of_decide_eq_true hmod
      rw [modEq] at small
      have czero : 0≤c := by
        by_contra! neg
        have cp : (c+B)%B=c+B := Int.emod_eq_of_lt (by omega) (by omega)
        have same : (c+B)%B=c%B := by simp [Int.add_emod]
        omega
      have digit : c%B=c := Int.emod_eq_of_lt czero (by omega)
      have divEq : evalZ (c::p) B/B=evalZ p B := by
        have e := Int.emod_add_ediv (evalZ (c::p) B) B
        rw [modEq,digit] at e
        change c+B*(evalZ (c::p) B/B)=c+B*evalZ p B at e
        exact mul_left_cancel₀ (ne_of_gt bpos) (add_left_cancel e)
      rw [divEq] at htail
      intro v hv
      rcases List.mem_cons.mp hv with eq|mem
      · simpa [eq] using czero
      · exact ih n (by simpa using N) (by omega) htail v mem

private theorem nonneg_eval (p : Poly) (coeff : ∀ c∈p,0≤c) (s : ℝ) (hs : 0≤s) :
    0≤eval p s := by
  induction p with
  | nil => simp [eval]
  | cons c p ih =>
    exact add_nonneg (by exact_mod_cast coeff c (List.mem_cons_self ..))
      (mul_nonneg hs (ih (fun x hx => coeff x (List.mem_cons_of_mem _ hx))))
end DyadicEnvelope
