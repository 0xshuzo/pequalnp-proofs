import Mathlib

namespace WeightedMatchingProfile.Tie

def key (wide : Bool) (K : Nat) (u : ℤ) (s : Nat) : ℤ :=
  (K+1 : ℕ) * u + (if wide then (s:ℤ) else -(s:ℤ))

theorem dominates (wide : Bool) (K s t : Nat) (hs : s≤K) (ht : t≤K)
    (u v : ℤ) (h : u<v) : key wide K u s < key wide K v t := by
  have one : (1:ℤ) ≤ v-u := by omega
  have mult := mul_le_mul_of_nonneg_left one (show (0:ℤ)≤(K:ℤ)+1 by positivity)
  cases wide <;> simp only [key, Bool.false_eq_true,if_false,if_true,Nat.cast_add,
    Nat.cast_one] <;> nlinarith

theorem decode {X : Type} (legal : X→Prop) (value : X→ℤ) (size : X→ℕ)
    (K : Nat) (bound : ∀ x, legal x → size x≤K) (wide : Bool) (q : X) (hq : legal q)
    (best : ∀ x, legal x → key wide K (value x) (size x)≤key wide K (value q) (size q)) :
    (∀ x, legal x → value x≤value q) ∧
    (∀ x, legal x → value x=value q →
      if wide then size x≤size q else size q≤size x) := by
  refine ⟨?_,?_⟩
  · intro x hx
    by_contra! con
    exact (not_lt_of_ge (best x hx)) (dominates wide K _ _ (bound q hq) (bound x hx) _ _ con)
  · intro x hx eq
    have h := best x hx
    rw [eq] at h
    cases wide <;> simp [key] at h ⊢ <;> omega

open Finset
theorem summed {E : Type} [DecidableEq E] (M : Finset E) (w : E→ℤ) (price : ℤ)
    (K : Nat) (wide : Bool) :
    M.sum (fun e => ((K+1:Nat):ℤ)*(w e-price)+(if wide then (1:ℤ) else -1)) =
      key wide K (M.sum w-price*(M.card:ℤ)) M.card := by
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib]
  cases wide <;> simp [key,nsmul_eq_mul,mul_comm]

end WeightedMatchingProfile.Tie
