import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_32577.HashSlots

private def duplicate {α : Type} (w : Nat) (xs : List α) := xs.flatMap (List.replicate w)

private theorem repeated {α : Type} (p : α → Bool) (x : α) (w : Nat) :
    ((List.replicate w x).filter p).length = if p x then w else 0 := by
  induction w with
  | zero => simp
  | succ w ih => cases h : p x <;> simp [List.replicate_succ, List.filter, h, ih]

private theorem score {α : Type} (p : α → Bool) (w : Nat) (xs H : List α) :
    (((duplicate w xs) ++ H).filter p).length =
      w*(xs.filter p).length + (H.filter p).length := by
  have eqn : ((duplicate w xs).filter p).length = w*(xs.filter p).length := by
    induction xs with
    | nil => simp [duplicate]
    | cons x xs ih =>
      simp only [duplicate,List.flatMap_cons,List.filter_append,List.length_append] at *
      rw [repeated,ih]
      cases h : p x <;> simp [List.filter,h,Nat.mul_succ,Nat.add_comm]
  simp [List.filter_append,eqn]

theorem top_parity {α : Type} (p : α → Bool) (xs H : List α) (j : Nat) (hj : j ≤ H.length) :
    (((duplicate (H.length+1) xs) ++ H).filter p).length = (H.length+1)*xs.length+j ↔
      (xs.filter p).length=xs.length ∧ (H.filter p).length=j := by
  rw [score]
  have ht := List.length_filter_le p xs
  have hh := List.length_filter_le p H
  constructor
  · intro he
    by_cases h : (xs.filter p).length=xs.length
    · exact ⟨h,by simpa [h] using he⟩
    · have hle : (H.length+1)*((xs.filter p).length+1) ≤ (H.length+1)*xs.length :=
        Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at hle
      omega
  · rintro ⟨h,rfl⟩; rw [h]

theorem bounded_score_diagonal (k m : Nat)
    (s : (Fin k → Bool) → (Fin k → Bool) → Fin (m+1))
    (translate : ∀ x x' y, s x (fun _=>false) = s x' (fun _=>false) → s x y = s x' y)
    (accept : Fin (m+1) → Prop) (exactHash : ∀ x y, accept (s x y) ↔ x=y) :
    2^k ≤ m+1 := by
  have inj : Function.Injective (fun x => s x (fun _=>false)) := by
    intro x x' eqn
    apply (exactHash x x').mp
    rw [translate x x' x' eqn]
    exact (exactHash x' x').mpr rfl
  simpa using Fintype.card_le_of_injective _ inj

end PEqualNP.Outside.L_meta_32577.HashSlots
