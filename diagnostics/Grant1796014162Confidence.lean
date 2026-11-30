import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_33605

theorem finite_error_budget {I T : Type} [DecidableEq T]
    (S : Finset I) (bad : I → Finset T) (p N : Nat)
    (bounds : ∀ i ∈ S, (S.card*p)*(bad i).card ≤ N) :
    p * (S.biUnion bad).card ≤ N := by
  classical
  by_cases h : S.Nonempty
  · have hs := Finset.card_pos.mpr h
    suffices mul : S.card*(p*(S.biUnion bad).card) ≤ S.card*N by
      exact Nat.le_of_mul_le_mul_left mul hs
    calc
      S.card * (p * (S.biUnion bad).card) ≤ (S.card*p) * ∑ i ∈ S, (bad i).card := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ i ∈ S, (S.card*p)*(bad i).card := Finset.mul_sum ..
      _ ≤ ∑ _i ∈ S, N := Finset.sum_le_sum bounds
      _ = S.card*N := by simp
  · have empty := Finset.not_nonempty_iff_eq_empty.mp h
    simp [empty]

theorem simultaneous {I : Type} (ell a : Nat) (S : Finset I)
    (bad : I → Finset (Fin ell → Bool)) (ok : (Fin ell → Bool) → Prop)
    (safe : ∀ t, (∀ i ∈ S, t ∉ bad i) → ok t)
    (bounds : ∀ i ∈ S, (S.card*2^a)*(bad i).card ≤ 2^ell) :
    2^a * Nat.card {t // ok t} ≥ (2^a-1)*2^ell := by
  classical
  let good := (Finset.univ : Finset (Fin ell → Bool)).filter ok
  let missed := (Finset.univ : Finset (Fin ell → Bool)).filter fun t => ¬ok t
  have sub : missed ⊆ S.biUnion bad := by
    intro t ht
    by_contra absent
    apply (Finset.mem_filter.mp ht).2
    apply safe t
    intro i hi hb
    exact absent (Finset.mem_biUnion.mpr ⟨i,hi,hb⟩)
  have small := le_trans (Nat.mul_le_mul_left (2^a) (Finset.card_le_card sub))
    (finite_error_budget S bad (2^a) (2^ell) bounds)
  have partition : good.card + missed.card = 2^ell := by
    simpa [good,missed] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin ell → Bool))) ok)
  have equal : Nat.card {t // ok t} = good.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype _
  rw [equal]
  have total : 2^a*good.card + 2^a*missed.card = 2^a*2^ell := by
    rw [← Nat.mul_add,partition]
  rw [Nat.sub_mul,one_mul]
  omega

end PEqualNP.Outside.L_meta_33605
