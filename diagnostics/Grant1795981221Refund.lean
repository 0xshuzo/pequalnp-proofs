import PEqualNP.Defs

namespace ClampLedger9822
open scoped BigOperators

theorem refund {W D : Type} [Fintype W] [Fintype D] [DecidableEq D]
    (use : W → D) (slot : W → Bool) (binary fixed sinks : Finset D)
    (ports : ∀ v w, use v=use w → slot v=slot w → v=w)
    (one : ∀ w, use w∈binary ∨ use w∈fixed ∨ use w∈sinks)
    (two : ∀ v w, use v=use w → v≠w → use v∈binary ∧ use v∈fixed)
    (raw : Nat) (constantWires : raw + fixed.card = Fintype.card W) :
    raw ≤ binary.card + sinks.card := by
  classical
  let F (d : D) := Finset.univ.filter (fun x : W => use x=d)
  have bill (d : D) : (F d).card ≤
      (if d∈binary then 1 else 0) + (if d∈fixed then 1 else 0) +
        (if d∈sinks then 1 else 0) := by
    have atMost : (F d).card ≤ 2 := by
      have inj : Function.Injective (fun x : ↥(F d) => slot x.val) := by
        intro a b eq
        exact Subtype.ext (ports a.val b.val
          ((Finset.mem_filter.mp a.property).2.trans (Finset.mem_filter.mp b.property).2.symm) eq)
      have card := Fintype.card_le_of_injective _ inj
      simpa only [Fintype.card_coe,Fintype.card_bool] using card
    by_cases small : (F d).card ≤ 1
    · by_cases zero : (F d).card=0
      · omega
      · obtain ⟨w,hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero zero)
        have eq : use w=d := (Finset.mem_filter.mp hw).2
        have h := one w
        rw [eq] at h
        split_ifs <;> simp_all <;> omega
    · obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge small)
      have ea : use a=d := (Finset.mem_filter.mp ha).2
      have eb : use b=d := (Finset.mem_filter.mp hb).2
      have h := two a b (ea.trans eb.symm) ne
      rw [ea] at h
      simp only [if_pos h.1,if_pos h.2]
      omega
  have total : (∑ d, (F d).card) = Fintype.card W := by
    simpa only [F,Finset.card_univ] using
      (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset W)) (f := use)
        (t := Finset.univ) (by simp)).symm
  have count (T : Finset D) : (∑ d : D, if d∈T then (1 : Nat) else 0) = T.card := by
    rw [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,Nat.cast_id]
  have t := Finset.sum_le_sum (s := Finset.univ) (fun d _ => bill d)
  rw [total,Finset.sum_add_distrib,Finset.sum_add_distrib,count,count,count] at t
  omega

end ClampLedger9822
