import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1980_aux

theorem flip_shift (s t x z : Bool) :
    ((if s then !x else x) ≠ (if t then !z else z)) ↔ ((if Bool.xor s t then !x else x) ≠ z) := by
  cases s <;> cases t <;> cases x <;> cases z <;> decide

theorem empty_of_card_le_zero {α : Type} [Fintype α] (p : α → Prop) {inst : DecidablePred p}
    (h : (Finset.univ.filter p).card ≤ 0) (k : α) : ¬ p k := by
  intro hk
  have hmem : k ∈ Finset.univ.filter p := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
  have hpos := Finset.card_pos.mpr ⟨k, hmem⟩
  omega

theorem card_le_zero_of_forall {α : Type} [Fintype α] (p : α → Prop) {inst : DecidablePred p}
    (h : ∀ k, ¬ p k) : (Finset.univ.filter p).card ≤ 0 := by
  rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun k _ => h k

end PEqualNP.Outside.L_lib_1980_aux

theorem PEqualNP.Outside.L_lib_1980 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (m q e : Nat), 2 ≤ m →
  let I := Fin m
  let J := Fin q
  let W := I → J → Bool
  let Port := Bool → I → J → Bool
  let flip := fun (s x : Bool) => if s then !x else x
  let diff := fun (x y : J → Bool) (s : Bool) =>
    (Finset.univ.filter (fun k => flip s (x k) ≠ y k)).card
  let near := fun (w : W) (π : Equiv.Perm I) =>
    ∀ i, ∃ s : Bool, diff (w i) (w (π i)) s ≤ e
  let accepts := fun (C : Port → Prop) (π : Equiv.Perm I) (s : I → Bool) (budget : Nat) =>
    ∃ v : Port, C v ∧ ∀ i, diff (v false i) (v true (π i)) (s i) ≤ budget
  let complete := fun (C : Port → Prop) =>
    ∀ s : I → Bool, accepts C (Equiv.refl I) s 0
  (∀ C : Port → Prop, complete C → ∃ w : W, ∀ π : Equiv.Perm I,
    near w π → ∃ s : I → Bool, accepts C π s e) ∧
  (∀ w : W, ∃ C : Port → Prop, complete C ∧
    ∀ (π : Equiv.Perm I) (s : I → Bool), accepts C π s e ↔ near w π)) := by
  intro m q e _hm
  refine ⟨?_, ?_⟩
  · intro C hC
    obtain ⟨v0, hv0C, hv0⟩ := hC (fun _ => false)
    refine ⟨v0 false, fun π hnear => ?_⟩
    choose sign hsign using hnear
    refine ⟨sign, v0, hv0C, fun i => ?_⟩
    have hrow : v0 true (π i) = v0 false (π i) := by
      funext k
      have hk := PEqualNP.Outside.L_lib_1980_aux.empty_of_card_le_zero _ (hv0 (π i)) k
      simp only [Bool.false_eq_true, if_false, ne_eq, not_not, Equiv.refl_apply] at hk
      exact hk.symm
    rw [hrow]
    exact hsign i
  · intro w
    refine ⟨fun v => ∃ t : Fin m → Bool, (∀ i, v false i = w i) ∧
        ∀ i, v true i = fun k => if t i then !(w i k) else w i k, ?_, ?_⟩
    · intro sign
      refine ⟨fun b i k => if b then (if sign i then !(w i k) else w i k) else w i k,
        ⟨sign, fun i => rfl, fun i => rfl⟩, fun i => ?_⟩
      apply PEqualNP.Outside.L_lib_1980_aux.card_le_zero_of_forall
      intro k
      rcases Bool.eq_false_or_eq_true (sign i) with hs | hs <;> simp [hs]
    · intro π sign
      constructor
      · rintro ⟨v, ⟨t, hfalse, htrue⟩, hv⟩
        intro i
        refine ⟨Bool.xor (sign i) (t (π i)), ?_⟩
        have hi := hv i
        rw [hfalse i, htrue (π i)] at hi
        refine le_trans (le_of_eq ?_) hi
        dsimp only
        congr 1
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases Bool.eq_false_or_eq_true (sign i) with ha | ha <;>
          rcases Bool.eq_false_or_eq_true (t (π i)) with hb | hb <;>
          rcases Bool.eq_false_or_eq_true (w i k) with hx | hx <;>
          rcases Bool.eq_false_or_eq_true (w (π i) k) with hz | hz <;>
          simp [ha, hb, hx, hz]
      · intro hnear
        choose near_sign hnear_sign using hnear
        let t : Fin m → Bool := fun j => Bool.xor (sign (π.symm j)) (near_sign (π.symm j))
        refine ⟨fun b i k => if b then (if t i then !(w i k) else w i k) else w i k,
          ⟨t, fun i => rfl, fun i => rfl⟩, fun i => ?_⟩
        refine le_trans (le_of_eq ?_) (hnear_sign i)
        dsimp only
        congr 1
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have ht : t (π i) = Bool.xor (sign i) (near_sign i) := by
          simp only [t, Equiv.symm_apply_apply]
        rw [ht]
        rcases Bool.eq_false_or_eq_true (sign i) with ha | ha <;>
          rcases Bool.eq_false_or_eq_true (near_sign i) with hb | hb <;>
          rcases Bool.eq_false_or_eq_true (w i k) with hx | hx <;>
          rcases Bool.eq_false_or_eq_true (w (π i) k) with hz | hz <;>
          simp [ha, hb, hx, hz]
