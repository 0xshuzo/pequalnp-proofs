import PEqualNP.Defs
import Mathlib.LinearAlgebra.Quotient.Basic

namespace PEqualNP.Outside.L_lib_1717

variable {k d : Nat}
abbrev V (k : Nat) := Fin k → ZMod 3
variable (A : Fin d → V k)

def sign (b : Bool) : ZMod 3 := if b then 1 else -1

def total (s : Fin d → Bool) := ∑ j, sign (s j) • A j

def Stable (H : Submodule (ZMod 3) (V k)) :=
  ∀ i j, i ≠ j → (A i - A j ∈ H ∨ A i + A j ∈ H) → A i ∈ H

def Full (H : Submodule (ZMod 3) (V k)) :=
  ∀ s y, y - total A s ∈ H → ∃ t, (∀ j, A j ∉ H → t j = s j) ∧ total A t = y

private theorem pairSigns : ∀ (b : Bool) (c : ZMod 3), ∃ u v : Bool,
    sign u + sign v * sign b = c := by decide +kernel

private theorem enlarge (H : Submodule (ZMod 3) (V k)) (hF : Full A H)
    (i j : Fin d) (hne : i ≠ j) (hr : A i - A j ∈ H ∨ A i + A j ∈ H) :
    let K := H ⊔ Submodule.span (ZMod 3) {A i}
    A j ∈ K ∧ Full A K := by
  classical
  intro K
  have hi : A i ∈ K := (le_sup_right : Submodule.span (ZMod 3) {A i} ≤ K)
    (Submodule.mem_span_singleton_self _)
  have hle : H ≤ K := le_sup_left
  have hj : A j ∈ K := by
    rcases hr with h | h
    · simpa using K.sub_mem hi (hle h)
    · simpa using K.sub_mem (hle h) hi
  refine ⟨hj, ?_⟩
  let q := H.mkQ
  obtain ⟨b, hb⟩ : ∃ b, q (A j) = sign b • q (A i) := by
    rcases hr with h | h
    · exact ⟨true, by simpa [sign, q] using (Submodule.Quotient.eq H).2 h |>.symm⟩
    · refine ⟨false, ?_⟩
      have h' : A j - -A i ∈ H := by simpa [add_comm] using h
      simpa [sign, q] using (Submodule.Quotient.eq H).2 h'
  intro s y hy
  obtain ⟨w, hw, z, hz, he⟩ := Submodule.mem_sup.mp hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
  have hw' : q w = 0 := (Submodule.Quotient.mk_eq_zero H).2 hw
  have hy' : q y - q (total A s) = c • q (A i) := by
    simpa [hw'] using (congrArg q he).symm
  obtain ⟨u, v, huv⟩ := pairSigns b (c + (sign (s i) + sign (s j) * sign b))
  let t := fun l => if l = i then u else if l = j then v else s l
  let R := (Finset.univ.erase i).erase j
  have splitSum (f : Fin d → V k) : (∑ l, f l) = (∑ l ∈ R, f l) + f j + f i := by
    rw [Finset.sum_erase_add _ _ (show j ∈ Finset.univ.erase i by simp [hne.symm]),
      Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have rest : (∑ l ∈ R, sign (t l) • A l) = ∑ l ∈ R, sign (s l) • A l := by
    apply Finset.sum_congr rfl
    intro l hl
    simp only [R, Finset.mem_erase, Finset.mem_univ, and_true] at hl
    simp [t, hl.1, hl.2]
  have diff : q (total A t) - q (total A s) = c • q (A i) := by
    unfold total
    rw [splitSum (fun l => sign (t l) • A l), splitSum (fun l => sign (s l) • A l), rest]
    simp only [map_add, map_smul, hb, smul_smul, t, hne.symm, ↓reduceIte]
    have e := congrArg (fun a : ZMod 3 => a • q (A i)) huv
    simp only [add_smul] at e
    abel_nf at e ⊢
    rw [← sub_eq_zero] at e
    linear_combination (norm := abel) e
  have ht : y - total A t ∈ H :=
    (Submodule.Quotient.eq H).1 (show q y = q (total A t) by
      exact sub_left_inj.mp (hy'.trans diff.symm))
  obtain ⟨a, ha, hay⟩ := hF t y ht
  refine ⟨a, fun l hl => ?_, hay⟩
  rw [ha l (fun h => hl (hle h))]
  have hli : l ≠ i := fun e => hl (e ▸ hi)
  have hlj : l ≠ j := fun e => hl (e ▸ hj)
  simp [t, hli, hlj]

private theorem construct (H : Submodule (ZMod 3) (V k))
    (hF : Full A H) (hL : ∀ T, Stable A T → H ≤ T) :
    ∃ K, Stable A K ∧ (∀ T, Stable A T → K ≤ T) ∧ Full A K := by
  classical
  let outside := fun (S : Submodule (ZMod 3) (V k)) => Finset.univ.filter (fun i => A i ∉ S)
  induction n : (outside H).card using Nat.strong_induction_on generalizing H with
  | ind n ih =>
    by_cases hs : Stable A H
    · exact ⟨H, hs, hL, hF⟩
    unfold Stable at hs
    push Not at hs
    obtain ⟨i, j, hij, hr, hi⟩ := hs
    let K := H ⊔ Submodule.span (ZMod 3) {A i}
    have hle : H ≤ K := le_sup_left
    have hK := enlarge A H hF i j hij hr
    have smaller : outside K ⊂ outside H := by
      apply Finset.ssubset_iff_of_subset (show outside K ⊆ outside H by
        intro l hl
        simp only [outside, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        exact fun h => hl (hle h)) |>.2
      refine ⟨i, by simpa [outside] using hi, ?_⟩
      have hKi : A i ∈ K := (le_sup_right : Submodule.span (ZMod 3) {A i} ≤ K)
        (Submodule.mem_span_singleton_self _)
      simp [outside, hKi]
    apply ih _ (n ▸ Finset.card_lt_card smaller) K hK.2 _ rfl
    intro T hT
    apply sup_le (hL T hT)
    apply Submodule.span_le.mpr
    simpa using hT i j hij (hr.imp (fun h => hL T hT h) (fun h => hL T hT h))

end PEqualNP.Outside.L_lib_1717

open PEqualNP.Outside.L_lib_1717 in
theorem PEqualNP.Outside.L_lib_1717 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k d : Nat) (A : Fin d → (Fin k → ZMod 3)),
  let V := Fin k → ZMod 3
  let stable := fun (H : Submodule (ZMod 3) V) =>
    ∀ i j, i ≠ j → (A i - A j ∈ H ∨ A i + A j ∈ H) → A i ∈ H
  let part := fun (s : Fin d → Bool) (j : Fin d) => if s j then A j else -A j
  ∃ H : Submodule (ZMod 3) V, stable H ∧
    (∀ T : Submodule (ZMod 3) V, stable T → H ≤ T) ∧
    ∀ (s : Fin d → Bool) (y : V),
      (∃ t : Fin d → Bool, (∀ j, A j ∉ H → t j = s j) ∧
        (∑ j : Fin d, part t j) = y) ↔
      y - (∑ j ∈ Finset.univ.filter (fun j => A j ∉ H), part s j) ∈ H) := by
  classical
  intro k d A
  dsimp only
  let _inst : ∀ P : Prop, Decidable P := Classical.propDecidable
  have hF : Full A ⊥ := by
    intro s y h
    exact ⟨s, fun _ _ => rfl, (sub_eq_zero.mp h).symm⟩
  obtain ⟨H, hs, hL, hf⟩ := construct A ⊥ hF (fun _ _ => bot_le)
  refine ⟨H, hs, hL, ?_⟩
  intro s y
  let E := Finset.univ.filter (fun j => A j ∉ H)
  let part := fun (a : Fin d → Bool) j => if a j then A j else -A j
  have eqTotal (a : Fin d → Bool) : (∑ j, part a j) = total A a := by
    apply Finset.sum_congr rfl
    intro l _
    cases h : a l <;> simp [part, sign, h]
  have remem (a : Fin d → Bool) : total A a - (∑ j ∈ E, part a j) ∈ H := by
    rw [← eqTotal, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => A j ∉ H)]
    simp only [E, add_sub_cancel_left]
    apply H.sum_mem
    intro j hj
    have h : A j ∈ H := by simpa using hj
    cases e : a j <;> simp [part, e, h]
  constructor
  · rintro ⟨t, ht, rfl⟩
    change (∑ j, part t j) - (∑ j ∈ E, part s j) ∈ H
    have eqOut : (∑ j ∈ E, part s j) = ∑ j ∈ E, part t j := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [part, ht j (Finset.mem_filter.mp hj).2]
    rw [eqTotal, eqOut]
    exact remem t
  · intro h
    have hy : y - total A s ∈ H := by
      convert H.sub_mem h (remem s) using 1
      dsimp [part, E]
      abel
    obtain ⟨t, ht, he⟩ := hf s y hy
    exact ⟨t, ht, (eqTotal t).trans he⟩
