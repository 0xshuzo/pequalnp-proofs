import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2450_aux

open Polynomial

variable {n p : ℕ}

/-- the word as a polynomial over ZMod p, letter x the coefficient of X ^ x -/
noncomputable def poly (p : ℕ) (w : Fin (n + 1) → Fin 3) : (ZMod p)[X] :=
  ∑ x : Fin (n + 1), C (((w x).val : ℕ) : ZMod p) * X ^ x.val

lemma eval_poly (a : ℕ) (w : Fin (n + 1) → Fin 3) :
    (poly p w).eval (a : ZMod p) = (((∑ x : Fin (n + 1), (w x).val * a ^ x.val : ℕ)) : ZMod p) := by
  simp [poly, eval_finsetSum]

lemma tag_eq_iff (a : ℕ) (w1 w2 : Fin (n + 1) → Fin 3) :
    (∑ x : Fin (n + 1), (w1 x).val * a ^ x.val) % p = (∑ x : Fin (n + 1), (w2 x).val * a ^ x.val) % p ↔
      (poly p w1 - poly p w2).eval (a : ZMod p) = 0 := by
  rw [eval_sub, eval_poly, eval_poly, sub_eq_zero, ZMod.natCast_eq_natCast_iff']

lemma coeff_poly (w : Fin (n + 1) → Fin 3) (x : Fin (n + 1)) :
    (poly p w).coeff x.val = (((w x).val : ℕ) : ZMod p) := by
  simp only [poly, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hyx
    have : x.val ≠ y.val := fun h => hyx (Fin.ext h).symm
    simp [this]
  · simp

lemma poly_sub_ne (hp2 : 2 < p) (w1 w2 : Fin (n + 1) → Fin 3) (h : w1 ≠ w2) :
    poly p w1 - poly p w2 ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x, w1 x ≠ w2 x := by
    by_contra hc; push_neg at hc; exact h (funext hc)
  intro h0
  have := congrArg (fun q => q.coeff x.val) h0
  simp only [coeff_sub, coeff_poly, coeff_zero, sub_eq_zero] at this
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  exact hx (Fin.ext this)

lemma natDegree_poly_sub (w1 w2 : Fin (n + 1) → Fin 3) : (poly p w1 - poly p w2).natDegree ≤ n := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_) <;>
  · apply natDegree_sum_le_of_forall_le
    intro x _
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

lemma roots_card (hp : p.Prime) (hp2 : 2 < p) (w1 w2 : Fin (n + 1) → Fin 3) (h : w1 ≠ w2) :
    (Finset.univ.filter (fun a : Fin p => (poly p w1 - poly p w2).eval ((a.val : ℕ) : ZMod p) = 0)).card ≤ n := by
  haveI := Fact.mk hp
  set d := poly p w1 - poly p w2
  have hd : d ≠ 0 := poly_sub_ne hp2 w1 w2 h
  have hsub : (Finset.univ.filter (fun a : Fin p => d.eval ((a.val : ℕ) : ZMod p) = 0)).image
      (fun a : Fin p => ((a.val : ℕ) : ZMod p)) ⊆ d.roots.toFinset := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
    rw [Multiset.mem_toFinset, mem_roots hd]
    exact (Finset.mem_filter.1 ha).2
  have hinj : Set.InjOn (fun a : Fin p => ((a.val : ℕ) : ZMod p))
      (Finset.univ.filter (fun a : Fin p => d.eval ((a.val : ℕ) : ZMod p) = 0) : Set (Fin p)) := by
    intro a _ b _ e
    simp only at e
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at e
    exact Fin.ext e
  calc _ = ((Finset.univ.filter (fun a : Fin p => d.eval ((a.val : ℕ) : ZMod p) = 0)).image
          (fun a : Fin p => ((a.val : ℕ) : ZMod p))).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ d.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ d.roots.card := Multiset.toFinset_card_le _
    _ ≤ d.natDegree := card_roots' d
    _ ≤ n := natDegree_poly_sub w1 w2

end PEqualNP.Outside.L_lib_2450_aux

open PEqualNP.Outside.L_lib_2450_aux in
theorem PEqualNP.Outside.L_lib_2450 :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ s n p : Nat, Nat.Prime p → 2 < p →
    let J := Fin s
    let X := Fin (n+1)
    let W := X → Fin 3
    let tag := fun (a : Fin p) (w : W) => (∑ x : X, (w x).val * a.val ^ x.val) % p
    ∀ L R : J → Finset W,
      let seen := fun (S : Finset W) (a : Fin p) (b : Nat) (x : X) (z : Fin 3) =>
        ∃ w ∈ S, tag a w = b ∧ w x = z
      let fits := fun (a : Fin p) (j : J) (u v : W) =>
        tag a u = tag a v ∧ ∀ x : X,
          seen (L j) a (tag a u) x (v x) ∧ seen (R j) a (tag a v) x (u x)
      let bad := Finset.univ.filter (fun a : Fin p =>
        ∃ j : J, ∃ u ∈ L j, ∃ v ∈ R j, u ≠ v ∧ fits a j u v)
      let bound := n * ∑ j : J, Nat.choose (min (L j).card (R j).card) 2
      bad.card ≤ bound ∧ (bound < p → ∀ P : (J → W) → (J → W) → Prop,
        ((∃ w : J → W, P w w ∧ ∀ j, w j ∈ L j ∧ w j ∈ R j) ↔
         ∀ a : Fin p, ∃ u v : J → W, P u v ∧
           ∀ j, u j ∈ L j ∧ v j ∈ R j ∧ fits a j (u j) (v j))) := by
  intro s n p hp hp2
  dsimp only
  intro L R
  classical
  -- the tag as a function of the residue
  let tg : Fin p → (Fin (n + 1) → Fin 3) → ℕ := fun a w => (∑ x : Fin (n + 1), (w x).val * a.val ^ x.val) % p
  -- the smaller side of each boundary
  let Sm : Fin s → Finset (Fin (n + 1) → Fin 3) := fun j => if (L j).card ≤ (R j).card then L j else R j
  have hSm : ∀ j, (Sm j).card = min (L j).card (R j).card := by
    intro j; simp only [Sm]; split_ifs with h <;> omega
  -- residues where two distinct words of a pair set share a tag
  let B : Finset (Fin (n + 1) → Fin 3) → Finset (Fin p) := fun T =>
    Finset.univ.filter (fun a => ∃ w1 ∈ T, ∃ w2 ∈ T, w1 ≠ w2 ∧ tg a w1 = tg a w2)
  have hBcard : ∀ T : Finset (Fin (n + 1) → Fin 3), T.card = 2 → (B T).card ≤ n := by
    intro T hT
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hT
    calc (B {x, y}).card ≤ (Finset.univ.filter (fun a : Fin p =>
          (poly p x - poly p y).eval ((a.val : ℕ) : ZMod p) = 0)).card := by
          apply Finset.card_le_card
          intro a ha
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton] at ha ⊢
          obtain ⟨w1, h1, w2, h2, hne, he⟩ := ha
          have he' := (tag_eq_iff a.val w1 w2).1 he
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact absurd rfl hne
          · exact he'
          · rw [← neg_sub, Polynomial.eval_neg, neg_eq_zero]; exact he'
          · exact absurd rfl hne
      _ ≤ n := roots_card hp hp2 x y hxy
  -- a residue that lets a distinct pair fit has a repeated tag on the smaller side
  have hkey : ∀ a : Fin p, (∃ j : Fin s, ∃ u ∈ L j, ∃ v ∈ R j, u ≠ v ∧ tg a u = tg a v ∧ ∀ x : Fin (n + 1),
      (∃ w ∈ L j, tg a w = tg a u ∧ w x = v x) ∧ (∃ w ∈ R j, tg a w = tg a v ∧ w x = u x)) →
      ∃ j : Fin s, ∃ T ∈ (Sm j).powersetCard 2, a ∈ B T := by
    rintro a ⟨j, u, hu, v, hv, huv, htag, hx⟩
    refine ⟨j, ?_⟩
    by_cases hc : (L j).card ≤ (R j).card
    · have hS : Sm j = L j := by simp [Sm, hc]
      obtain ⟨w, hw, hwu, hwt⟩ : ∃ w ∈ L j, w ≠ u ∧ tg a w = tg a u := by
        by_contra hno
        push_neg at hno
        apply huv
        funext x
        obtain ⟨w, hw, hwt, hwx⟩ := (hx x).1
        by_cases e : w = u
        · rw [← e, hwx]
        · exact absurd hwt (hno w hw e)
      refine ⟨{u, w}, ?_, ?_⟩
      · rw [hS, Finset.mem_powersetCard]
        refine ⟨?_, Finset.card_pair hwu.symm⟩
        intro z hz; rcases Finset.mem_insert.1 hz with rfl | hz
        · exact hu
        · rw [Finset.mem_singleton.1 hz]; exact hw
      · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨u, by simp, w, by simp, hwu.symm, hwt.symm⟩
    · have hS : Sm j = R j := by simp [Sm, hc]
      obtain ⟨w, hw, hwv, hwt⟩ : ∃ w ∈ R j, w ≠ v ∧ tg a w = tg a v := by
        by_contra hno
        push_neg at hno
        apply huv
        funext x
        obtain ⟨w, hw, hwt, hwx⟩ := (hx x).2
        by_cases e : w = v
        · rw [← hwx, e]
        · exact absurd hwt (hno w hw e)
      refine ⟨{v, w}, ?_, ?_⟩
      · rw [hS, Finset.mem_powersetCard]
        refine ⟨?_, Finset.card_pair hwv.symm⟩
        intro z hz; rcases Finset.mem_insert.1 hz with rfl | hz
        · exact hv
        · rw [Finset.mem_singleton.1 hz]; exact hw
      · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨v, by simp, w, by simp, hwv.symm, hwt.symm⟩
  have hbad : (Finset.univ.filter (fun a : Fin p => ∃ j : Fin s, ∃ u ∈ L j, ∃ v ∈ R j, u ≠ v ∧
      tg a u = tg a v ∧ ∀ x : Fin (n + 1),
        (∃ w ∈ L j, tg a w = tg a u ∧ w x = v x) ∧ (∃ w ∈ R j, tg a w = tg a v ∧ w x = u x))).card ≤
      n * ∑ j : Fin s, Nat.choose (min (L j).card (R j).card) 2 := by
    calc _ ≤ (Finset.univ.biUnion (fun j : Fin s => ((Sm j).powersetCard 2).biUnion B)).card := by
          apply Finset.card_le_card
          intro a ha
          obtain ⟨j, T, hT, haT⟩ := hkey a (Finset.mem_filter.1 ha).2
          exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨T, hT, haT⟩⟩
      _ ≤ ∑ j : Fin s, (((Sm j).powersetCard 2).biUnion B).card := Finset.card_biUnion_le
      _ ≤ ∑ j : Fin s, ∑ T ∈ (Sm j).powersetCard 2, (B T).card :=
          Finset.sum_le_sum (fun j _ => Finset.card_biUnion_le)
      _ ≤ ∑ j : Fin s, ∑ T ∈ (Sm j).powersetCard 2, n := by
          apply Finset.sum_le_sum; intro j _
          apply Finset.sum_le_sum; intro T hT
          exact hBcard T (Finset.mem_powersetCard.1 hT).2
      _ = n * ∑ j : Fin s, Nat.choose (min (L j).card (R j).card) 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_const, Finset.card_powersetCard, hSm, smul_eq_mul, mul_comm]
  refine ⟨?_, ?_⟩
  · convert hbad using 3
  · intro hlt P
    constructor
    · rintro ⟨w, hP, hw⟩ a
      exact ⟨w, w, hP, fun j => ⟨(hw j).1, (hw j).2, rfl, fun x =>
        ⟨⟨w j, (hw j).1, rfl, rfl⟩, ⟨w j, (hw j).2, rfl, rfl⟩⟩⟩⟩
    · intro h
      obtain ⟨a, -, ha⟩ : ∃ a ∈ (Finset.univ : Finset (Fin p)), a ∉ Finset.univ.filter (fun a : Fin p =>
          ∃ j : Fin s, ∃ u ∈ L j, ∃ v ∈ R j, u ≠ v ∧ tg a u = tg a v ∧ ∀ x : Fin (n + 1),
            (∃ w ∈ L j, tg a w = tg a u ∧ w x = v x) ∧ (∃ w ∈ R j, tg a w = tg a v ∧ w x = u x)) := by
        apply Finset.exists_mem_notMem_of_card_lt_card
        rw [Finset.card_univ, Fintype.card_fin]
        exact lt_of_le_of_lt hbad (by rw [mul_comm] at hlt ⊢; exact hlt)
      obtain ⟨u, v, hP, huv⟩ := h a
      have heq : u = v := by
        funext j
        by_contra hne
        apply ha
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, j, u j, (huv j).1, v j, (huv j).2.1, hne, (huv j).2.2.1, fun x =>
          ⟨(huv j).2.2.2 x |>.1, (huv j).2.2.2 x |>.2⟩⟩
      subst heq
      exact ⟨u, hP, fun j => ⟨(huv j).1, (huv j).2.1⟩⟩
