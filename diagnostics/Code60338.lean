import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_60338
open Finset
-- Binary linear forms adapted from pinned L_meta_60342.
section MixedRows

open scoped BigOperators Classical

abbrev mixedDim (n : Nat) := Nat.log2 (n + 1) + 2
abbrev MixedInput (n : Nat) := Fin (mixedDim n) → ZMod 2
private abbrev MixedX (n : Nat) := Finset (Fin n × Bool)

theorem mixedInput_card (n : Nat) :
    Fintype.card (MixedInput n) = 4 * 2 ^ Nat.log2 (n + 1) := by
  rw [Fintype.card_pi_const, ZMod.card]
  change 2 ^ (Nat.log2 (n + 1) + 2) = 4 * 2 ^ Nat.log2 (n + 1)
  rw [pow_add]
  exact Nat.mul_comm _ _

-- A nonempty coordinate mask specifies a nonzero binary linear form.
private noncomputable def mixedMaskEmbedding (n : Nat) :
    Fin n ↪ {s : Finset (Fin (mixedDim n)) // s ≠ ∅} := by
  classical
  apply Classical.choice
  apply Function.Embedding.nonempty_of_card_le
  have hc : Fintype.card {s : Finset (Fin (mixedDim n)) // s ≠ ∅} =
      2 ^ mixedDim n - 1 := by
    simpa only [Fintype.card_finset, Fintype.card_fin, Fintype.card_subtype_eq] using
      (Fintype.card_subtype_compl (fun s : Finset (Fin (mixedDim n)) => s = ∅))
  rw [Fintype.card_fin, hc]
  have hlo : n + 1 < (2 : Nat) ^ (Nat.log2 (n + 1) + 1) := by
    simpa only [Nat.log2_eq_log_two] using
      (Nat.lt_pow_succ_log_self (b := 2) (by decide) (n + 1))
  have hhi : (2 : Nat) ^ (Nat.log2 (n + 1) + 1) ≤ 2 ^ mixedDim n :=
    Nat.pow_le_pow_right (by decide) (by unfold mixedDim; omega)
  omega

private noncomputable def mixedMask (n : Nat) (i : Fin n) : Finset (Fin (mixedDim n)) :=
  (mixedMaskEmbedding n i).val

private theorem mixedMask_nonempty (n : Nat) (i : Fin n) : (mixedMask n i).Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr (mixedMaskEmbedding n i).property

private theorem mixedMask_injective (n : Nat) : Function.Injective (mixedMask n) := fun _ _ h =>
  (mixedMaskEmbedding n).injective (Subtype.ext h)

private def mixedEval {k : Nat} (s : Finset (Fin k)) : (Fin k → ZMod 2) →+ ZMod 2 where
  toFun a := ∑ i ∈ s, a i
  map_zero' := by change (∑ _ ∈ s, (0 : ZMod 2)) = 0; simp
  map_add' a b := by
    change (∑ i ∈ s, (a i + b i)) = (∑ i ∈ s, a i) + (∑ i ∈ s, b i)
    exact Finset.sum_add_distrib

private def mixedSingle {k : Nat} (i : Fin k) (z : ZMod 2) : Fin k → ZMod 2 :=
  fun j => if j = i then z else 0

private theorem mixedEval_single {k : Nat} (s : Finset (Fin k)) (i : Fin k) (z : ZMod 2) :
    mixedEval s (mixedSingle i z) = if i ∈ s then z else 0 := by
  change (∑ j ∈ s, if j = i then z else 0) = _
  by_cases hi : i ∈ s
  · rw [if_pos hi, Finset.sum_eq_single_of_mem i hi (fun j _ hj => by simp [hj])] <;> simp
  · rw [if_neg hi]
    exact Finset.sum_eq_zero (fun j hj => by
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [hji])

private theorem mixedEval_surjective {k : Nat} {s : Finset (Fin k)} (hs : s.Nonempty) :
    Function.Surjective (mixedEval s) := by
  obtain ⟨i, hi⟩ := hs
  intro z
  exact ⟨mixedSingle i z, by rw [mixedEval_single, if_pos hi]⟩

private theorem mixedEval_pair_surjective {k : Nat} {s t : Finset (Fin k)}
    (hs : s.Nonempty) (ht : t.Nonempty) (hst : s ≠ t) :
    Function.Surjective ((mixedEval s).prod (mixedEval t)) := by
  classical
  rintro ⟨a, b⟩
  have hex : (∃ i, i ∈ s ∧ i ∉ t) ∨ (∃ i, i ∈ t ∧ i ∉ s) := by
    by_contra h
    apply hst
    apply Finset.ext
    intro i
    constructor
    · intro hi
      by_contra hj
      exact h (.inl ⟨i, hi, hj⟩)
    · intro hi
      by_contra hj
      exact h (.inr ⟨i, hi, hj⟩)
  rcases hex with ⟨i, his, hit⟩ | ⟨i, hit, his⟩
  · obtain ⟨j, hjt⟩ := ht
    let c : ZMod 2 := if j ∈ s then b else 0
    let x := mixedSingle i (a - c) + mixedSingle j b
    refine ⟨x, Prod.ext ?_ ?_⟩
    · change mixedEval s (mixedSingle i (a - c) + mixedSingle j b) = a
      rw [map_add, mixedEval_single, mixedEval_single, if_pos his]
      exact sub_add_cancel a c
    · change mixedEval t (mixedSingle i (a - c) + mixedSingle j b) = b
      rw [map_add, mixedEval_single, mixedEval_single, if_neg hit, if_pos hjt, zero_add]
  · obtain ⟨j, hjs⟩ := hs
    let c : ZMod 2 := if j ∈ t then a else 0
    let x := mixedSingle i (b - c) + mixedSingle j a
    refine ⟨x, Prod.ext ?_ ?_⟩
    · change mixedEval s (mixedSingle i (b - c) + mixedSingle j a) = a
      rw [map_add, mixedEval_single, mixedEval_single, if_neg his, if_pos hjs, zero_add]
    · change mixedEval t (mixedSingle i (b - c) + mixedSingle j a) = b
      rw [map_add, mixedEval_single, mixedEval_single, if_pos hit]
      exact sub_add_cancel b c

private def mixedFib {A B : Type*} [Fintype A] [DecidableEq B] (f : A → B) (b : B) : Nat :=
  (Finset.univ.filter fun a => f a = b).card

-- Translation by a preimage of the difference identifies any two fibers.
private theorem mixedFib_hom {G H : Type*} [Fintype G] [Fintype H] [DecidableEq H]
    [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (hf : Function.Surjective f) (y : H) :
    mixedFib f y = Fintype.card G / Fintype.card H := by
  classical
  have heq (u v : H) : mixedFib f u = mixedFib f v := by
    obtain ⟨z, hz⟩ := hf (v - u)
    let e : {x : G // f x = u} ≃ {x : G // f x = v} :=
      { toFun := fun x => ⟨z + x.val, by rw [map_add, hz, x.property, sub_add_cancel]⟩
        invFun := fun x => ⟨-z + x.val, by rw [map_add, map_neg, hz, x.property]; abel⟩
        left_inv := fun x => Subtype.ext (by change -z + (z + x.val) = x.val; abel)
        right_inv := fun x => Subtype.ext (by change z + (-z + x.val) = x.val; abel) }
    simpa only [mixedFib, Fintype.card_subtype] using Fintype.card_congr e
  have htotal : (∑ v : H, mixedFib f v) = Fintype.card G := by
    simpa only [mixedFib, Finset.mem_univ, Finset.filter_true, Finset.card_univ] using
      Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset G) (Finset.univ : Finset H) f
  have hm : Fintype.card H * mixedFib f y = Fintype.card G := by
    calc
      Fintype.card H * mixedFib f y = ∑ _v : H, mixedFib f y := by simp [nsmul_eq_mul]
      _ = ∑ v : H, mixedFib f v := Finset.sum_congr rfl (fun v _ => heq y v)
      _ = Fintype.card G := htotal
  rw [← hm, Nat.mul_div_cancel_left _ (Fintype.card_pos_iff.mpr ⟨y⟩)]

private def mixedTag (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem mixedTag_injective : Function.Injective mixedTag := by
  intro a b
  cases a <;> cases b <;> simp [mixedTag]

private theorem mixedTag_surjective : Function.Surjective mixedTag :=
  ((Fintype.bijective_iff_injective_and_card mixedTag).mpr
    ⟨mixedTag_injective, by simp [ZMod.card]⟩).2

noncomputable def codeBit {I : Type} [Fintype I] (u : MixedInput (Fintype.card I)) (i : I) : Bool :=
  decide (mixedEval (mixedMask _ (Fintype.equivFin I i)) u = 1)

noncomputable def shiftBit {I : Type} [Fintype I] [DecidableEq I] (s : Finset I)
    (u : MixedInput (Fintype.card I)) (i : I) : Bool :=
  xor (decide (i ∈ s)) (codeBit u i)

private lemma code_tag {I : Type} [Fintype I] (u : MixedInput (Fintype.card I)) (i : I) :
    mixedTag (codeBit u i) = mixedEval (mixedMask _ (Fintype.equivFin I i)) u := by
  obtain ⟨b,hb⟩ := mixedTag_surjective (mixedEval (mixedMask _ (Fintype.equivFin I i)) u)
  unfold codeBit
  rw [←hb]
  cases b <;> simp [mixedTag]

private lemma shift_eq {I : Type} [Fintype I] [DecidableEq I] (s : Finset I)
    (u : MixedInput (Fintype.card I)) (i : I) (b : Bool) :
    shiftBit s u i = b ↔ mixedEval (mixedMask _ (Fintype.equivFin I i)) u =
      mixedTag (xor (decide (i∈s)) b) := by
  rw [←code_tag,mixedTag_injective.eq_iff]
  unfold shiftBit
  cases decide (i∈s) <;> cases codeBit u i <;> cases b <;> decide

lemma shiftZero {I : Type} [Fintype I] [DecidableEq I] (s : Finset I) (i : I) :
    shiftBit s (0 : MixedInput (Fintype.card I)) i = decide (i∈s) := by
  simp [shiftBit,codeBit]

lemma shiftOne {I : Type} [Fintype I] [DecidableEq I] (s : Finset I) (i : I) (b : Bool) :
    (Finset.univ.filter (fun u : MixedInput (Fintype.card I) => shiftBit s u i = b)).card =
        (4 * 2 ^ Nat.log2 (Fintype.card I+1))/2 := by
  classical
  let f := mixedEval (mixedMask _ (Fintype.equivFin I i))
  let z := mixedTag (xor (decide (i∈s)) b)
  have eq : Finset.univ.filter (fun u : MixedInput (Fintype.card I) => shiftBit s u i = b) =
      Finset.univ.filter (fun u => f u = z) := by
    ext u
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,f,z,shift_eq]
  rw [eq]
  change mixedFib f z = _
  simpa only [mixedInput_card,ZMod.card] using
    mixedFib_hom f (mixedEval_surjective (mixedMask_nonempty _ _)) z

lemma shiftTwo {I : Type} [Fintype I] [DecidableEq I] (s : Finset I)
    (i j : I) (hij : i≠j) (b c : Bool) :
    (Finset.univ.filter (fun u : MixedInput (Fintype.card I) =>
      shiftBit s u i = b ∧ shiftBit s u j = c)).card =
        (4 * 2 ^ Nat.log2 (Fintype.card I+1))/4 := by
  classical
  let f := (mixedEval (mixedMask _ (Fintype.equivFin I i))).prod
    (mixedEval (mixedMask _ (Fintype.equivFin I j)))
  let z := (mixedTag (xor (decide (i∈s)) b),mixedTag (xor (decide (j∈s)) c))
  have eq : Finset.univ.filter (fun u : MixedInput (Fintype.card I) =>
      shiftBit s u i = b ∧ shiftBit s u j = c) = Finset.univ.filter (fun u => f u = z) := by
    ext u
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,f,z,shift_eq,AddMonoidHom.prod_apply,Prod.mk.injEq]
  rw [eq]
  change mixedFib f z = _
  have surj : Function.Surjective f := mixedEval_pair_surjective
    (mixedMask_nonempty _ _) (mixedMask_nonempty _ _)
      (fun h => hij ((Fintype.equivFin I).injective (mixedMask_injective _ h)))
  simpa only [mixedInput_card,Fintype.card_prod,ZMod.card,show 2*2=4 from rfl] using mixedFib_hom f surj z

end MixedRows
end PEqualNP.Outside.L_meta_60338
