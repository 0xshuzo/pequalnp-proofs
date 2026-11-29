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


open Finset
open scoped BigOperators
noncomputable section

def atomW {X : Type*} [DecidableEq X] (point x : X) : ℕ := if point=x then 1 else 0
def valW {X : Type*} [Fintype X] (w f : X → ℕ) := ∑ x, w x * f x
def blockW {Ω X : Type*} [Fintype Ω] [DecidableEq X] (row : Ω → X) (mult : Ω → ℕ) :=
  fun x => ∑ u, mult u * atomW (row u) x

lemma atomVal {X : Type*} [Fintype X] [DecidableEq X] (p : X) (f : X → ℕ) :
    valW (atomW p) f = f p := by
  classical
  unfold valW atomW
  simp [ite_mul]

lemma blockVal {Ω X : Type*} [Fintype Ω] [Fintype X] [DecidableEq X] (row : Ω → X)
    (mult : Ω → ℕ) (f : X → ℕ) :
    valW (blockW row mult) f = ∑ u, mult u * f (row u) := by
  classical
  unfold valW blockW
  simp only [Finset.sum_mul, Nat.mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [←Finset.mul_sum]
  exact congrArg (mult u * ·) (atomVal (row u) f)

lemma plusVal {X : Type*} [Fintype X] (f u v : X → ℕ) :
    valW (fun x => u x+v x) f = valW u f+valW v f := by
  simp [valW,Nat.add_mul,Finset.sum_add_distrib]

lemma scaleVal {X : Type*} [Fintype X] (f u : X → ℕ) (r : ℕ) :
    valW (fun x => r*u x) f = r*valW u f := by
  simp [valW,Finset.mul_sum,Nat.mul_assoc]

lemma sumVal {J X : Type*} [Fintype J] [Fintype X] (f : X → ℕ) (w : J → X → ℕ) :
    valW (fun x => ∑ j, w j x) f = ∑ j, valW (w j) f := by
  simp only [valW,Finset.sum_mul]
  rw [Finset.sum_comm]

def reserveCell {Ω X : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq X]
    (B : ℕ) (zero : Ω) (r r12 r13 r23 : Ω → X) (s1 s2 s3 : X) : X → ℕ :=
  let del := fun v : Ω => if v=zero then 0 else 1
  fun x => (B-4)*blockW r (fun _ => 1) x +
    blockW r del x+blockW r12 del x+blockW r13 del x+blockW r23 del x+
    atomW s1 x+atomW s2 x+atomW s3 x

lemma reserveMoment {Ω X : Type*} [Fintype Ω] [Fintype X] [DecidableEq Ω] [DecidableEq X]
    (B : ℕ) (hB : 4 ≤ B) (z : Ω) (r r12 r13 r23 : Ω → X)
    (s1 s2 s3 trip : X) (f : X → ℕ) (H : ℕ)
    (a0 : (∑ v, f (r v))=H) (a12 : (∑ v, f (r12 v))=H)
    (a13 : (∑ v, f (r13 v))=H) (a23 : (∑ v, f (r23 v))=H)
    (cube : f (r z)+f (r12 z)+f (r13 z)+f (r23 z) = f s1+f s2+f s3+f trip) :
    valW (reserveCell B z r r12 r13 r23 s1 s2 s3) f + f trip = B * H := by
  classical
  let del := fun v : Ω => if v=z then 0 else 1
  have restore (R : Ω → X) : valW (blockW R del) f + f (R z) = ∑ v, f (R v) := by
    rw [blockVal]
    have eq : (∑ v, (if v=z then f (R v) else 0))=f (R z) := by simp
    rw [←eq, ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : v=z <;> simp [del,h]
  have h0 := restore r
  have h12 := restore r12
  have h13 := restore r13
  have h23 := restore r23
  rw [a0] at h0
  rw [a12] at h12
  rw [a13] at h13
  rw [a23] at h23
  change valW (fun x => (B-4)*blockW r (fun _ => 1) x +
    blockW r del x+blockW r12 del x+blockW r13 del x+blockW r23 del x+
    atomW s1 x+atomW s2 x+atomW s3 x) f + f trip = _
  simp only [plusVal,scaleVal,atomVal,blockVal,one_mul,a0] at *
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hB
  rw [ht]
  simp only [Nat.add_sub_cancel_left,Nat.add_mul]
  omega

def smallSeeds (I : Type*) [Fintype I] [DecidableEq I] : Finset (Finset I) :=
  ({∅} ∪ Finset.univ.image (fun i : I => ({i} : Finset I))) ∪
    Finset.univ.powersetCard 2

lemma smallCard (I : Type*) [Fintype I] [DecidableEq I] :
    (smallSeeds I).card ≤ 1+Fintype.card I+(Fintype.card I).choose 2 := by
  classical
  unfold smallSeeds
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add
  · apply (Finset.card_union_le _ _).trans
    simpa using Nat.add_le_add_left (Finset.card_image_le (s := Finset.univ) (f := fun i : I => ({i} : Finset I))) 1
  · simp

lemma pairSeed {I : Type*} [Fintype I] [DecidableEq I] (i j : I) (h : i ≠ j) :
    ({i,j} : Finset I) ∈ smallSeeds I := by
  classical
  apply Finset.mem_union_right
  simp [Finset.mem_powersetCard,h]

end

abbrev PairRow (I : Type) := Finset (I × Bool)

def bitsRow {I : Type} [Fintype I] [DecidableEq I] (f : I → Bool) : PairRow I :=
  univ.filter (fun v => v.2=f v.1)

lemma bitAt {I : Type} [Fintype I] [DecidableEq I] (f : I → Bool) (i : I) :
    decide ((i,true)∈bitsRow f) = f i := by
  cases h : f i <;> simp [bitsRow,h]

noncomputable def chart {I : Type} [Fintype I] [DecidableEq I] (s : Finset I)
  (u : MixedInput (Fintype.card I)) : PairRow I := bitsRow (shiftBit s u)

inductive Test2 (I : Type) where
  | total
  | one (i : I)
  | two (i j : I) (different : i≠j)

def Test2.evaluate {I : Type} (q : Test2 I) (f : I → Bool) : ℕ :=
  match q with
  | .total => 1
  | .one i => if f i then 1 else 0
  | .two i j _ => if f i && f j then 1 else 0

def Test2.valAt {I : Type} [DecidableEq I] (q : Test2 I) (x : PairRow I) : ℕ :=
  q.evaluate fun i => decide ((i,true) ∈x)

def Test2.price {I : Type} [Fintype I] (q : Test2 I) : ℕ :=
  let Q := 4 * 2 ^ Nat.log2 (Fintype.card I+1)
  match q with | .total => Q | .one _ => Q/2 | .two _ _ _ => Q/4

lemma bitsEval {I : Type} [Fintype I] [DecidableEq I] (q : Test2 I) (f : I → Bool) :
    q.valAt (bitsRow f) = q.evaluate f := by simp only [Test2.valAt,bitAt]

lemma boolSumCard {U : Type*} [Fintype U] (b : U → Bool) :
    (∑ u, if b u then 1 else 0) = (univ.filter (fun u => b u=true)).card := by
  classical
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : b u=true <;> simp [h]

lemma chartPrice {I : Type} [Fintype I] [DecidableEq I] (s : Finset I) (q : Test2 I) :
    (∑ u, q.valAt (chart s u)) = q.price := by
  classical
  simp only [chart,bitsEval]
  cases q with
  | total => simpa [Test2.evaluate, Test2.price] using mixedInput_card (Fintype.card I)
  | one i =>
    change (∑ u, if shiftBit s u i then 1 else 0) = _
    rw [boolSumCard]
    exact shiftOne s i true
  | two i j h =>
    change (∑ u, if shiftBit s u i && shiftBit s u j then 1 else 0) = _
    rw [boolSumCard]
    trans (univ.filter (fun u => shiftBit s u i=true ∧ shiftBit s u j=true)).card
    · congr 1
      ext u
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Bool.and_eq_true_iff]
    · exact shiftTwo s i j h true true

noncomputable def boards {I : Type} [Fintype I] [DecidableEq I] : Finset (PairRow I) :=
  (smallSeeds I).biUnion (fun s => univ.image (chart s))

lemma boardMem {I : Type} [Fintype I] [DecidableEq I] (s : Finset I) (hs : s ∈ smallSeeds I)
    (u : MixedInput (Fintype.card I)) : chart s u ∈ boards := by
  exact Finset.mem_biUnion.mpr ⟨s,hs, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

lemma boardSize (I : Type) [Fintype I] [DecidableEq I] :
    (boards (I := I)).card ≤ (4*2^Nat.log2 (Fintype.card I+1)) *
        (1+Fintype.card I+(Fintype.card I).choose 2) := by
  classical
  let Q := 4*2^Nat.log2 (Fintype.card I+1)
  calc
    (boards (I := I)).card ≤ ∑ s ∈ smallSeeds I, (univ.image (chart s)).card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ smallSeeds I, Q := Finset.sum_le_sum (fun s _ => by
      simpa only [Finset.card_univ,mixedInput_card,Q] using (Finset.card_image_le (s := Finset.univ) (f := chart s)))
    _ = Q*(smallSeeds I).card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left Q (smallCard I)



section
variable {I : Type*} [DecidableEq I]

def select3 (a b c x : I) (i j k : Bool) : Bool :=
  if x=a then i else if x=b then j else if x=c then k else false

def localTest (a b c u v : I) (F : Bool → Bool → ℕ) (i j k : Bool) : ℕ :=
  F (select3 a b c u i j k) (select3 a b c v i j k)

lemma cubeBalance (a b c u v : I) (F : Bool → Bool → ℕ) :
    let h := localTest a b c u v F
    h false false false + h true true false + h true false true + h false true true =
      h true false false + h false true false + h false false true + h true true true := by
  let slot (x : I) : Fin 4 := if x=a then 0 else if x=b then 1 else if x=c then 2 else 3
  let read (v : Fin 4) (i j k : Bool) := if v=0 then i else if v=1 then j else if v=2 then k else false
  have hv (x : I) (i j k : Bool) : select3 a b c x i j k = read (slot x) i j k := by
    by_cases ea : x=a
    · simp [select3,slot,read,ea]
    · by_cases eb : x=b
      · simp only [select3,slot,if_neg ea,if_pos eb]; simp [read]
      · by_cases ec : x=c <;> simp only [select3,slot,if_neg ea,if_neg eb] <;> simp [read,ec]
  have any (ru rv : Fin 4) :
      let g := fun i j k => F (read ru i j k) (read rv i j k)
      g false false false+g true true false+g true false true+g false true true =
        g true false false+g false true false+g false false true+g true true true := by
    fin_cases ru <;> fin_cases rv <;> norm_num [read] <;> omega
  simpa only [localTest,hv] using any (slot u) (slot v)

end

section
variable {I Ω : Type*} [Fintype Ω] [DecidableEq Ω]
open Finset
open scoped BigOperators

def rowFlip [DecidableEq I] (s : Finset I) (r : I → Bool) (x : I) : Bool :=
  xor (decide (x ∈ s)) (r x)

lemma oneDeleted (R : Ω → ℕ) (z : Ω) :
    (∑ i, if i=z then 0 else R i) + R z = ∑ i, R i := by
  classical
  have eq : (∑ i, if i=z then R i else 0) = R z := by simp
  rw [←eq, ←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by by_cases h : i=z <;> simp [h])

lemma restoreFour (R Z U V : Ω → ℕ) (z : Ω) (f1 f2 f3 f4 : ℕ)
    (mom : R z+Z z+U z+V z=f1+f2+f3+f4) :
    (∑ i, if i=z then 0 else R i) + (∑ i, if i=z then 0 else Z i) +
    (∑ i, if i=z then 0 else U i) + (∑ i, if i=z then 0 else V i) +
    f1+f2+f3+f4 = (∑ i, R i)+(∑ i, Z i)+(∑ i, U i)+(∑ i, V i) := by
  have hR := oneDeleted R z
  have hZ := oneDeleted Z z
  have hU := oneDeleted U z
  have hV := oneDeleted V z
  omega
end


open Finset
open scoped BigOperators
noncomputable section

abbrev Labels (a c d : ℕ) := Sum (Fin a) (Sum (Fin c) (Fin d))
abbrev Row (a c d : ℕ) := Finset (Labels a c d × Bool)
abbrev Cells (a c d : ℕ) := Fin a × Fin c × Fin d
variable {a c d : ℕ}

def tri (p : Cells a c d) : Row a c d := by
  classical
  let s : Finset (Labels a c d) := {Sum.inl p.1, Sum.inr (Sum.inl p.2.1), Sum.inr (Sum.inr p.2.2)}
  exact Finset.univ.filter (fun v => v.2 = decide (v.1 ∈ s))

@[simp] lemma triLeft (p : Cells a c d) (i : Fin a) :
    (Sum.inl i,true) ∈ tri p ↔ i=p.1 := by classical simp [tri]
@[simp] lemma triMid (p : Cells a c d) (j : Fin c) :
    (Sum.inr (Sum.inl j),true) ∈ tri p ↔ j=p.2.1 := by classical simp [tri]
@[simp] lemma triRight (p : Cells a c d) (k : Fin d) :
    (Sum.inr (Sum.inr k),true) ∈ tri p ↔ k=p.2.2 := by classical simp [tri]
@[simp] lemma triPair (p : Cells a c d) (i : Labels a c d) :
    (i,false) ∈ tri p ↔ (i,true) ∉ tri p := by
  classical
  simp [tri]

lemma triInj : Function.Injective (@tri a c d) := by
  intro p q h
  have hL : (Sum.inl p.1,true) ∈ tri q := h ▸ (triLeft p p.1).2 rfl
  have hM : (Sum.inr (Sum.inl p.2.1),true) ∈ tri q := h ▸ (triMid p p.2.1).2 rfl
  have hR : (Sum.inr (Sum.inr p.2.2),true) ∈ tri q := h ▸ (triRight p p.2.2).2 rfl
  exact Prod.ext ((triLeft _ _).1 hL) (Prod.ext ((triMid _ _).1 hM) ((triRight _ _).1 hR))

lemma triRecover (x : Row a c d)
    (mix : ∀ i, (i,false) ∈ x ↔ (i,true) ∉ x)
    (L : ∃! i : Fin a, (Sum.inl i,true) ∈ x)
    (M : ∃! j : Fin c, (Sum.inr (Sum.inl j),true) ∈ x)
    (R : ∃! k : Fin d, (Sum.inr (Sum.inr k),true) ∈ x) :
    ∃ p : Cells a c d, tri p=x := by
  obtain ⟨i,hi,ui⟩ := L
  obtain ⟨j,hj,uj⟩ := M
  obtain ⟨k,hk,uk⟩ := R
  let p : Cells a c d := (i,j,k)
  have ht (l : Labels a c d) : (l,true) ∈ tri p ↔ (l,true) ∈ x := by
    rcases l with v | v
    · exact (triLeft p v).trans ⟨fun h => h.symm ▸ hi,ui v⟩
    · rcases v with v | v
      · exact (triMid p v).trans ⟨fun h => h.symm ▸ hj,uj v⟩
      · exact (triRight p v).trans ⟨fun h => h.symm ▸ hk,uk v⟩
  refine ⟨p,?_⟩
  ext ⟨l,b⟩
  cases b with
  | false => exact (triPair p l).trans ((not_congr (ht l)).trans (mix l).symm)
  | true => exact ht l

def push {J X : Type*} [Fintype J] (f : J → X) (w : J → ℕ) (x : X) : ℕ := by
  classical exact ∑ i, if f i=x then w i else 0

lemma pushRecover {J X : Type*} [Fintype J] (f : J → X) (hf : Function.Injective f)
    (w : X → ℕ) (hs : ∀ x, 0 < w x → ∃ i, f i=x) :
    w = push f (w ∘ f) := by
  classical
  funext x
  by_cases h : ∃ i, f i=x
  · obtain ⟨i,rfl⟩ := h
    unfold push
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [show f j ≠ f i from fun e => hji (hf e)]
    · simp
  · have hw : w x = 0 := by by_contra hn; exact h (hs x (Nat.pos_of_ne_zero hn))
    simp [push,hw,show ∀ i, f i ≠ x from fun i e => h ⟨i,e⟩]

lemma pushTest {J X : Type*} [Fintype J] [Fintype X] (f : J → X) (w : J → ℕ)
    (P : X → Prop) [DecidablePred P] :
    (∑ x, if P x then push f w x else 0) = ∑ i, if P (f i) then w i else 0 := by
  classical
  have norm (x : X) : (if P x then push f w x else 0) =
      ∑ i, if f i=x then (if P x then w i else 0) else 0 := by
    by_cases h : P x <;> simp [push,h]
  simp_rw [norm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (f i)]
  · simp
  · intro x _ h
    simp [Ne.symm h]
  · simp

end

noncomputable section
variable {Ω J X : Type*} [Fintype Ω] [Fintype J] [Fintype X]
  [DecidableEq Ω] [DecidableEq X]

def backW (S M : ℕ) (z : Ω) (r : Ω → X) (p q v : J → Ω → X)
    (s t u : J → X) (table : J → ℕ) : X → ℕ := fun x =>
  S*blockW r (fun _ => 1) x + ∑ j, table j * reserveCell M z r (p j) (q j) (v j) (s j) (t j) (u j) x

lemma tokenVal (y : J → X) (T : J → ℕ) (f : X → ℕ) :
    valW (blockW y T) f = ∑ j, T j * f (y j) := blockVal y T f

lemma backMoment (S M b : ℕ) (hM : 4 ≤ M) (z : Ω) (r : Ω → X) (p q v : J → Ω → X)
    (s t u triple : J → X) (table : J → ℕ) (total : (∑ j, table j) = b)
    (f : X → ℕ) (H : ℕ) (hr : (∑ k, f (r k))=H)
    (hp : ∀ j, (∑ k, f (p j k))=H) (hq : ∀ j, (∑ k, f (q j k))=H)
    (hv : ∀ j, (∑ k, f (v j k))=H)
    (cube : ∀ j, f (r z)+f (p j z)+f (q j z)+f (v j z) =
      f (s j)+f (t j)+f (u j)+f (triple j)) :
    valW (fun x => backW S M z r p q v s t u table x + blockW triple table x) f = (S+b*M)*H := by
  classical
  have ht (j : J) := reserveMoment M hM z r (p j) (q j) (v j) (s j) (t j) (u j) (triple j) f H hr (hp j) (hq j) (hv j) (cube j)
  simp only [plusVal,backW,scaleVal,sumVal,blockVal,one_mul,hr]
  rw [Nat.add_assoc,←Finset.sum_add_distrib]
  simp_rw [←Nat.mul_add,ht]
  rw [←Finset.sum_mul,total]
  ring

lemma atomOutside (G : Finset X) (p : X) (h : p∈G) {x : X} (hx : x∉G) :
    atomW p x=0 := by
  have hn : p≠x := fun eq => hx (eq ▸ h)
  simp [atomW,hn]

lemma blockOutside (G : Finset X) (row : Ω → X) (h : ∀ k, row k∈G)
    (mult : Ω → ℕ) {x : X} (hx : x∉G) : blockW row mult x=0 := by
  classical
  unfold blockW
  exact Finset.sum_eq_zero fun k _ => by rw [atomOutside G _ (h k) hx, Nat.mul_zero]

lemma backOutside (G : Finset X) (S M : ℕ) (z : Ω) (r : Ω → X) (p q v : J → Ω → X)
    (s t u : J → X) (T : J → ℕ) (rG : ∀ k, r k∈G)
    (pG : ∀ j k, p j k∈G) (qG : ∀ j k, q j k∈G) (vG : ∀ j k, v j k∈G)
    (sG : ∀ j, s j∈G) (tG : ∀ j, t j∈G) (uG : ∀ j, u j∈G)
    {x : X} (hx : x∉G) : backW S M z r p q v s t u T x=0 := by
  classical
  have jr (j : J) : reserveCell M z r (p j) (q j) (v j) (s j) (t j) (u j) x=0 := by
    simp [reserveCell, blockOutside G r rG _ hx,blockOutside G (p j) (pG j) _ hx,
      blockOutside G (q j) (qG j) _ hx,blockOutside G (v j) (vG j) _ hx,
      atomOutside G _ (sG j) hx,atomOutside G _ (tG j) hx,atomOutside G _ (uG j) hx]
  simp [backW,blockOutside G r rG _ hx,jr]

end

noncomputable section
open Finset
variable {a c d : ℕ}

def marks (p : Cells a c d) (x y z : Bool) : Finset (Labels a c d) :=
  (if x then {Sum.inl p.1} else ∅) ∪
   ((if y then {Sum.inr (Sum.inl p.2.1)} else ∅) ∪ (if z then {Sum.inr (Sum.inr p.2.2)} else ∅))

def markRow (p : Cells a c d) (x y z : Bool) : Row a c d :=
  bitsRow (fun l => decide (l ∈ marks p x y z))

lemma markTri (p : Cells a c d) : markRow p true true true = tri p := by
  classical
  ext l
  simp [marks,markRow,bitsRow,tri]

lemma chart_zero (s : Finset (Labels a c d)) :
    chart s 0 = bitsRow (fun l => decide (l∈s)) := by
  unfold chart
  congr 1
  funext l
  exact shiftZero s l

lemma markSelect (p : Cells a c d) (l : Labels a c d) (x y z : Bool) :
    decide (l∈marks p x y z) =
      select3 (Sum.inl p.1) (Sum.inr (Sum.inl p.2.1)) (Sum.inr (Sum.inr p.2.2)) l x y z := by
  rcases l with i | (j | k)
  · by_cases hi : i=p.1 <;> cases x <;> cases y <;> cases z <;> simp [marks,select3,hi]
  · by_cases hj : j=p.2.1 <;> cases x <;> cases y <;> cases z <;> simp [marks,select3,hj]
  · by_cases hk : k=p.2.2 <;> cases x <;> cases y <;> cases z <;> simp [marks,select3,hk]

lemma marksCube (p : Cells a c d) (q : Test2 (Labels a c d)) :
    let h := fun x y z => q.valAt (markRow p x y z)
    h false false false + h true true false + h true false true + h false true true =
      h true false false + h false true false + h false false true + h true true true := by
  dsimp only
  simp only [markRow,bitsEval]
  cases q with
  | total => rfl
  | one i =>
    simpa only [Test2.evaluate,markSelect,localTest] using
      cubeBalance (Sum.inl p.1) (Sum.inr (Sum.inl p.2.1)) (Sum.inr (Sum.inr p.2.2))
        i i (fun b _ => if b then 1 else 0)
  | two i j ne =>
    simpa only [Test2.evaluate,markSelect,localTest] using
      cubeBalance (Sum.inl p.1) (Sum.inr (Sum.inl p.2.1)) (Sum.inr (Sum.inr p.2.2))
        i j (fun b c => if b && c then 1 else 0)

lemma emptySeed (I : Type) [Fintype I] [DecidableEq I] : ∅ ∈ smallSeeds I := by
  simp [smallSeeds]
lemma singletonSeed {I : Type} [Fintype I] [DecidableEq I] (i : I) : {i} ∈ smallSeeds I := by
  apply Finset.mem_union_left
  apply Finset.mem_union_right
  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

def backTable (S M : ℕ) (T : Cells a c d → ℕ) : Row a c d → ℕ :=
  backW S M 0 (chart ∅) (fun p => chart (marks p true true false))
    (fun p => chart (marks p true false true)) (fun p => chart (marks p false true true))
    (fun p => markRow p true false false) (fun p => markRow p false true false)
    (fun p => markRow p false false true) T

lemma balancedTable (S M b : ℕ) (hM : 4 ≤ M) (T : Cells a c d → ℕ)
    (totalT : (∑ p,T p)=b) (q : Test2 (Labels a c d)) :
    valW (fun x => backTable S M T x + blockW tri T x) q.valAt = (S+b*M)*q.price := by
  apply backMoment S M b hM _ _ _ _ _ _ _ _ _ T totalT _ _
    (chartPrice _ q) (fun p => chartPrice _ q) (fun p => chartPrice _ q) (fun p => chartPrice _ q)
  intro p
  simpa only [chart_zero,←markTri,markRow,marks, Bool.false_eq_true,if_false,
    Finset.empty_union] using marksCube p q

lemma supportTable (S M : ℕ) (T : Cells a c d → ℕ) {x : Row a c d}
    (hx : x∉boards) : backTable S M T x=0 := by
  apply backOutside _ S M _ _ _ _ _ _ _ _ T _ _ _ _ _ _ _ hx
  · exact boardMem ∅ (emptySeed _)
  · intro p
    apply boardMem
    simpa [marks] using pairSeed (Sum.inl p.1 : Labels a c d) (Sum.inr (Sum.inl p.2.1)) (by simp)
  · intro p
    apply boardMem
    simpa [marks] using pairSeed (Sum.inl p.1 : Labels a c d) (Sum.inr (Sum.inr p.2.2)) (by simp)
  · intro p
    apply boardMem
    simpa [marks] using pairSeed (Sum.inr (Sum.inl p.2.1) : Labels a c d) (Sum.inr (Sum.inr p.2.2)) (by simp)
  all_goals
    intro p
    unfold markRow
    rw [←chart_zero]
    apply boardMem
    simp only [marks, Bool.false_eq_true, if_false, if_true,Finset.empty_union,Finset.union_empty]
    exact singletonSeed _
end
end PEqualNP.Outside.L_meta_60338
