import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_60338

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
end PEqualNP.Outside.L_meta_60338
