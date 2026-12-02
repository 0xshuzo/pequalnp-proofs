import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_32577.Amplify

def median (x y z : Nat) : Nat := max (min x y) (min (max x y) z)

theorem majority (l u x y z : Nat) (G : Nat → Prop)
    (hG : ∀ t, G t ↔ l ≤ t ∧ t ≤ u)
    (h : G x ∧ G y ∨ G x ∧ G z ∨ G y ∧ G z) : G (median x y z) := by
  simp only [hG] at h ⊢
  unfold median
  omega

def triple {A : Type} (f : A → Nat) (s : A × A × A) : Nat :=
  median (f s.1) (f s.2.1) (f s.2.2)

noncomputable def rejects {A : Type} (f : A → Nat) (l u : Nat) :=
  Nat.card {s : A // ¬(l ≤ f s ∧ f s ≤ u)}

theorem triple_bound {A : Type} [Finite A] (f : A → Nat) (l u : Nat) :
    rejects (triple f) l u ≤ 3 * (rejects f l u)^2 * Nat.card A := by
  classical
  letI := Fintype.ofFinite A
  let V : Finset A := Finset.univ
  let B : Finset A := V.filter (fun t => ¬(l ≤ f t ∧ f t ≤ u))
  let D : Finset (A × A × A) := Finset.univ.filter (fun t => ¬(l ≤ triple f t ∧ triple f t ≤ u))
  have sub : D ⊆ ((B ×ˢ (B ×ˢ V)) ∪ (B ×ˢ (V ×ˢ B))) ∪ (V ×ˢ (B ×ˢ B)) := by
    rintro ⟨x,y,z⟩ h
    have H := (Finset.mem_filter.mp h).2
    have H' : ¬((l ≤ f x ∧ f x ≤ u) ∧ (l ≤ f y ∧ f y ≤ u) ∨
        (l ≤ f x ∧ f x ≤ u) ∧ (l ≤ f z ∧ f z ≤ u) ∨
        (l ≤ f y ∧ f y ≤ u) ∧ (l ≤ f z ∧ f z ≤ u)) :=
      fun h' => H (majority l u _ _ _ (fun t => l ≤ t ∧ t ≤ u) (fun _ => Iff.rfl) h')
    simp only [B,V,Finset.mem_union,Finset.mem_product,Finset.mem_filter,Finset.mem_univ,true_and,and_true]
    tauto
  have Bc : B.card = rejects f l u := by
    rw [rejects,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have Dc : D.card = rejects (triple f) l u := by
    rw [rejects,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [← Dc,← Bc,Nat.card_eq_fintype_card]
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ ((B ×ˢ (B ×ˢ V)) ∪ (B ×ˢ (V ×ˢ B))).card + (V ×ˢ (B ×ˢ B)).card :=
      Finset.card_union_le _ _
    _ ≤ ((B ×ˢ (B ×ˢ V)).card + (B ×ˢ (V ×ˢ B)).card) + _ :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ = _ := by simp only [Finset.card_product,V,Finset.card_univ]; ring

def Tapes (A : Type) : Nat → Type
  | 0 => A
  | k+1 => Tapes A k × Tapes A k × Tapes A k

instance finiteTapes (A : Type) [Finite A] : (k : Nat) → Finite (Tapes A k)
  | 0 => inferInstanceAs (Finite A)
  | k+1 => by
    letI := finiteTapes A k
    exact inferInstanceAs (Finite (Tapes A k × Tapes A k × Tapes A k))

def fold {A : Type} (f : A → Nat) : (k : Nat) → Tapes A k → Nat
  | 0 => f
  | k+1 => triple (fold f k)

theorem fold_const_zero {A : Type} (f : A → Nat) (h : ∀ x, f x = 0) :
    ∀ k (x : Tapes A k), fold f k x = 0 := by
  intro k
  induction k with
  | zero => exact h
  | succ k ih => rintro ⟨x,y,z⟩; simp [fold,triple,median,ih]

theorem tape_card_step (A : Type) [Finite A] (k : Nat) :
    Nat.card (Tapes A (k+1)) = (Nat.card (Tapes A k))^3 := by
  dsimp only [Tapes]
  rw [Nat.card_prod,Nat.card_prod]
  ring

end PEqualNP.Outside.L_meta_32577.Amplify

namespace PEqualNP.Outside.L_meta_32577.Amplify

theorem shrink (B N Q : Nat) (h : 4*Q*B ≤ N) :
    4*(Q*Q)*(3*B^2*N) ≤ N^3 := by
  calc
    _ ≤ (4*Q*B)^2*N := by nlinarith [Nat.zero_le (Q^2*B^2*N)]
    _ ≤ N^2*N := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)
    _ = _ := by ring

theorem amplifier (bad size : Nat → Nat) (seed : 8*bad 0 ≤ size 0)
    (step : ∀ k, bad (k+1) ≤ 3*(bad k)^2*size k)
    (cube : ∀ k, size (k+1) = (size k)^3) :
    ∀ k, 4*2^(2^k)*bad k ≤ size k := by
  intro k
  induction k with
  | zero => simpa using seed
  | succ k ih =>
    have powStep : 2^(2^(k+1)) = (2^(2^k))*(2^(2^k)) := by
      rw [pow_succ (2:Nat) k, Nat.mul_two, pow_add]
    rw [cube k,powStep]
    exact (Nat.mul_le_mul_left _ (step k)).trans (shrink _ _ _ ih)

theorem depth (a : Nat) (ha : 1 ≤ a) :
    a ≤ 2^(a.log2+1) ∧ 3^(a.log2+1) ≤ 4*a^2 := by
  have hlo := Nat.log2_self_le (by omega : a ≠ 0)
  have hhi := Nat.lt_pow_succ_log_self Nat.one_lt_two a
  rw [← Nat.log2_eq_log_two] at hhi
  constructor
  · omega
  · calc
      _ ≤ 4^(a.log2+1) := Nat.pow_le_pow_left (by decide : 3≤4) _
      _ = (2^(a.log2+1))^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
      _ ≤ (2*a)^2 := Nat.pow_le_pow_left (by rw [pow_succ]; omega) _
      _ = _ := by ring

theorem confident (N good bad a k : Nat) (partition : good+bad=N)
    (depthBound : a≤2^k) (inv : 4*2^(2^k)*bad≤N) :
    (2^a-1)*N ≤ 2^a*good := by
  have powBound : 2^a ≤ (2:Nat)^(2^k) :=
    Nat.pow_le_pow_right (by decide) depthBound
  have badBound : 2^a*bad ≤ N := by
    calc
      _ ≤ 2^(2^k)*bad := Nat.mul_le_mul_right _ powBound
      _ ≤ 4*2^(2^k)*bad := by nlinarith [Nat.zero_le (2^(2^k)*bad)]
      _ ≤ N := inv
  have hp : 1 ≤ (2:Nat)^a := Nat.one_le_pow _ _ (by decide)
  have eq : (2^a-1)*N + N = 2^a*N := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hp]
  have scaled : 2^a*N = 2^a*good + 2^a*bad := by rw [← partition,Nat.mul_add]
  omega

end PEqualNP.Outside.L_meta_32577.Amplify

namespace PEqualNP.Outside.L_meta_32577.Words

abbrev Bits (l : Nat) := Fin l → Bool

def split (l r : Nat) : Bits (l+r) ≃ Bits l × Bits r :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow (Fin l) (Fin r) Bool)

def castBits {l r : Nat} (h : l=r) : Bits l ≃ Bits r :=
  Equiv.arrowCongr (finCongr h) (Equiv.refl Bool)

def blockCount : Nat → Nat
  | 0 => 1
  | k+1 => blockCount k + (blockCount k + blockCount k)

theorem blockCount_eq (k : Nat) : blockCount k = 3^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [blockCount,ih,pow_succ]; omega

def Branches (l : Nat) : Nat → Type
  | 0 => Bits l
  | k+1 => Branches l k × Branches l k × Branches l k

def unpack (l : Nat) : (k : Nat) → Bits (blockCount k*l) ≃ Branches l k
  | 0 => castBits (by simp [blockCount])
  | k+1 => by
    let s := blockCount k*l
    let e := unpack l k
    have h : blockCount (k+1)*l = s+(s+s) := by simp [blockCount,s,Nat.add_mul]
    exact (castBits h).trans ((split s (s+s)).trans
      (Equiv.prodCongr e ((split s s).trans (Equiv.prodCongr e e))))

def padded (k l p : Nat) : Bits (blockCount k*l+p) ≃ Branches l k × Bits p :=
  (split (blockCount k*l) p).trans (Equiv.prodCongr (unpack l k) (Equiv.refl _))

def goodEquiv {A B C : Type} (e : A ≃ B × C) (G : B → Prop) :
    {a : A // G (e a).1} ≃ {b : B // G b} × C where
  toFun a := (⟨(e a.val).1,a.property⟩,(e a.val).2)
  invFun q := ⟨e.symm (q.1.val,q.2),by simp [q.1.property]⟩
  left_inv := by rintro ⟨a,ha⟩; apply Subtype.ext; simp
  right_inv := by rintro ⟨⟨b,hb⟩,c⟩; simp

theorem finite_good {B : Type} [Finite B] (l p : Nat) (e : Bits (l+p) ≃ B × Bits p)
    (G : B → Prop) :
    Nat.card {s : Bits (l+p) // G (e s).1} = Nat.card {b : B // G b} * 2^p := by
  rw [Nat.card_congr (goodEquiv e G),Nat.card_prod]
  simp [Nat.card_eq_fintype_card]

theorem padded_bound {B : Type} [Finite B] (l p a : Nat) (e : Bits (l+p) ≃ B × Bits p)
    (G : B → Prop) (h : (2^a-1)*2^l ≤ 2^a*Nat.card {b : B // G b}) :
    (2^a-1)*2^(l+p) ≤ 2^a*Nat.card {s : Bits (l+p) // G (e s).1} := by
  rw [finite_good l p e G,pow_add,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ h

end PEqualNP.Outside.L_meta_32577.Words
namespace PEqualNP.Outside.L_meta_32577.Amplify
open Words

theorem partition {A : Type} [Finite A] (f : A → Nat) (l u : Nat) :
    Nat.card {s : A // l≤f s ∧ f s≤u} + rejects f l u = Nat.card A := by
  classical
  letI := Fintype.ofFinite A
  have le : Fintype.card {s : A // l≤f s ∧ f s≤u} ≤ Fintype.card A :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  simp only [rejects,Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
  omega

theorem interval {A : Type} [Finite A] (f : A → Nat) (l u a : Nat) (ha : 1≤a)
    (seed : 8*rejects f l u≤Nat.card A) :
    (2^a-1)*Nat.card (Tapes A (a.log2+1)) ≤
      2^a*Nat.card {s : Tapes A (a.log2+1) // l≤fold f _ s ∧ fold f _ s≤u} := by
  let B := fun k => rejects (fold f k) l u
  let N := fun k => Nat.card (Tapes A k)
  have inv := amplifier B N seed (fun k => triple_bound (fold f k) l u) (tape_card_step A)
  exact confident _ _ _ a (a.log2+1) (partition (fold f (a.log2+1)) l u) (depth a ha).1 (inv _)

def regroup (l : Nat) : (k : Nat) → Branches l k ≃ Tapes (Bits l) k
  | 0 => Equiv.refl _
  | k+1 => Equiv.prodCongr (regroup l k) (Equiv.prodCongr (regroup l k) (regroup l k))

def wordsTree (l k : Nat) : Bits (blockCount k*l) ≃ Tapes (Bits l) k :=
  (unpack l k).trans (regroup l k)

def parseWords (l k ell : Nat) (h : blockCount k*l≤ell) :
    Bits ell ≃ Tapes (Bits l) k × Bits (ell-blockCount k*l) :=
  (castBits (Nat.add_sub_of_le h).symm).trans
    ((split (blockCount k*l) (ell-blockCount k*l)).trans
      (Equiv.prodCongr (wordsTree l k) (Equiv.refl _)))

def run (l a ell : Nat) (h : blockCount (a.log2+1)*l ≤ ell)
    (estimate : Bits l → Nat) (s : Bits ell) : Nat :=
  fold estimate (a.log2+1) ((parseWords l (a.log2+1) ell h) s).1

theorem allZero (l a ell : Nat) (h : blockCount (a.log2+1)*l ≤ ell)
    (estimate : Bits l → Nat) (hz : ∀ s, estimate s=0) :
    ∀ s, run l a ell h estimate s=0 :=
  fun _ => fold_const_zero estimate hz _ _

theorem posted (b Z l a ell : Nat) (ha : 1≤a)
    (h : blockCount (a.log2+1)*l ≤ ell) (estimate : Bits l → Nat)
    (hz : Z=0 → ∀ s, estimate s=0)
    (seed : 8*rejects estimate ((4*b-4)*Z) ((4*b+4)*Z) ≤ 2^l) :
    (Z=0 → ∀ s, run l a ell h estimate s=0) ∧
    (2^a-1)*2^ell ≤ 2^a * Nat.card {s : Bits ell //
      (4*b-4)*Z ≤ run l a ell h estimate s ∧ run l a ell h estimate s ≤ (4*b+4)*Z} := by
  constructor
  · intro hZ
    exact allZero _ _ _ _ _ (hz hZ)
  · let k := a.log2+1
    let m := blockCount k*l
    let E := parseWords l k ell h
    let B := Tapes (Bits l) k
    let G := fun t : B => (4*b-4)*Z≤fold estimate k t ∧ fold estimate k t≤(4*b+4)*Z
    have hc (j : Nat) : Nat.card (Bits j) = 2^j := by simp [Nat.card_eq_fintype_card]
    have hB : Nat.card B = 2^m := (Nat.card_congr (wordsTree l k).symm).trans (hc _)
    have core : (2^a-1)*2^m ≤ 2^a*Nat.card {t : B // G t} := by
      rw [← hB]
      exact interval estimate ((4*b-4)*Z) ((4*b+4)*Z) a ha (by rwa [hc])
    have mass : Nat.card {s : Bits ell // G (E s).1} =
        Nat.card {t : B // G t} * 2^(ell-m) := by
      rw [Nat.card_congr (goodEquiv E G),Nat.card_prod,hc]
    change (2^a-1)*2^ell ≤ 2^a*Nat.card {s : Bits ell // G (E s).1}
    have add : m + (ell-m) = ell := Nat.add_sub_of_le h
    have pp : (2:Nat)^ell = 2^m * 2^(ell-m) := by rw [← pow_add,add]
    rw [mass,pp,← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ core

end PEqualNP.Outside.L_meta_32577.Amplify
