import PEqualNP.Defs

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
