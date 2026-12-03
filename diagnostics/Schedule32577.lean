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


namespace PEqualNP.Outside.L_meta_32577.Budget

/-- Uniform number of fair bits for all deletion stages, independent walks and
median-tree leaves. H^{-1} is the target per-stage mixing accuracy. -/
theorem budget (P b a m slots width leaves : Nat) (hp : 4≤P)
    (hb : b≤P) (ha : a≤P) (hm : m+1≤P^3)
    (hs : slots≤2*(m+1)) (hw : width≤m+1) (hl : leaves≤4*a^2) :
    let H := 64*b*(m+1)
    let rolls := 64*(m+1)*H^2
    let time := 4*slots*(3*m)^2*(m+1)^7*(2*(H+m+1))
    leaves*m*rolls*time*(width+1) ≤ P^80 := by
  dsimp only
  have pm : m≤P^3 := by omega
  have pp : P^3≤P^4 := Nat.pow_le_pow_right (by omega) (by omega)
  have leaf : leaves≤4*P^2 := hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha 2))
  have slot : slots≤2*P^3 := by omega
  have width' : width+1≤2*P^3 := by omega
  have acc : 64*b*(m+1) ≤ 64*P^4 := by
    calc _ ≤ 64*P*P^3 := by gcongr
         _ = _ := by ring
  have plus : 64*b*(m+1)+m+1≤65*P^4 := by omega
  have upper :
      leaves*m*(64*(m+1)*(64*b*(m+1))^2)*
        (4*slots*(3*m)^2*(m+1)^7*(2*(64*b*(m+1)+m+1)))*(width+1) ≤
      (4*P^2)*P^3*(64*P^3*(64*P^4)^2)*
        (4*(2*P^3)*(3*P^3)^2*(P^3)^7*(2*(65*P^4)))*(2*P^3) := by
    gcongr <;> assumption
  have norm : (4*P^2)*P^3*(64*P^3*(64*P^4)^2)*
        (4*(2*P^3)*(3*P^3)^2*(P^3)^7*(2*(65*P^4)))*(2*P^3) =
       19629342720*P^53 := by ring
  have big : 19629342720≤P^27 := by
    have hh := Nat.pow_le_pow_left hp 27
    norm_num at hh
    omega
  calc
    _ ≤ _ := upper
    _ = _ := norm
    _ ≤ P^27*P^53 := Nat.mul_le_mul_right _ big
    _ = _ := by ring

end PEqualNP.Outside.L_meta_32577.Budget
namespace PEqualNP.Outside.Schedule32577
open PEqualNP.Outside.L_meta_32577.Budget
open PEqualNP.Outside.L_meta_32577.Words

def rotate (A B C : Type) : A × (B × C) ≃ B × (A × C) where
  toFun z := (z.2.1,z.1,z.2.2)
  invFun z := (z.2.1,z.1,z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def cut (l w r : Nat) : Bits (l+(w+r)) ≃ Bits w × (Bits l × Bits r) :=
  (split l (w+r)).trans ((Equiv.prodCongr (Equiv.refl _) (split w r)).trans (rotate _ _ _))

theorem exactSlice (l w r : Nat) (B : Bits w → Prop) :
    Nat.card {t : Bits (l+(w+r)) // B ((cut l w r t).1)} =
      Nat.card {t : Bits w // B t} * (2^l*2^r) := by
  rw [Nat.card_congr (goodEquiv (cut l w r) B),Nat.card_prod,Nat.card_prod]
  simp [Nat.card_eq_fintype_card]

theorem liftBad (l w r m : Nat) (B : Bits w → Prop)
    (short : 8*m*Nat.card {t : Bits w // B t} ≤ 2^w) :
    8*m*Nat.card {t : Bits (l+(w+r)) // B ((cut l w r t).1)} ≤ 2^(l+(w+r)) := by
  rw [exactSlice]
  calc _ = (8*m*Nat.card {t : Bits w // B t})*(2^l*2^r) := by ring
       _ ≤ 2^w*(2^l*2^r) := Nat.mul_le_mul_right _ short
       _ = 2^(l+(w+r)) := by rw [pow_add,pow_add]; ring

theorem schedule (P b a m slots width leaves : Nat) (hp : 4≤P)
    (hb : b≤P) (ha : a≤P) (hm : m+1≤P^3)
    (hs : slots≤2*(m+1)) (hw : width≤m+1) (hl : leaves≤4*a^2) :
    let H := 128*b*(m+1)
    let R := 64*(m+1)*H^2
    let T := 4*slots*((3*m)^2*(m+1)^7)*(2*(2*m)+2*H)
    leaves*m*R*T*(width+1) ≤ P^82 := by
  dsimp only
  let h := 64*b*(m+1)
  let old := leaves*m*(64*(m+1)*h^2)*(4*slots*(3*m)^2*(m+1)^7*(2*(h+m+1)))*(width+1)
  have oldBound : old≤P^80 := budget P b a m slots width leaves hp hb ha hm hs hw hl
  have eq : 128*b*(m+1) = 2*h := by unfold h; ring
  rw [eq]
  have time : 2*(2*m)+2*(2*h) ≤ 2*(2*(h+m+1)) := by omega
  calc _ ≤ leaves*m*(64*(m+1)*(2*h)^2)*(4*slots*((3*m)^2*(m+1)^7)*(2*(2*(h+m+1))))*(width+1) := by gcongr
       _ = 8*old := by dsimp [old]; ring
       _ ≤ P^2*P^80 := Nat.mul_le_mul (by nlinarith) oldBound
       _ = _ := by ring
end PEqualNP.Outside.Schedule32577
