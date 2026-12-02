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
namespace PEqualNP.Outside.L_meta_32582.LiftMass

variable {S U T F W : Type*}
def emit (draw : T → S) (lift : S × U ≃ F) (code : F → W) (t : T×U) : W :=
  code (lift (draw t.1,t.2))

/-- A source tape reaching the first component extends in exactly one way
through the independent fair lift to reach the prescribed final witness. -/
def fiber (draw : T → S) (lift : S × U ≃ F) (code : F → W) (inj : Function.Injective code) (f : F) :
    {t : T×U // emit draw lift code t = code f} ≃
      {t : T // draw t = (lift.symm f).1} where
  toFun t := ⟨t.val.1, by
    have h : (draw t.val.1,t.val.2) = lift.symm f := (lift.eq_symm_apply).2 (inj t.property)
    exact congrArg Prod.fst h⟩
  invFun a := ⟨(a.val,(lift.symm f).2),by
    change code (lift (draw a.val,(lift.symm f).2)) = code f
    rw [a.property]
    exact congrArg code (lift.apply_symm_apply f)⟩
  left_inv a := by
    have h : (draw a.val.1,a.val.2) = lift.symm f := (lift.eq_symm_apply).2 (inj a.property)
    apply Subtype.ext
    exact Prod.ext rfl (congrArg Prod.snd h).symm
  right_inv a := by apply Subtype.ext; rfl

theorem window (draw : T → S) (lift : S × U ≃ F) (code : F → W) (inj : Function.Injective code)
    (b : Nat) (base : ∀ s : S,
      (b-1)*Nat.card T ≤ b*Nat.card S*Nat.card {t : T // draw t=s} ∧
      b*Nat.card S*Nat.card {t : T // draw t=s} ≤ (b+1)*Nat.card T) (f : F) :
    (b-1)*Nat.card (T×U) ≤ b*Nat.card F*Nat.card {t : T×U // emit draw lift code t=code f} ∧
    b*Nat.card F*Nat.card {t : T×U // emit draw lift code t=code f} ≤ (b+1)*Nat.card (T×U) := by
  have size : Nat.card F = Nat.card S * Nat.card U := by
    rw [← Nat.card_prod]
    exact Nat.card_congr lift.symm
  have count := Nat.card_congr (fiber draw lift code inj f)
  rw [count,size,Nat.card_prod]
  obtain ⟨lo,hi⟩ := base (lift.symm f).1
  constructor
  · simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_right (Nat.card U) lo
  · simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_right (Nat.card U) hi

end PEqualNP.Outside.L_meta_32582.LiftMass
namespace PEqualNP.Outside.Sampler32582
open scoped BigOperators


universe u
def Tape (A : Type u) : Nat → Type u
  | 0 => PUnit
  | t+1 => (Bool × A) × Tape A t

instance [Finite A] (t : Nat) : Finite (Tape A t) := by
  induction t with
  | zero => unfold Tape; infer_instance
  | succ t ih => letI := ih; exact (inferInstance : Finite ((Bool × A) × Tape A t))

instance [Nonempty A] (t : Nat) : Nonempty (Tape A t) := by
  induction t with
  | zero => exact ⟨PUnit.unit⟩
  | succ t ih => letI := ih; exact (inferInstance : Nonempty ((Bool × A) × Tape A t))


end PEqualNP.Outside.Sampler32582
namespace PEqualNP.Outside.Flat32582
open PEqualNP.Outside.Sampler32582 PEqualNP.Outside.L_meta_32577.Words
open PEqualNP.Outside.L_meta_32582

def headBit : Bits 1 ≃ Bool where
  toFun f := f 0
  invFun b := fun _ => b
  left_inv f := by funext i; exact congrArg f (Subsingleton.elim _ _)
  right_inv _ := rfl

def block (w : Nat) : Bits (w+1) ≃ Bool × Bits w :=
  (castBits (Nat.add_comm w 1)).trans ((split 1 w).trans
    (Equiv.prodCongr headBit (Equiv.refl _)))

def unpackWalk (w : Nat) : (t : Nat) → Bits (t*(w+1)) ≃ Tape (Bits w) t
  | 0 => {
      toFun := fun _ => PUnit.unit
      invFun := fun _ i => Fin.elim0 (Fin.cast (by simp) i)
      left_inv := fun f => by funext i; exact Fin.elim0 (Fin.cast (by simp) i)
      right_inv := fun _ => rfl }
  | t+1 => (castBits (Nat.succ_mul t (w+1))).trans
      ((split (t*(w+1)) (w+1)).trans ((Equiv.prodCongr (unpackWalk w t) (block w)).trans
        (Equiv.prodComm _ _)))

def unpackLift (w t k p : Nat) :
    Bits (t*(w+1)+k+p) ≃ (Tape (Bits w) t × Bits k) × Bits p :=
  (split (t*(w+1)+k) p).trans (Equiv.prodCongr ((split (t*(w+1)) k).trans
    (Equiv.prodCongr (unpackWalk w t) (Equiv.refl _))) (Equiv.refl _))

theorem whole {S F W : Type} [Finite S] [Finite F] (w t k p b : Nat)
    (draw : Tape (Bits w) t → S) (lift : S × Bits k ≃ F)
    (code : F → W) (inj : Function.Injective code)
    (base : ∀ s, (b-1)*Nat.card (Tape (Bits w) t) ≤
       b*Nat.card S*Nat.card {q // draw q=s} ∧
       b*Nat.card S*Nat.card {q // draw q=s} ≤ (b+1)*Nat.card (Tape (Bits w) t)) (f : F) :
    let ell := t*(w+1)+k+p
    let emit := fun q => LiftMass.emit draw lift code ((unpackLift w t k p) q).1
    (b-1)*2^ell ≤ b*Nat.card F*Nat.card {q : Bits ell // emit q=code f} ∧
      b*Nat.card F*Nat.card {q : Bits ell // emit q=code f} ≤ (b+1)*2^ell := by
  dsimp only
  let s := t*(w+1)+k
  let R := Tape (Bits w) t × Bits k
  let G := fun q : R => LiftMass.emit draw lift code q=code f
  have count := finite_good s p (unpackLift w t k p) G
  have cardR : Nat.card R=2^s := by
    have e : Bits s ≃ R := (split (t*(w+1)) k).trans
      (Equiv.prodCongr (unpackWalk w t) (Equiv.refl _))
    rw [Nat.card_congr e.symm]
    simp [Nat.card_eq_fintype_card]
  obtain ⟨lo,hi⟩ := LiftMass.window draw lift code inj b base f
  change (b-1)*Nat.card R ≤ b*Nat.card F*Nat.card {q : R // G q} at lo
  change b*Nat.card F*Nat.card {q : R // G q} ≤ (b+1)*Nat.card R at hi
  rw [cardR] at lo hi
  change (b-1)*2^(s+p)≤b*Nat.card F*Nat.card {q : Bits (s+p) // G ((unpackLift w t k p) q).1} ∧ _
  rw [count,pow_add]
  constructor
  · simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (2^p) lo
  · simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (2^p) hi

theorem degree (P m b w d k : Nat) (hp : 4≤P) (hm : m+1≤P^2)
    (hb : b≤P) (hw : w≤m+1) (hd : d≤2*(m+1)) (hk : k≤P) :
    (4*d*((3*m)^2*(m+1)^7)*(2*(2*m)+2*b))*(w+1)+k ≤ P^29 := by
  have sq : P≤P^2 := by nlinarith
  have m2 : m≤P^2 := by omega
  have d2 : d≤2*P^2 := by omega
  have w2 : w+1≤2*P^2 := by omega
  have b2 : 2*(2*m)+2*b≤6*P^2 := by omega
  have up : (4*d*((3*m)^2*(m+1)^7)*(2*(2*m)+2*b))*(w+1) ≤
      (4*(2*P^2)*((3*P^2)^2*(P^2)^7)*(6*P^2))*(2*P^2) := by gcongr
  have eq : (4*(2*P^2)*((3*P^2)^2*(P^2)^7)*(6*P^2))*(2*P^2)=864*P^24 := by ring
  rw [eq] at up
  have pk : P≤P^24 := by
    calc P=P^1 := by simp
         _ ≤ P^24 := Nat.pow_le_pow_right (by omega) (by omega)
  have mult : 865≤P^5 := by
    have h := Nat.pow_le_pow_left hp 5
    norm_num at h
    omega
  calc
    _ ≤ 865*P^24 := by omega
    _ ≤ P^5*P^24 := Nat.mul_le_mul_right _ mult
    _ = P^29 := by ring
end PEqualNP.Outside.Flat32582
namespace PEqualNP.Outside.Flat32582
open PEqualNP.Outside.Sampler32582 PEqualNP.Outside.L_meta_32577.Words

theorem originalCast {r s : Nat} (eq : r=s) (word : Bits r) :
    List.ofFn (castBits eq word)=List.ofFn word := by cases eq; rfl

theorem splitChronological (r s : Nat) (word : Bits (r+s)) :
    List.ofFn (split r s word).1 ++ List.ofFn (split r s word).2=List.ofFn word := by
  rw [←List.ofFn_fin_append]
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]; rfl
  · rw [Fin.append_right]; rfl

theorem blockChronological (w : Nat) (word : Bits (w+1)) :
    (block w word).1 :: List.ofFn (block w word).2=List.ofFn word := by
  let q := castBits (Nat.add_comm w 1) word
  have h := splitChronological 1 w q
  have one (u : Bits 1) : List.ofFn u=[u 0] := by simp [List.ofFn_succ]
  rw [one,List.singleton_append] at h
  exact h.trans (originalCast _ _)

def flatten (w : Nat) : (t : Nat) → Tape (Bits w) t → List Bool
  | 0,_ => []
  | t+1,q => flatten w t q.2 ++ q.1.1::List.ofFn q.1.2

theorem physicalOrder (w t : Nat) (word : Bits (t*(w+1))) :
    flatten w t (unpackWalk w t word)=List.ofFn word := by
  induction t with
  | zero => simp [flatten]
  | succ t ih =>
    let q := castBits (Nat.succ_mul t (w+1)) word
    let p := split (t*(w+1)) (w+1) q
    change flatten w t (unpackWalk w t p.1) ++ (block w p.2).1::List.ofFn (block w p.2).2=_
    rw [ih,blockChronological]
    exact (splitChronological _ _ q).trans (originalCast _ _)
end PEqualNP.Outside.Flat32582
