import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3391_aux

abbrev Coeff (m : Nat) := Fin m → Fin 3

abbrev Word (m : Nat) := Fin (2*m) ≃ Fin m × Bool

def mate {m : Nat} (w : Word m) (i : Fin (2*m)) :=
  w.symm ((w i).1, !(w i).2)

def next {m : Nat} (i j : Fin (2*m)) := i.val+1 = j.val

def proper {m : Nat} (w : Word m) (c : Fin (2*m) → Fin 3) :=
  ∀ i j, next i j → c i ≠ c j ∧ c (mate w i) ≠ c (mate w j)

noncomputable def slope {m : Nat} (w : Word m) (a : Coeff m) (i : Fin (2*m)) : Fin 3 :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  if (w i).2 then -(a (w i).1) else a (w i).1

noncomputable def lift {m : Nat} (w : Word m) (k a : Coeff m) (i : Fin (2*m)) : Fin 3 :=
  k (w i).1 + slope w a i

def join {m : Nat} (w : Word m) (a : Coeff m) (u v : Fin m) :=
  ∃ i j, next i j ∧ (w i).1 = u ∧ (w j).1 = v ∧ slope w a i ≠ slope w a j

def centers {m : Nat} (w : Word m) (a k : Coeff m) :=
  (∀ u v, Relation.EqvGen (join w a) u v → k u = k v) ∧
  ∀ i j, next i j → slope w a i = slope w a j → k (w i).1 ≠ k (w j).1

def decode {m : Nat} (w : Word m) (c : Fin (2*m) → Fin 3) : Coeff m × Coeff m :=
  (fun i => -(c (w.symm (i,false)) + c (w.symm (i,true))),
    fun i => c (w.symm (i,true)) - c (w.symm (i,false)))

theorem decodePair : ∀ k a : Fin 3,
    -(k+a+(k + -a)) = k ∧ (k + -a)-(k+a) = a := by decide +kernel

theorem encodePair : ∀ x y : Fin 3,
    -(x+y) + (y-x) = x ∧ -(x+y) + -(y-x) = y := by decide +kernel

noncomputable def enc {m : Nat} (w : Word m) : (Coeff m × Coeff m) ≃ (Fin (2*m) → Fin 3) where
  toFun p := lift w p.1 p.2
  invFun := decode w
  left_inv := by
    rintro ⟨k,a⟩
    apply Prod.ext
    · funext i
      simpa [decode, lift, slope] using (decodePair (k i) (a i)).1
    · funext i
      simpa [decode, lift, slope] using (decodePair (k i) (a i)).2
  right_inv := by
    intro c
    funext i
    rcases hw : w i with ⟨j,b⟩
    have hi : w.symm (j,b) = i := by rw [← hw, w.symm_apply_apply]
    cases b
    · simpa [decode, lift, slope, hw, hi] using
        (encodePair (c (w.symm (j,false))) (c (w.symm (j,true)))).1
    · simpa [decode, lift, slope, hw, hi] using
        (encodePair (c (w.symm (j,false))) (c (w.symm (j,true)))).2

theorem mateName {m : Nat} (w : Word m) (i : Fin (2*m)) :
    (w (mate w i)).1 = (w i).1 := by simp [mate]

theorem mateSlope {m : Nat} (w : Word m) (a : Coeff m) (i : Fin (2*m)) :
    slope w a (mate w i) = -(slope w a i) := by
  cases h : (w i).2 <;> simp [slope, mate, h]

theorem localRule : ∀ u v x y : Fin 3,
    (u+x ≠ v+y ∧ u + -x ≠ v + -y) ↔ (if x = y then u ≠ v else u = v) := by
  decide +kernel

theorem edgeRule {m : Nat} (w : Word m) (k a : Coeff m) (i j : Fin (2*m)) :
    (lift w k a i ≠ lift w k a j ∧ lift w k a (mate w i) ≠ lift w k a (mate w j)) ↔
      (if slope w a i = slope w a j then k (w i).1 ≠ k (w j).1 else k (w i).1 = k (w j).1) := by
  simp only [lift, mateName, mateSlope]
  exact localRule _ _ _ _

theorem correct {m : Nat} (w : Word m) (k a : Coeff m) :
    proper w (lift w k a) ↔ centers w a k := by
  constructor
  · intro hp
    constructor
    · intro u v hj
      induction hj with
      | rel u v hj =>
        obtain ⟨i,j,hn,hi,hj,hs⟩ := hj
        rw [← hi, ← hj]
        simpa only [ite_eq_right hs] using (edgeRule w k a i j).mp (hp i j hn)
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    · intro i j hn hs
      simpa only [ite_eq_left hs] using (edgeRule w k a i j).mp (hp i j hn)
  · rintro ⟨he,hn⟩ i j hj
    apply (edgeRule w k a i j).mpr
    by_cases hs : slope w a i = slope w a j
    · simpa only [ite_eq_left hs] using hn i j hj hs
    · simpa only [ite_eq_right hs] using
        he _ _ (.rel _ _ ⟨i,j,hj,rfl,rfl,hs⟩)

theorem unique {m : Nat} (w : Word m) (c : Fin (2*m) → Fin 3) :
    ∃! p : Coeff m × Coeff m, lift w p.1 p.2 = c := by
  refine ⟨(enc w).symm c, (enc w).apply_symm_apply c, ?_⟩
  intro p hp
  apply (enc w).injective
  exact hp.trans ((enc w).apply_symm_apply c).symm

theorem count {m : Nat} (w : Word m) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    Nat.card {c : Fin (2*m) → Fin 3 // proper w c} =
      ∑ a : Coeff m, Nat.card {k : Coeff m // centers w a k} := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  let f : (Σ a : Coeff m, {k : Coeff m // centers w a k}) →
      {c : Fin (2*m) → Fin 3 // proper w c} :=
    fun ⟨a,k⟩ => ⟨enc w (k.val,a), (correct w k.val a).mpr k.property⟩
  have hi : Function.Injective f := by
    rintro ⟨a,⟨k,hk⟩⟩ ⟨b,⟨j,hj⟩⟩ h
    have h' : (k,a) = (j,b) := (enc w).injective (congrArg Subtype.val h)
    injection h' with h₁ h₂
    subst j
    subst b
    rfl
  have hs : Function.Surjective f := by
    rintro ⟨c,hc⟩
    obtain ⟨⟨k,a⟩,h⟩ := (enc w).surjective c
    have hk : centers w a k := (correct w k a).mp (show proper w (enc w (k,a)) from h ▸ hc)
    exact ⟨⟨a,⟨k,hk⟩⟩, Subtype.ext h⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩).symm).trans Nat.card_sigma

end PEqualNP.Outside.L_lib_3391_aux

theorem PEqualNP.Outside.L_lib_3391 :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (m : ℕ) (w : Fin (2*m) ≃ Fin m × Bool),
  let mate := fun i => w.symm ((w i).1, !(w i).2)
  let next := fun (i j : Fin (2*m)) => i.val+1 = j.val
  let proper := fun c : Fin (2*m) → Fin 3 =>
    ∀ i j, next i j → c i ≠ c j ∧ c (mate i) ≠ c (mate j)
  let slope := fun (a : Fin m → Fin 3) (i : Fin (2*m)) =>
    if (w i).2 then -(a (w i).1) else a (w i).1
  let lift := fun (k a : Fin m → Fin 3) (i : Fin (2*m)) => k (w i).1 + slope a i
  let join := fun (a : Fin m → Fin 3) (u v : Fin m) =>
    ∃ i j, next i j ∧ (w i).1 = u ∧ (w j).1 = v ∧ slope a i ≠ slope a j
  let centers := fun (a k : Fin m → Fin 3) =>
    (∀ u v, Relation.EqvGen (join a) u v → k u = k v) ∧
    ∀ i j, next i j → slope a i = slope a j → k (w i).1 ≠ k (w j).1
  (∀ c : Fin (2*m) → Fin 3, ∃! p : (Fin m → Fin 3) × (Fin m → Fin 3),
    lift p.1 p.2 = c) ∧
  (∀ k a, proper (lift k a) ↔ centers a k) ∧
  Nat.card {c : Fin (2*m) → Fin 3 // proper c} =
    ∑ a : Fin m → Fin 3, Nat.card {k : Fin m → Fin 3 // centers a k} := by
  intro m w
  exact ⟨PEqualNP.Outside.L_lib_3391_aux.unique w, PEqualNP.Outside.L_lib_3391_aux.correct w,
    PEqualNP.Outside.L_lib_3391_aux.count w⟩
