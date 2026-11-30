import PEqualNP.Defs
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
