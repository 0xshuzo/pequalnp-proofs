import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9750_aux.PaidBank
abbrev X := Fin 64
def leBits (a b : Nat) : Prop := a &&& b = a
instance (a b : Nat) : Decidable (leBits a b) := inferInstanceAs (Decidable (_ = _))
def pos (t : Fin 2) (x : X) : Nat := (![![0, 2, 1, 3, 4, 6, 5, 7, 8, 10, 9, 11, 12, 14, 13, 15, 8, 10, 9, 11, 12, 14, 13, 15, 14, 14, 15, 15, 14, 14, 15, 15, 16, 18, 17, 19, 20, 22, 21, 23, 24, 26, 25, 27, 28, 30, 29, 31, 24, 26, 25, 27, 28, 30, 29, 31, 30, 30, 31, 31, 30, 30, 31, 31], ![0, 1, 16, 17, 2, 3, 18, 19, 4, 5, 20, 21, 6, 7, 22, 23, 8, 9, 24, 25, 10, 11, 26, 27, 12, 13, 28, 29, 14, 15, 30, 31, 16, 17, 19, 19, 18, 19, 19, 19, 20, 21, 23, 23, 22, 23, 23, 23, 24, 25, 27, 27, 26, 27, 27, 27, 28, 29, 31, 31, 30, 31, 31, 31]] : Fin 2 → X → Nat) t x
def input (x y : X) (v : Fin 12) := if v.val<6 then x.val.testBit v.val else y.val.testBit (v.val-6)
def literal (x : Fin 12 → Bool) := (x 0 && x 7) || (x 0 && x 11) || (x 1 && x 6) || (x 1 && x 10) || (x 1 && x 11) || (x 2 && x 9) || (x 2 && x 10) || (x 3 && x 8) || (x 3 && x 9) || (x 3 && x 11) || (x 4 && x 7) || (x 4 && x 8) || (x 4 && x 10) || (x 5 && x 6) || (x 5 && x 7) || (x 5 && x 9)
def F (x y : X) := literal (input x y)
def sample (b : Fin 2) (t : Fin 4) (i : Fin 7) : X := (![![![16, 8, 2, 8, 16, 8, 0], ![8, 16, 8, 16, 8, 2, 0], ![16, 8, 16, 8, 16, 8, 0], ![8, 16, 32, 16, 8, 2, 0]], ![![32, 2, 2, 2, 32, 16, 0], ![32, 2, 8, 2, 32, 16, 0], ![2, 32, 16, 32, 2, 2, 0], ![2, 32, 32, 32, 2, 2, 0]]] : Fin 2 → Fin 4 → Fin 7 → X) b t i
def bit (t : Fin 4) : Nat := ![1,3,4,5] t
set_option maxHeartbeats 8000000 in
theorem finite_data : ∀ b t, let w := sample b t;
  leBits (pos b (w 0)) (pos b (w 1)) ∧ F (w 0) (w 2)=true ∧ F (w 1) (w 2)=false ∧
  leBits (pos b (w 3)) (pos b (w 4)) ∧ F (w 3) (w 5)=true ∧ F (w 4) (w 5)=false ∧
  leBits (w 1).val (w 3).val ∧ leBits (w 6).val (w 5).val ∧
  (w 2).val = (w 6).val + 2^(bit t) ∧ (w 6).val.testBit (bit t)=false := by decide +kernel
theorem forced {read : Nat → Bool → X → Bool} {h : X → X → Bool} {b : Fin 2}
    (mono : ∀ a c s t y, leBits a c → (s=true → t=true) → read a s y=true → read c t y=true)
    (fit : ∀ x y, read (pos b x) (!(h x y)) y=F x y)
    (u v y : X) (p : leBits (pos b u) (pos b v)) (uone : F u y=true) (vzero : F v y=false) :
    h u y=false ∧ h v y=true := by
  have wrong (r : (!(h u y))=true → (!(h v y))=true) : False := by
    have l := mono _ _ _ _ y p r ((fit u y).trans uone)
    rw [fit,vzero] at l;contradiction
  cases a : h u y <;> cases c : h v y <;> simp_all
theorem needs_four_right {read : Nat → Bool → X → Bool} {h : X → X → Bool} {b : Fin 2}
    (mono : ∀ a c s t y, leBits a c → (s=true → t=true) → read a s y=true → read c t y=true)
    (fit : ∀ x y, read (pos b x) (!(h x y)) y=F x y)
    (up : ∀ x z y w, leBits x.val z.val → leBits y.val w.val → h x y=true → h z w=true)
    (t : Fin 4) : ∃ x v w : X, v.val.testBit (bit t)=false ∧ w.val=v.val+2^(bit t) ∧ h x v=false ∧ h x w=true := by
  let w := sample b t
  obtain ⟨le1,f1,f2,le2,f3,f4,lx,ly,add,absent⟩ := finite_data b t
  have hi := (forced mono fit (w 0) (w 1) (w 2) le1 f1 f2).2
  have lo := (forced mono fit (w 3) (w 4) (w 5) le2 f3 f4).1
  refine ⟨w 1,w 6,w 2,absent,add,?_,hi⟩
  cases z : h (w 1) (w 6) with
  | false => rfl
  | true =>
    have bad := up _ _ _ _ lx ly z
    rw [lo] at bad;contradiction
end PEqualNP.Outside.L_meta_9750_aux.PaidBank
