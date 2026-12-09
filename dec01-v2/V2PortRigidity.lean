import Mathlib

namespace PEqualNP.Outside.L_clb_694_aux.PortRigidity
def rows : Array Nat := #[5,6,12,20,24,36,40,48,65,66,72,80,96,129,130,136,144,160]
def cols : Array Nat := #[11,19,35,196]
def specialMasks : Array Nat := #[5,6,65,66,129,130]
def rowWord (i : Fin 18) := rows[i.val]?.getD 0
def colWord (j : Fin 4) := cols[j.val]?.getD 0
def omitted (h : Fin 6) := specialMasks[h.val]?.getD 0
def keep (h : Fin 6) (i : Fin 18) : Prop := rowWord i≠omitted h
instance (h : Fin 6) (i : Fin 18) : Decidable (keep h i) := inferInstanceAs (Decidable (_≠_))
def rb (i : Fin 18) (z : Fin 8) := (rowWord i).testBit z.val
def cb (j : Fin 4) (z : Fin 8) := (colWord j).testBit z.val
def tag (i : Fin 18) (j : Fin 4) (z : Fin 8) :=
  ((rowWord i &&& (255 - colWord j)) == 2^z.val)
def sp (i : Fin 18) := specialMasks.contains (rowWord i)

theorem rowHit : ∀ (i : Fin 18) (z : Fin 8),rb i z=true → ∃ j : Fin 4,tag i j z=true := by decide +kernel
theorem colMiss : ∀ (h : Fin 6) (j : Fin 4) (z : Fin 8),cb j z=false →
    ∃ i : Fin 18,keep h i ∧ tag i j z=true := by decide +kernel
theorem colKeep : ∀ (h : Fin 6) (j : Fin 4) (z : Fin 8),cb j z=true →
    ∃ i : Fin 18,∃ o : Fin 8,keep h i ∧ rb i z=true ∧ tag i j o=true ∧ z≠o := by decide +kernel
theorem specialMiss : ∀ (i : Fin 18) (z : Fin 8),sp i=true → rb i z=false →
    ∃ j : Fin 4,∃ o : Fin 8,cb j z=false ∧ tag i j o=true ∧ z≠o := by decide +kernel

/-- R and C are the physical words restricted to the eight chosen output ports.
Other physical coordinates and all off-promise cells are arbitrary. -/
theorem rigidity (h : Fin 6) (R : Fin 18 → Fin 8 → Prop) (C : Fin 4 → Fin 8 → Prop)
    (faithful : ∀ i,keep h i → ∀ j z,tag i j z=true → ∀ w,(R i w ∧ ¬C j w ↔ w=z)) :
    (∀ i,keep h i → ∀ z,rb i z=true → R i z) ∧
    (∀ j z,C j z ↔ cb j z=true) ∧
    (∀ i,keep h i → sp i=true → ∀ z,R i z ↔ rb i z=true) := by
  classical
  have onset (i) (ki : keep h i) (z) (rz : rb i z=true) : R i z := by
    obtain ⟨j,hj⟩ := rowHit i z rz
    exact ((faithful i ki j z hj z).2 rfl).1
  have offset (j z) (cz : cb j z=false) : ¬C j z := by
    obtain ⟨i,ki,tagged⟩ := colMiss h j z cz
    exact ((faithful i ki j z tagged z).2 rfl).2
  have column (j z) : C j z ↔ cb j z=true := by
    constructor
    · intro present
      cases eq : cb j z with
      | false => exact (offset j z eq present).elim
      | true => rfl
    · intro yes
      obtain ⟨i,o,ki,rz,tagged,ne⟩ := colKeep h j z yes
      by_contra absent
      exact ne ((faithful i ki j o tagged z).1 ⟨onset i ki z rz,absent⟩)
  refine ⟨onset,column,?_⟩
  intro i ki special z
  refine ⟨?_,onset i ki z⟩
  intro present
  cases eq : rb i z with
  | true => rfl
  | false =>
    obtain ⟨j,o,cz,tagged,ne⟩ := specialMiss i z special eq
    exact (ne ((faithful i ki j o tagged z).1 ⟨present,offset j z cz⟩)).elim

def chosen (h : Fin 6) : Fin 18 := if omitted h=5 then 1 else 0
theorem available : ∀ h : Fin 6,keep h (chosen h) ∧ sp (chosen h)=true := by decide +kernel
def leftBit (h₁ h₂ : Fin 6) (p : Fin 8 × Fin 8) : Bool :=
  if p.1=1 then rb (chosen h₁) p.2 else if p.1=2 then rb (chosen h₂) p.2 else false
def rightBit (p : Fin 8 × Fin 8) := (11:Nat).testBit p.1.val || cb 0 p.2
def extra (h₁ h₂ : Fin 6) : Finset (Fin 8 × Fin 8) :=
  Finset.univ.filter (fun p => rightBit p && !leftBit h₁ h₂ p)
theorem nExtra : ∀ (h₁ h₂ : Fin 6),(extra h₁ h₂).card=36 := by decide +kernel

/-- This particular outer nearest pair is row 6 against column 11. The two positive
slots use a non-deleted special row and every negative slot uses column zero. -/
theorem gap35 {Z : Type} [DecidableEq Z] (h₁ h₂ : Fin 6) (physical : Fin 8 × Fin 8 → Z)
    (inj : Function.Injective physical) (x y : Finset Z)
    (xr : ∀ p,physical p∈x ↔ leftBit h₁ h₂ p=true)
    (yr : ∀ p,physical p∈y ↔ rightBit p=true)
    {g : Nat} (levels : y.card=x.card+g) (near : (x \ y).card=1) : 35≤g := by
  have sub : ∀ p∈extra h₁ h₂,physical p∈y \ x := by
    intro p hp
    have truth := (Finset.mem_filter.mp hp).2
    have yy : rightBit p=true := (Bool.and_eq_true_iff.mp truth).1
    have xx : leftBit h₁ h₂ p=false := by simpa using (Bool.and_eq_true_iff.mp truth).2
    exact Finset.mem_sdiff.mpr ⟨(yr _).2 yy,fun h => Bool.noConfusion (xx.symm.trans ((xr _).1 h))⟩
  have bound := Finset.card_le_card_of_injOn physical sub inj.injOn
  rw [nExtra] at bound
  have a := Finset.card_sdiff_add_card_inter x y
  have b := Finset.card_sdiff_add_card_inter y x
  rw [Finset.inter_comm y x] at b
  omega

end PEqualNP.Outside.L_clb_694_aux.PortRigidity
