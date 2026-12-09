import Mathlib
namespace MatchingRectangleFloor.SheetPairs
open Finset
variable {I : Type} [Fintype I]
abbrev Board (I : Type) := I × Bool

def twist (x : I → Bool) : Equiv.Perm (Board I) where
  toFun w := (w.1,xor w.2 (x w.1))
  invFun w := (w.1,xor w.2 (x w.1))
  left_inv w := by rcases w with ⟨i,b⟩;cases b <;> cases h : x i <;> simp [h]
  right_inv w := by rcases w with ⟨i,b⟩;cases b <;> cases h : x i <;> simp [h]

def mate (w : Board I) : Board I := (w.1, !w.2)
theorem twist_self (x : I→Bool) (w : Board I) : twist x (twist x w)=w := (twist x).left_inv w
theorem mate_twice (w : Board I) : mate (mate w)=w := by simp [mate]
theorem mate_diff (w : Board I) : mate w≠w := by
  rintro e;have z := congrArg Prod.snd e;cases h : w.2 <;> simp [mate,h] at z
theorem twist_mate (x : I→Bool) (w : Board I) : twist x (mate w)=mate (twist x w) := by
  rcases w with ⟨i,b⟩;cases b <;> cases h : x i <;> simp [mate,twist,h]

def sheets (p : Equiv.Perm (Board I)) := ∀ w,(p w).2=w.2
def norm (p : Equiv.Perm (Board I)) (x y : I→Bool) := (twist x).trans (p.trans (twist y))
def twin (a b : Equiv.Perm I) : Equiv.Perm (Board I) where
  toFun w := (if w.2 then b w.1 else a w.1,w.2)
  invFun w := (if w.2 then b.symm w.1 else a.symm w.1,w.2)
  left_inv w := by rcases w with ⟨i,b⟩;cases b <;> simp
  right_inv w := by rcases w with ⟨i,b⟩;cases b <;> simp

theorem keep_inv (p : Equiv.Perm (Board I)) (keep : sheets p) : sheets p.symm := by
  intro w
  have z := keep (p.symm w)
  simpa only [Equiv.apply_symm_apply] using z.symm

def onSheet (p : Equiv.Perm (Board I)) (keep : sheets p) (b : Bool) : Equiv.Perm I where
  toFun i := (p (i,b)).1
  invFun i := (p.symm (i,b)).1
  left_inv i := by
    have er : ((p (i,b)).1,b)=p (i,b) := Prod.ext rfl (keep (i,b)).symm
    rw [er,Equiv.symm_apply_apply]
  right_inv i := by
    have er : ((p.symm (i,b)).1,b)=p.symm (i,b) := Prod.ext rfl (keep_inv p keep (i,b)).symm
    rw [er,Equiv.apply_symm_apply]

theorem twin_rec (p : Equiv.Perm (Board I)) (h : sheets p) :
    twin (onSheet p h false) (onSheet p h true)=p := by
  ext w
  rcases w with ⟨i,b⟩
  cases b <;> apply Prod.ext
  all_goals first | rfl | exact (h _).symm

theorem toggle_rec (p : Equiv.Perm (Board I)) (x y : I→Bool) : norm (norm p x y) x y=p := by
  ext w
  change twist y (twist y (p (twist x (twist x w))))=p w
  rw [twist_self,twist_self]

abbrev Triple (I : Type) := Equiv.Perm (Board I) × (I→Bool) × (I→Bool)
def OK (z : Triple I) := sheets (norm z.1 z.2.1 z.2.2)
abbrev Params (I : Type) := (I→Bool) × (I→Bool) × Equiv.Perm I × Equiv.Perm I
def physical (p : Params I) : Triple I := (norm (twin p.2.2.1 p.2.2.2) p.1 p.2.1,p.1,p.2.1)
theorem ok_physical (p : Params I) : OK (physical p) := by
  change sheets (norm (norm (twin _ _) _ _) _ _)
  rw [toggle_rec]
  intro w;rfl

def markedEquiv : Params I ≃ {z : Triple I // OK z} where
  toFun p := ⟨physical p,ok_physical p⟩
  invFun z := (z.val.2.1,z.val.2.2,onSheet _ z.property false,onSheet _ z.property true)
  left_inv p := by
    rcases p with ⟨x,y,a,b⟩
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
    · ext i
      change ((norm (norm (twin a b) x y) x y) (i,false)).1=a i
      rw [toggle_rec];rfl
    · ext i
      change ((norm (norm (twin a b) x y) x y) (i,true)).1=b i
      rw [toggle_rec];rfl
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext _ rfl
    change norm (twin (onSheet _ z.property false) (onSheet _ z.property true)) z.val.2.1 z.val.2.2=z.val.1
    rw [twin_rec,toggle_rec]
end MatchingRectangleFloor.SheetPairs
