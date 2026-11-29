import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_60340
def flow (k j : ℕ) : Prop :=
  ∃ t a b c : Fin k → ℕ, (∑ i, t i)=j ∧
    ∀ i, t i + a i + b i = j ∧ a i + c i=j ∧ b i+c i=j

theorem spectrum {k j : ℕ} (kp : 0<k) (ko : k%2=1) :
    flow k j ↔ j%2=0 ∨ k≤j := by
  classical
  constructor
  · rintro ⟨t,a,b,c,total,deg⟩
    by_cases odd : j%2=0
    · exact Or.inl odd
    · right
      have fee (i : Fin k) : 1≤t i := by obtain ⟨h1,h2,h3⟩:=deg i; omega
      have low := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>fee i)
      simpa [total] using low
  · intro possible
    let z : Fin k := ⟨0,kp⟩
    let p := j%2
    have budget : k*p ≤ j := by
      rcases possible with ev|ge
      · simp [p,ev]
      · rcases Nat.mod_two_eq_zero_or_one j with h|h <;> simp [p,h,ge]
    let slack := j-k*p
    have bal : slack+k*p=j := by dsimp [slack]; omega
    have evenSlack : slack%2=0 := by
      have h : (k*p)%2=p := by rw [Nat.mul_mod,ko]; simp [p]
      dsimp [p] at h; dsimp [slack,p]; omega
    let t (i:Fin k) := (if i=z then slack else 0)+p
    have tot : (∑ i,t i)=j := by simpa [t,Finset.sum_add_distrib] using bal
    have compat (i) : t i%2=p := by
      dsimp [t]; split <;> omega
    have cap (i) : t i≤j := by rw [←tot]; exact Finset.single_le_sum (fun x _=>Nat.zero_le (t x)) (Finset.mem_univ i)
    let a (i:Fin k) := (j-t i)/2
    refine ⟨t,a,a,fun i=>j-a i,tot,?_⟩
    intro i
    have classi := compat i
    have limiting := cap i
    dsimp [p] at classi
    dsimp [a]; omega

theorem oddTrianglePorts {j x y z ab bc ca : ℕ}
    (hj : j%2=1) (a : x+ab+ca=j) (b : y+ab+bc=j) (c : z+bc+ca=j) :
    (x+y+z)%2=1 ∧ (ab=0 ∨ bc=0 ∨ ca=0 → j≤x+y+z) := by
  constructor
  · omega
  · rintro (h|h|h) <;> omega

theorem triangleForced {k j : ℕ} (many : 2≤k) (hj : j%2=1)
    (x y z ab bc ca : Fin k → ℕ)
    (hub : (∑ i, (x i+y i+z i))≤j)
    (faces : ∀i,x i+ab i+ca i=j ∧ y i+ab i+bc i=j ∧ z i+bc i+ca i=j) :
    ∀i, 0<ab i ∧ 0<bc i ∧ 0<ca i := by
  intro i
  have data (u : Fin k) := oddTrianglePorts hj (faces u).1 (faces u).2.1 (faces u).2.2
  let f (u : Fin k) := x u+y u+z u
  have fee (u) : 1≤f u := by have h := (data u).1; dsimp [f]; omega
  have others := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin k)).erase i) (fun u _=>fee u)
  have separate := Finset.sum_erase_add (f:=f) Finset.univ (Finset.mem_univ i)
  have card : ((Finset.univ : Finset (Fin k)).erase i).card=k-1 := by simp
  simp only [Finset.sum_const,smul_eq_mul,mul_one,card] at others
  change (∑u,f u)≤j at hub
  have less : f i<j := by omega
  have no := (data i).2
  dsimp [f] at less
  by_contra! bad
  have bad' : ab i=0 ∨ bc i=0 ∨ ca i=0 := by omega
  exact (not_le_of_gt less) (no bad')
end PEqualNP.Outside.L_meta_60340

namespace PEqualNP.Outside.L_meta_60340
abbrev VLabel (k q : ℕ) := Unit ⊕ Fin k ⊕ Fin k ⊕ Fin k ⊕ Fin q ⊕ Fin q
abbrev ELabel (k q : ℕ) := Fin k ⊕ Fin k ⊕ Fin k ⊕ Fin k ⊕ Fin q
def tag {k q : ℕ} : VLabel k q → ℕ
  | .inl (_) => 0
  | .inr (.inl (_)) => 1
  | .inr (.inr (.inl (_))) => 2
  | .inr (.inr (.inr (.inl (_)))) => 3
  | .inr (.inr (.inr (.inr (.inl (_))))) => 4
  | .inr (.inr (.inr (.inr (.inr (_))))) => 5
def left {k q : ℕ} : ELabel k q → VLabel k q
  | .inl (i) => Sum.inl (())
  | .inr (.inl (i)) => Sum.inr (Sum.inl (i))
  | .inr (.inr (.inl (i))) => Sum.inr (Sum.inl (i))
  | .inr (.inr (.inr (.inl (i)))) => Sum.inr (Sum.inr (Sum.inl (i)))
  | .inr (.inr (.inr (.inr (i)))) => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i)))))
def right {k q : ℕ} : ELabel k q → VLabel k q
  | .inl (i) => Sum.inr (Sum.inl (i))
  | .inr (.inl (i)) => Sum.inr (Sum.inr (Sum.inl (i)))
  | .inr (.inr (.inl (i))) => Sum.inr (Sum.inr (Sum.inr (Sum.inl (i))))
  | .inr (.inr (.inr (.inl (i)))) => Sum.inr (Sum.inr (Sum.inr (Sum.inl (i))))
  | .inr (.inr (.inr (.inr (i)))) => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i)))))

theorem pairOrdered {A : Type*} [DecidableEq A] (tag : A → ℕ) {a b c d : A}
    (ab : tag a < tag b) (cd : tag c < tag d) (p : ({a,b} : Finset A)={c,d}) : a=c ∧ b=d := by
  have ha : a=c ∨ a=d := by simpa only [Finset.mem_insert,Finset.mem_singleton] using (p ▸ (Finset.mem_insert_self a {b}) : a∈({c,d} : Finset A))
  have hb : b=c ∨ b=d := by
    have m : b∈({a,b} : Finset A) := by simp
    simpa only [Finset.mem_insert,Finset.mem_singleton] using (p ▸ m : b∈({c,d} : Finset A))
  rcases ha with eq|eq <;> rcases hb with eq'|eq' <;> subst_vars <;> first | exact ⟨rfl,rfl⟩ | omega

def slot {k q : ℕ} (i:ELabel k q) : Finset (VLabel k q) := {left i,right i}

theorem increasing {k q : ℕ} (i:ELabel k q) : tag (left i) < tag (right i) := by
  rcases i with (i|i|i|i|i) <;> norm_num [left,right,tag]

theorem injSlot {k q : ℕ} : Function.Injective (@slot k q) := by
  intro u v p
  obtain ⟨h,g⟩ := pairOrdered tag (increasing u) (increasing v) p
  rcases u with (i|i|i|i|i) <;> rcases v with (j|j|j|j|j) <;> simp_all [left,right]

def degree {k q : ℕ} (w:ELabel k q → ℕ) (x:VLabel k q) :=
  ∑i, if x∈slot i then w i else 0

theorem deg0 {k q : ℕ} (w:ELabel k q → ℕ) :
    degree w (Sum.inl (()))=(∑i:Fin k,w (Sum.inl (i))) := by
  classical
  simp [degree,slot,left,right,Fintype.sum_sum_type,Nat.add_assoc]
theorem deg1 {k q : ℕ} (w:ELabel k q → ℕ) (i:Fin k) :
    degree w (Sum.inr (Sum.inl (i)))=w (Sum.inl (i))+w (Sum.inr (Sum.inl (i)))+w (Sum.inr (Sum.inr (Sum.inl (i)))) := by
  classical
  simp [degree,slot,left,right,Fintype.sum_sum_type,Nat.add_assoc]
theorem deg2 {k q : ℕ} (w:ELabel k q → ℕ) (i:Fin k) :
    degree w (Sum.inr (Sum.inr (Sum.inl (i))))=w (Sum.inr (Sum.inl (i)))+w (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i))))) := by
  classical
  simp [degree,slot,left,right,Fintype.sum_sum_type,Nat.add_assoc]
theorem deg3 {k q : ℕ} (w:ELabel k q → ℕ) (i:Fin k) :
    degree w (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i)))))=w (Sum.inr (Sum.inr (Sum.inl (i))))+w (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i))))) := by
  classical
  simp [degree,slot,left,right,Fintype.sum_sum_type,Nat.add_assoc]
theorem deg4 {k q : ℕ} (w:ELabel k q → ℕ) (i:Fin q) :
    degree w (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i))))))=w (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i))))) := by
  classical
  simp [degree,slot,left,right,Fintype.sum_sum_type,Nat.add_assoc]
theorem deg5 {k q : ℕ} (w:ELabel k q → ℕ) (i:Fin q) :
    degree w (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i))))))=w (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i))))) := by
  classical
  simp [degree,slot,left,right,Fintype.sum_sum_type,Nat.add_assoc]
theorem labelSpectrum {k q j : ℕ} (kp : 0<k) (ko : k%2=1) :
    (∃ w:ELabel k q → ℕ, ∀v,degree w v=j) ↔ j%2=0 ∨ k≤j := by
  rw [←spectrum kp ko]
  constructor
  · rintro ⟨w,h⟩
    refine ⟨(fun i=>w (Sum.inl (i))),(fun i=>w (Sum.inr (Sum.inl (i)))),(fun i=>w (Sum.inr (Sum.inr (Sum.inl (i))))),(fun i=>w (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i)))))),?_,?_⟩
    · simpa only [deg0] using h (Sum.inl (()))
    · intro i
      exact ⟨(deg1 w i).symm.trans (h _) ,(deg2 w i).symm.trans (h _) ,(deg3 w i).symm.trans (h _) ⟩
  · rintro ⟨t,a,b,c,hub,tri⟩
    let w : ELabel k q → ℕ := Sum.elim t (Sum.elim a (Sum.elim b (Sum.elim c (fun _=>j))))
    refine ⟨w,?_⟩
    rintro (u|u|u|u|u|u)
    · cases u; rw [deg0]; exact hub
    · rw [deg1]; exact (tri u).1
    · rw [deg2]; exact (tri u).2.1
    · rw [deg3]; exact (tri u).2.2
    · rw [deg4]; rfl
    · rw [deg5]; rfl
end PEqualNP.Outside.L_meta_60340
