import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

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
