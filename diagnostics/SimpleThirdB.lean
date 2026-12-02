import Mathlib
namespace PEqualNP.Outside.L_gct_236.MixedJets
open Finset
open scoped BigOperators
set_option maxHeartbeats 0

def simpleM (e b d : ℝ) : Nat → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | n+3 => e*simpleM e b d (n+2) + b*simpleM e b d (n+1) + (d-e*b)*simpleM e b d n

def complete (a b c : ℝ) : Nat → ℝ
  | 0 => 1
  | 1 => a
  | 2 => a*a-b
  | n+3 => a*complete a b c (n+2)-b*complete a b c (n+1)+c*complete a b c n

def moment3 (w e : Fin 3 → ℝ) (n : Nat) : ℝ := ∑ i,w i*(e i)^n
def sym1 (e : Fin 3 → ℝ) := e 0+e 1+e 2
def sym2 (e : Fin 3 → ℝ) := e 0*e 1+e 0*e 2+e 1*e 2
def sym3 (e : Fin 3 → ℝ) := e 0*e 1*e 2

theorem nodeRec (w e : Fin 3 → ℝ) (n : Nat) :
    moment3 w e (n+3) = sym1 e*moment3 w e (n+2)-sym2 e*moment3 w e (n+1)+sym3 e*moment3 w e n := by
  simp only [moment3,sym1,sym2,sym3,Fin.sum_univ_three,pow_add]
  ring

theorem simplePhysical (w e : Fin 3 → ℝ) (z : moment3 w e 0=0)
    (one : moment3 w e 1=1) (two : moment3 w e 2=0) :
    ∀ n,moment3 w e n=simpleM (sym1 e) (moment3 w e 3) (moment3 w e 4) n := by
  have at0 := nodeRec w e 0
  have at1 := nodeRec w e 1
  change moment3 w e 3 = sym1 e*moment3 w e 2 - sym2 e*moment3 w e 1 + sym3 e*moment3 w e 0 at at0
  change moment3 w e 4 = sym1 e*moment3 w e 3 - sym2 e*moment3 w e 2 + sym3 e*moment3 w e 1 at at1
  rw [z,one,two] at at0
  rw [one,two] at at1
  have e2 : sym2 e = -moment3 w e 3 := by linarith
  have e3 : sym3 e = moment3 w e 4-sym1 e*moment3 w e 3 := by linarith
  let S := simpleM (sym1 e) (moment3 w e 3) (moment3 w e 4)
  have all3 (n : Nat) : moment3 w e n=S n ∧ moment3 w e (n+1)=S (n+1) ∧ moment3 w e (n+2)=S (n+2) := by
    induction n with
    | zero => exact ⟨z,one,two⟩
    | succ n ih =>
      refine ⟨ih.2.1,ih.2.2,?_⟩
      change moment3 w e (n+3) = sym1 e*S (n+2)+moment3 w e 3*S (n+1)+(moment3 w e 4-sym1 e*moment3 w e 3)*S n
      rw [nodeRec w e n,e2,e3,ih.1,ih.2.1,ih.2.2]
      ring
  exact fun n => (all3 n).1


noncomputable section

def cubeJet (m : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n-i+1),
     (n.choose i : ℝ) * ((n-i).choose j : ℝ) * m i * m j * m (n-i-j)

def mix (s f : Fin 3 → ℝ) : ℝ := s 0*f 0+s 1*f 1+s 2*f 2

theorem cubeJetForms (a b z : ℝ) :
    cubeJet (simpleM a b z) 3 = 6 ∧
    cubeJet (simpleM a b z) 6 = 90*z ∧
    cubeJet (simpleM a b z) 7 = 126*(a*z+b^2)+420*b^2 ∧
    cubeJet (simpleM a b z) 8 = 168*((a^2+2*b)*z)+1680*b*z ∧
    cubeJet (simpleM a b z) 9 = 216*(b^3+(a^3+2*a*b)*z+z^2)+3024*b*(a*z+b^2)+1890*z^2+1680*b^3 := by
  constructor
  · norm_num [cubeJet,Finset.sum_range_succ,simpleM,Nat.choose] <;> ring
  constructor
  · norm_num [cubeJet,Finset.sum_range_succ,simpleM,Nat.choose] <;> ring
  constructor
  · norm_num [cubeJet,Finset.sum_range_succ,simpleM,Nat.choose] <;> ring
  constructor <;> norm_num [cubeJet,Finset.sum_range_succ,simpleM,Nat.choose] <;> ring

theorem annihilator (a v : Fin 3 → ℝ) (h0 : mix v (fun _ => 1)=0)
    (h1 : mix v a=0) (h2 : mix v (fun i => (a i)^2)=0) :
    mix v (fun i => (a i)^3)=0 := by
  simp only [mix] at *
  linear_combination (a 0+a 1+a 2)*h2 - (a 0*a 1+a 0*a 2+a 1*a 2)*h1 + (a 0*a 1*a 2)*h0

theorem jetRigidity (s a z : Fin 3 → ℝ) (b : ℝ)
    (nonzero : ∀ i,s i ≠ 0)
    (van : ∀ n ∈ ({3,6,7,8,9} : Finset ℕ), mix s (fun i => cubeJet (simpleM (a i) b (z i)) n)=0) :
    z 0=z 1 ∧ z 0=z 2 := by
  have h3 := van 3 (by decide)
  have h6 := van 6 (by decide)
  have h7 := van 7 (by decide)
  have h8 := van 8 (by decide)
  have h9 := van 9 (by decide)
  simp only [mix] at h3 h6 h7 h8 h9
  obtain ⟨j0a,j0b,j0c,j0d,j0e⟩ := cubeJetForms (a 0) b (z 0)
  obtain ⟨j1a,j1b,j1c,j1d,j1e⟩ := cubeJetForms (a 1) b (z 1)
  obtain ⟨j2a,j2b,j2c,j2d,j2e⟩ := cubeJetForms (a 2) b (z 2)
  rw [j0a,j1a,j2a] at h3
  rw [j0b,j1b,j2b] at h6
  rw [j0c,j1c,j2c] at h7
  rw [j0d,j1d,j2d] at h8
  rw [j0e,j1e,j2e] at h9

  let v : Fin 3 → ℝ := fun i => s i*z i
  have hs : mix s (fun _ => 1) = 0 := by
    unfold mix
    linear_combination h3 / 6
  have h0 : mix v (fun _ => 1) = 0 := by
    unfold mix v
    linear_combination h6 / 90
  have h1 : mix v a = 0 := by
    unfold mix v
    simp only [mix] at hs
    linear_combination h7 / 126 - (13/3:ℝ)*b^2*hs
  have h2 : mix v (fun i => (a i)^2) = 0 := by
    unfold mix v
    dsimp [v,mix] at h0
    linear_combination h8 / 168 - 12*b*h0
  have hA := annihilator a v h0 h1 h2
  dsimp [mix,v] at h0 h1 hs hA
  have hz : mix s (fun i => (z i)^2)=0 := by
    unfold mix
    linear_combination (h9 - 216*hA - 3456*b*h1 - 4920*b^3*hs) / 2106
  dsimp [mix] at hz
  have p : s 0*((z 0-z 1)*(z 0-z 2))=0 := by
    linear_combination hz - (z 1+z 2)*h0 + (z 1*z 2)*hs
  have p' : (z 0-z 1)*(z 0-z 2)=0 := (mul_eq_zero.mp p).resolve_left (nonzero 0)
  rcases mul_eq_zero.mp p' with e|e
  · have eq := sub_eq_zero.mp e
    refine ⟨eq,?_⟩
    have q : s 2*(z 2-z 0)=0 := by
      rw [← eq] at h0
      linear_combination h0 - z 0*hs
    exact (sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_left (nonzero 2))).symm
  · have eq := sub_eq_zero.mp e
    refine ⟨?_,eq⟩
    have q : s 1*(z 1-z 0)=0 := by
      rw [← eq] at h0
      linear_combination h0 - z 0*hs
    exact (sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_left (nonzero 1))).symm

theorem physicalThreeSimple (s : Fin 3 → ℝ) (w e : Fin 3 → Fin 3 → ℝ) (b : ℝ)
    (nonzero : ∀ i,s i ≠ 0)
    (m0 : ∀ i,moment3 (w i) (e i) 0=0) (m1 : ∀ i,moment3 (w i) (e i) 1=1)
    (m2 : ∀ i,moment3 (w i) (e i) 2=0) (m3 : ∀ i,moment3 (w i) (e i) 3=b)
    (van : ∀ n ∈ ({3,6,7,8,9} : Finset ℕ),mix s (fun i => cubeJet (moment3 (w i) (e i)) n)=0) :
    moment3 (w 0) (e 0) 4 = moment3 (w 1) (e 1) 4 ∧
    moment3 (w 0) (e 0) 4 = moment3 (w 2) (e 2) 4 := by
  apply jetRigidity s (fun i => sym1 (e i)) (fun i => moment3 (w i) (e i) 4) b nonzero
  intro n hn
  have eq (i : Fin 3) : moment3 (w i) (e i) = simpleM (sym1 (e i)) b (moment3 (w i) (e i) 4) := by
    funext j
    rw [← m3 i]
    exact simplePhysical (w i) (e i) (m0 i) (m1 i) (m2 i) j
  have same (i : Fin 3) :
      cubeJet (simpleM (sym1 (e i)) b (moment3 (w i) (e i) 4)) n =
      cubeJet (moment3 (w i) (e i)) n := congrArg (fun m => cubeJet m n) (eq i).symm
  exact (congrArg (mix s) (funext same)).trans (van n hn)

theorem secondContactConstraints (s a z y : Fin 3 → ℝ)
    (van : ∀ n ∈ ({6,7,8,9} : Finset ℕ), mix s (fun i => cubeJet (simpleM (a i) (z i) (y i)) n)=0) :
    mix s y = 0 ∧
    mix s (fun i => 3*a i*y i+13*(z i)^2)=0 ∧
    mix s (fun i => (a i)^2*y i+12*z i*y i)=0 ∧
    mix s (fun i => 216*(a i)^3*y i+3456*a i*z i*y i+4920*(z i)^3+2106*(y i)^2)=0 := by
  have h6 := van 6 (by decide)
  have h7 := van 7 (by decide)
  have h8 := van 8 (by decide)
  have h9 := van 9 (by decide)
  simp only [mix] at h6 h7 h8 h9 ⊢
  obtain ⟨_,j0b,j0c,j0d,j0e⟩ := cubeJetForms (a 0) (z 0) (y 0)
  obtain ⟨_,j1b,j1c,j1d,j1e⟩ := cubeJetForms (a 1) (z 1) (y 1)
  obtain ⟨_,j2b,j2c,j2d,j2e⟩ := cubeJetForms (a 2) (z 2) (y 2)
  rw [j0b,j1b,j2b] at h6
  rw [j0c,j1c,j2c] at h7
  rw [j0d,j1d,j2d] at h8
  rw [j0e,j1e,j2e] at h9
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination h6 / 90
  · linear_combination h7 / 42
  · linear_combination h8 / 168
  · linear_combination h9

end
end PEqualNP.Outside.L_gct_236.MixedJets
