import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_238.RankTwo
open Polynomial
abbrev P := ℝ[X]
noncomputable def form (a b c : ℝ) (p q : P) := C a*p^3+C b*q^3+C c*(p+q)^3

theorem regular (a b c t x : ℝ) (p D : P) (pb : p.eval x ≠ 0)
    (dx : D.eval x=0) (dn : D≠0) (bn : b≠0) (cn : c≠0) :
    rootMultiplicity x (form a b c p (C t*p+D)) ≤ 2*rootMultiplicity x D := by
  let A := a+b*t^3+c*(1+t)^3
  let B := 3*(b*t^2+c*(1+t)^2)
  let H := 3*(b*t+c*(1+t))
  let J := b+c
  have equ : form a b c p (C t*p+D)=C A*p^3+C B*p^2*D+C H*p*D^2+C J*D^3 := by
    simp [form,A,B,H,J,map_add,map_mul,map_pow]
    ring
  rw [equ]
  by_cases az : A=0
  · rw [az,map_zero,zero_mul,zero_add]
    by_cases bz : B=0
    · have hpos : H≠0 := by
        intro hz
        dsimp [B] at bz
        dsimp [H] at hz
        have cc : c*(1+t)=0 := by linear_combination bz/3-t*hz/3
        have tt : 1+t=0 := (mul_eq_zero.mp cc).resolve_left cn
        rw [tt, mul_zero,add_zero] at hz
        have t1 : t= -1 := by linarith
        rw [t1] at hz
        apply bn
        linarith
      let L := C H*p+C J*D
      have lv : L.eval x ≠ 0 := by simpa [L,dx] using mul_ne_zero hpos pb
      have ln : L≠0 := fun h => lv (by simp [h])
      have fac : C B*p^2*D+C H*p*D^2+C J*D^3=D*D*L := by rw [bz]; dsimp [L]; simp; ring
      rw [fac,rootMultiplicity_mul (mul_ne_zero (mul_ne_zero dn dn) ln),
        rootMultiplicity_mul (mul_ne_zero dn dn),rootMultiplicity_eq_zero lv]
      omega
    · let L := C B*p^2+C H*p*D+C J*D^2
      have lv : L.eval x ≠ 0 := by simpa [L,dx] using mul_ne_zero bz (pow_ne_zero 2 pb)
      have ln : L≠0 := fun h => lv (by simp [h])
      have fac : C B*p^2*D+C H*p*D^2+C J*D^3=D*L := by dsimp [L];ring
      rw [fac,rootMultiplicity_mul (mul_ne_zero dn ln),rootMultiplicity_eq_zero lv]
      omega
  · have hn : (C A*p^3+C B*p^2*D+C H*p*D^2+C J*D^3).eval x ≠ 0 := by
      simpa [dx] using mul_ne_zero az (pow_ne_zero 3 pb)
    rw [rootMultiplicity_eq_zero hn]
    omega
end PEqualNP.Outside.L_gct_238.RankTwo
