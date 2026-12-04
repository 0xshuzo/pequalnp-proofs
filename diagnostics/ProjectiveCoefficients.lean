import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_238.ProjectiveCoefficients
variable {K : Type*} [CommRing K]
def coord (u : Fin 12 → K) : ℕ → K
  | 0 => (u 0)^3 + (u 4)^3 + (u 8)^3
  | 1 => 3*(u 0)^2*(u 3)
  | 2 => 3*(u 0)*(u 3)^2
  | 3 => (u 3)^3
  | 4 => 3*(u 0)^2*(u 1) + 3*(u 4)^2*(u 5) + 3*(u 8)^2*(u 9)
  | 5 => 6*(u 0)*(u 1)*(u 3)
  | 6 => 3*(u 4)^2*(u 7)
  | 7 => 3*(u 1)*(u 3)^2
  | 8 => 3*(u 0)*(u 1)^2 + 3*(u 4)*(u 5)^2 + 3*(u 8)*(u 9)^2
  | 9 => 3*(u 1)^2*(u 3)
  | 10 => 3*(u 0)^2*(u 2) + 3*(u 4)^2*(u 6) + 6*(u 4)*(u 5)*(u 7) + 3*(u 8)^2*(u 10)
  | 11 => 6*(u 0)*(u 2)*(u 3)
  | 12 => 3*(u 4)*(u 7)^2
  | 13 => (u 1)^3 + 3*(u 2)*(u 3)^2 + (u 5)^3 + (u 9)^3
  | 14 => 6*(u 0)*(u 1)*(u 2) + 6*(u 4)*(u 5)*(u 6) + 3*(u 5)^2*(u 7) + 6*(u 8)*(u 9)*(u 10)
  | 15 => 3*(u 8)^2*(u 11)
  | 16 => 6*(u 1)*(u 2)*(u 3)
  | 17 => 6*(u 4)*(u 6)*(u 7) + 3*(u 5)*(u 7)^2
  | 18 => (u 7)^3
  | 19 => 3*(u 1)^2*(u 2) + 3*(u 5)^2*(u 6) + 3*(u 9)^2*(u 10)
  | 20 => 6*(u 8)*(u 9)*(u 11)
  | 21 => 3*(u 0)*(u 2)^2 + 3*(u 4)*(u 6)^2 + 6*(u 5)*(u 6)*(u 7) + 3*(u 8)*(u 10)^2
  | 22 => 3*(u 2)^2*(u 3)
  | 23 => 3*(u 6)*(u 7)^2
  | 24 => 3*(u 9)^2*(u 11)
  | 25 => 3*(u 1)*(u 2)^2 + 3*(u 5)*(u 6)^2 + 3*(u 9)*(u 10)^2
  | 26 => 6*(u 8)*(u 10)*(u 11)
  | 27 => 3*(u 6)^2*(u 7)
  | 28 => 6*(u 9)*(u 10)*(u 11)
  | 29 => (u 2)^3 + (u 6)^3 + (u 10)^3
  | 30 => 3*(u 8)*(u 11)^2
  | 31 => 3*(u 9)*(u 11)^2
  | 32 => 3*(u 10)^2*(u 11)
  | 33 => 3*(u 10)*(u 11)^2
  | 34 => (u 11)^3
  | _ => 0

set_option maxHeartbeats 0 in
theorem expansion (u : Fin 12 → K) (x : K) :
    ((u 0)*x^0+(u 1)*x^13+(u 2)*x^31+(u 3)*x^4)^3 + ((u 4)*x^0+(u 5)*x^13+(u 6)*x^31+(u 7)*x^18)^3 + ((u 8)*x^0+(u 9)*x^13+(u 10)*x^31+(u 11)*x^47)^3 =
    (coord u 0)*x^0 +
    (coord u 1)*x^4 +
    (coord u 2)*x^8 +
    (coord u 3)*x^12 +
    (coord u 4)*x^13 +
    (coord u 5)*x^17 +
    (coord u 6)*x^18 +
    (coord u 7)*x^21 +
    (coord u 8)*x^26 +
    (coord u 9)*x^30 +
    (coord u 10)*x^31 +
    (coord u 11)*x^35 +
    (coord u 12)*x^36 +
    (coord u 13)*x^39 +
    (coord u 14)*x^44 +
    (coord u 15)*x^47 +
    (coord u 16)*x^48 +
    (coord u 17)*x^49 +
    (coord u 18)*x^54 +
    (coord u 19)*x^57 +
    (coord u 20)*x^60 +
    (coord u 21)*x^62 +
    (coord u 22)*x^66 +
    (coord u 23)*x^67 +
    (coord u 24)*x^73 +
    (coord u 25)*x^75 +
    (coord u 26)*x^78 +
    (coord u 27)*x^80 +
    (coord u 28)*x^91 +
    (coord u 29)*x^93 +
    (coord u 30)*x^94 +
    (coord u 31)*x^107 +
    (coord u 32)*x^109 +
    (coord u 33)*x^125 +
    (coord u 34)*x^141 := by
  simp only [coord]
  ring

set_option maxHeartbeats 0 in
theorem quadrics (u : Fin 12 → K) :
    (coord u 2)*(coord u 2) = 3*(coord u 1)*(coord u 3) ∧
    (coord u 2)*(coord u 5) = 2*(coord u 1)*(coord u 7) ∧
    3*(coord u 3)*(coord u 5) = 2*(coord u 2)*(coord u 7) ∧
    (coord u 5)*(coord u 5) = 4*(coord u 1)*(coord u 9) ∧
    (coord u 5)*(coord u 7) = 2*(coord u 2)*(coord u 9) ∧
    (coord u 5)*(coord u 11) = 2*(coord u 1)*(coord u 16) ∧
    (coord u 7)*(coord u 7) = 3*(coord u 3)*(coord u 9) ∧
    (coord u 7)*(coord u 11) = (coord u 2)*(coord u 16) ∧
    2*(coord u 9)*(coord u 11) = (coord u 5)*(coord u 16) ∧
    (coord u 11)*(coord u 11) = 4*(coord u 1)*(coord u 22) ∧
    (coord u 11)*(coord u 16) = 2*(coord u 5)*(coord u 22) ∧
    (coord u 12)*(coord u 12) = 3*(coord u 6)*(coord u 18) ∧
    (coord u 16)*(coord u 16) = 4*(coord u 9)*(coord u 22) ∧
    (coord u 20)*(coord u 20) = 4*(coord u 15)*(coord u 24) ∧
    (coord u 20)*(coord u 26) = 2*(coord u 15)*(coord u 28) ∧
    (coord u 20)*(coord u 30) = 2*(coord u 15)*(coord u 31) ∧
    (coord u 23)*(coord u 23) = 3*(coord u 18)*(coord u 27) ∧
    2*(coord u 24)*(coord u 26) = (coord u 20)*(coord u 28) ∧
    2*(coord u 24)*(coord u 30) = (coord u 20)*(coord u 31) ∧
    (coord u 26)*(coord u 26) = 4*(coord u 15)*(coord u 32) ∧
    (coord u 26)*(coord u 28) = 2*(coord u 20)*(coord u 32) ∧
    (coord u 26)*(coord u 30) = 2*(coord u 15)*(coord u 33) ∧
    (coord u 26)*(coord u 31) = (coord u 20)*(coord u 33) ∧
    (coord u 28)*(coord u 28) = 4*(coord u 24)*(coord u 32) ∧
    (coord u 28)*(coord u 30) = (coord u 20)*(coord u 33) ∧
    (coord u 28)*(coord u 31) = 2*(coord u 24)*(coord u 33) ∧
    (coord u 30)*(coord u 30) = 3*(coord u 15)*(coord u 34) ∧
    2*(coord u 30)*(coord u 31) = 3*(coord u 20)*(coord u 34) ∧
    2*(coord u 30)*(coord u 32) = (coord u 26)*(coord u 33) ∧
    2*(coord u 30)*(coord u 33) = 3*(coord u 26)*(coord u 34) ∧
    (coord u 31)*(coord u 31) = 3*(coord u 24)*(coord u 34) ∧
    2*(coord u 31)*(coord u 32) = (coord u 28)*(coord u 33) ∧
    2*(coord u 31)*(coord u 33) = 3*(coord u 28)*(coord u 34) ∧
    (coord u 33)*(coord u 33) = 3*(coord u 32)*(coord u 34) := by
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩ <;> simp only [coord] <;> ring

end PEqualNP.Outside.L_gct_238.ProjectiveCoefficients
