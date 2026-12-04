import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_239.TangentJet
open Polynomial
noncomputable section

theorem cubic_remainder (A B C P Q : ℝ[X]) :
    P*A^3+Q*B^3-(P+Q)*C^3 - 3*C^2*(P*(A-C)+Q*(B-C)) =
      P*(A-C)^2*(A+2*C)+Q*(B-C)^2*(B+2*C) := by ring

theorem tangent (D A B C P Q : ℝ[X]) (r : ℕ)
    (da : D^r ∣ A-C) (db : D^r ∣ B-C)
    (zeroJet : D^(r+r) ∣ P*A^3+Q*B^3-(P+Q)*C^3) :
    D^(r+r) ∣ 3*C^2*(P*(A-C)+Q*(B-C)) := by
  obtain ⟨a,ea⟩ := da
  obtain ⟨b,eb⟩ := db
  obtain ⟨z,ez⟩ := zeroJet
  have rem := cubic_remainder A B C P Q
  rw [ea,eb,ez,pow_add] at rem
  refine ⟨z-P*a^2*(A+2*C)-Q*b^2*(B+2*C),?_⟩
  rw [pow_add]
  rw [ea,eb]
  linear_combination -rem

theorem recover_linear (D A B C P Q : ℝ[X]) (r : ℕ)
    (good : IsCoprime (D^(r+r)) (3*C^2))
    (da : D^r ∣ A-C) (db : D^r ∣ B-C)
    (hf : D^(r+r) ∣ P*A^3+Q*B^3-(P+Q)*C^3) :
    D^(r+r) ∣ P*(A-C)+Q*(B-C) := by
  have h := tangent D A B C P Q r da db hf
  obtain ⟨u,v,huv⟩ := good
  obtain ⟨w,hw⟩ := h
  let L := P*(A-C)+Q*(B-C)
  refine ⟨u*L+v*w,?_⟩
  change L = D^(r+r)*(u*L+v*w)
  have d : (3*C^2)*L = D^(r+r)*w := hw
  calc L = (u*D^(r+r)+v*(3*C^2))*L := by rw [huv,one_mul]
       _ = D^(r+r)*(u*L)+v*((3*C^2)*L) := by ring
       _ = _ := by rw [d]; ring

end
end PEqualNP.Outside.L_gct_239.TangentJet
