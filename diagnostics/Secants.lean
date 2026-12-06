import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_465_aux.Secants

/-- Three affine moment coordinates of a point on the chord joining parameters a and b. -/
def coord {F : Type*} [Field F] (a b u : F) (i : ℕ) : F :=
  (1-u)*a^i + u*b^i

/-- Chords with four distinct endpoints on the twisted cubic are skew, in every characteristic. -/
theorem skew {F : Type*} [Field F] {a b c d u v : F}
    (ca : c≠a) (cb : c≠b) (da : d≠a) (db : d≠b) (dc : d≠c)
    (p1 : coord a b u 1 = coord c d v 1)
    (p2 : coord a b u 2 = coord c d v 2)
    (p3 : coord a b u 3 = coord c d v 3) : False := by
  unfold coord at p1 p2 p3
  have z : v*((d-a)*(d-b)*(d-c))=0 := by
    linear_combination -p3 + (a+b+c)*p2 - (a*b+a*c+b*c)*p1
  have vz : v=0 := (mul_eq_zero.mp z).resolve_right
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr da) (sub_ne_zero.mpr db)) (sub_ne_zero.mpr dc))
  subst v
  have bad : (c-a)*(c-b)=0 := by
    linear_combination -p2 + (a+b)*p1
  exact (mul_ne_zero (sub_ne_zero.mpr ca) (sub_ne_zero.mpr cb)) bad

/-- Two chords sharing a left endpoint meet only at that endpoint. -/
theorem sole_meeting {F : Type*} [Field F] {a b c u v : F}
    (ba : b≠a) (ca : c≠a) (cb : c≠b)
    (p1 : coord a b u 1 = coord a c v 1)
    (p2 : coord a b u 2 = coord a c v 2) : u=0 ∧ v=0 := by
  unfold coord at p1 p2
  have z : v*((c-a)*(c-b))=0 := by
    linear_combination -p2 + (a+b)*p1
  have vz : v=0 := (mul_eq_zero.mp z).resolve_right
    (mul_ne_zero (sub_ne_zero.mpr ca) (sub_ne_zero.mpr cb))
  subst v
  have ub : u*(b-a)=0 := by linear_combination p1
  exact ⟨(mul_eq_zero.mp ub).resolve_right (sub_ne_zero.mpr ba),rfl⟩

end PEqualNP.Outside.L_clb_465_aux.Secants
