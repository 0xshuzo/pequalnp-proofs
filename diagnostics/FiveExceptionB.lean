import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_238.Five
theorem anisotropy : ∀ u v : ZMod 13,
    4436*u^2-9403*u*v+4436*v^2=0 → u=0 ∧ v=0 := by decide +kernel
theorem quadratic (a b : ℤ) (primitive : IsCoprime a b) :
    4436*a^2-9403*a*b+4436*b^2≠0 := by
  intro h
  have hh : (4436:ZMod 13)*(a:ZMod 13)^2-9403*(a:ZMod 13)*(b:ZMod 13)+4436*(b:ZMod 13)^2=0 := by
    exact_mod_cast congrArg (Int.castRingHom (ZMod 13)) h
  obtain ⟨ah,bh⟩:=anisotropy _ _ hh
  obtain ⟨r,s,eq⟩:=primitive
  have cert : (r:ZMod 13)*a+(s:ZMod 13)*b=1 := by
    exact_mod_cast congrArg (Int.castRingHom (ZMod 13)) eq
  rw [ah,bh] at cert
  norm_num at cert
  exact (by decide : (0:ZMod 13) ≠ 1) cert

def support (a b : ℤ) : Finset ℤ := {0,a,-a,b,-b}
def exponents (a b : ℤ) : Finset ℤ :=
  (support a b).biUnion fun i=>(support a b).biUnion fun j=>(support a b).image fun k=>i+j+k

def grid : List (ℤ × ℤ) := [(1,1),(1,2),(2,1),(1,3),(3,1),(1,4),(4,1),(2,3),(3,2)]
set_option maxHeartbeats 0 in
theorem exceptionCount : ∀ t : Fin 9, (exponents (grid[t.val]!).1 (grid[t.val]!).2).card≤21 := by decide +kernel

theorem modeScale (a b c d : ℤ) : (exponents (a*d) (b*d)).image (fun n=>c+n) =
    (exponents a b).image (fun n=>c+n*d) := by
  classical
  have sp : support (a*d) (b*d) = (support a b).image (fun n=>n*d) := by
    simp [support,Finset.image_insert,neg_mul]
  ext n
  simp only [exponents,sp,Finset.mem_image,Finset.mem_biUnion]
  constructor
  · rintro ⟨_,⟨_,⟨i,hi,rfl⟩,_,⟨j,hj,rfl⟩,_,⟨k,hk,rfl⟩,rfl⟩,rfl⟩
    exact ⟨i+j+k,⟨i,hi,j,hj,k,hk,rfl⟩,by ring⟩
  · rintro ⟨_,⟨i,hi,j,hj,k,hk,rfl⟩,rfl⟩
    exact ⟨i*d+j*d+k*d,⟨_,⟨i,hi,rfl⟩,_,⟨j,hj,rfl⟩,_,⟨k,hk,rfl⟩,rfl⟩,by ring⟩

theorem gridBound (t : Fin 9) (c d : ℤ) :
    ((exponents ((grid[t.val]!).1*d) ((grid[t.val]!).2*d)).image (fun n=>c+n)).card≤21 := by
  rw [modeScale]
  exact Finset.card_image_le.trans (exceptionCount t)
end PEqualNP.Outside.L_gct_238.Five
