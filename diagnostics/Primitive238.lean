import PEqualNP.Defs

namespace PEqualNP.Outside.Primitive238
open Finset
variable {K : Type*} [Field K]

def conv (a b : Nat → K) (n : Nat) : K :=
  ∑ i ∈ Finset.range (n+1), a i * b (n-i)

def starts (a : Nat → K) (r : Nat) : Prop :=
  a r ≠ 0 ∧ ∀ i < r, a i = 0

theorem conv_below (a b : Nat → K) (r s : Nat)
    (pa : ∀ i < r, a i=0) (pb : ∀ i < s, b i=0) {n : Nat} (lt : n < r+s) :
    conv a b n=0 := by
  apply Finset.sum_eq_zero
  intro i hi
  by_cases small : i<r
  · simp [pa i small]
  · have : n-i<s := by
      have bound := Finset.mem_range.mp hi
      omega
    simp [pb _ this]

theorem conv_start (a b : Nat → K) (r s : Nat) (pa : starts a r) (pb : starts b s) :
    starts (conv a b) (r+s) := by
  constructor
  · have e : conv a b (r+s)=a r*b s := by
      unfold conv
      rw [Finset.sum_eq_single r]
      · simp
      · intro j hj ne
        by_cases small : j<r
        · simp [pa.2 j small]
        · have : r+s-j<s := by
            have := Finset.mem_range.mp hj
            omega
          simp [pb.2 _ this]
      · intro h
        exact (h (Finset.mem_range.mpr (by omega))).elim
    rw [e]
    exact mul_ne_zero pa.1 pb.1
  · intro j hj
    exact conv_below _ _ _ _ pa.2 pb.2 hj

def slide (g : Nat) (a : Nat → K) (n : Nat) : K := if g≤n then a (n-g) else 0

theorem slide_below (g : Nat) (a : Nat → K) : ∀ i<g, slide g a i=0 := by
  intro i hi
  simp [slide, Nat.not_le.mpr hi]

def quad (g : Nat) (u : K) (p d : Nat → K) (n : Nat) : K :=
  3*conv p p n-3*u*conv p (slide g d) n+u^2*conv (slide g d) (slide g d) n

theorem quad_start (g s : Nat) (u : K) (p d : Nat → K)
    (three : (3:K)≠0) (ps : starts p s) (sg : s<g) : starts (quad g u p d) (s+s) := by
  have sq := conv_start _ _ _ _ ps ps
  have pd (n : Nat) (hn : n≤s+s) : conv p (slide g d) n=0 :=
    conv_below _ _ _ _ ps.2 (slide_below g d) (by omega)
  have dd (n : Nat) (hn : n≤s+s) : conv (slide g d) (slide g d) n=0 :=
    conv_below _ _ _ _ (slide_below g d) (slide_below g d) (by omega)
  constructor
  · simpa [quad,pd _ le_rfl,dd _ le_rfl] using mul_ne_zero three sq.1
  · intro i hi
    simp [quad,pd _ hi.le,dd _ hi.le,sq.2 _ hi]

/-- Primitive reductions of the small factor and the divided difference both have a unit
leading coordinate, even when the undivided difference vanishes mod the prime. -/
theorem primitive (g r s N : Nat) (u : K) (p d h : Nat → K)
    (three : (3:K)≠0) (ps : starts p s) (ds : starts d r) (sg : s<g)
    (enough : r+(s+s)≤N)
    (jets : ∀ k≤N, conv d (quad g u p d) k = d 0 * p 0^2 * h k) :
    d 0≠0 ∧ p 0≠0 := by
  have qs := quad_start g s u p d three ps sg
  have nz := (conv_start _ _ _ _ ds qs).1
  rw [jets _ enough] at nz
  constructor
  · intro z
    simp [z] at nz
  · intro z
    simp [z] at nz

end PEqualNP.Outside.Primitive238
