import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
open scoped BigOperators
namespace Balance6192
variable {n : ℕ}
theorem sameColour (l r a b : ℕ) (edges : 3*l+b=3*r+a) (three : a+b=3) :
    (a=0 ∧ b=3 ∧ l+1=r) ∨ (a=3 ∧ b=0 ∧ r+1=l) := by omega

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
def entry (i j : Fin n) : ℕ := if G.Adj i j then 1 else 0

theorem degreeSum (S : Finset (Fin n)) (i : Fin n) (allN : ∀ j,G.Adj i j → j∈S) :
    (∑ j∈S,entry G i j) = G.degree i := by
  classical
  have eq : S.filter (G.Adj i) = G.neighborFinset i := by
    ext j
    simp only [Finset.mem_filter,SimpleGraph.mem_neighborFinset]
    exact ⟨And.right,fun h => ⟨allN j h,h⟩⟩
  simp only [entry,←Finset.sum_filter]
  rw [eq]
  simp

theorem cross (L R : Finset (Fin n))
    (lr : ∀ i∈L,∀ j,G.Adj i j → j∈R)
    (rl : ∀ i∈R,∀ j,G.Adj i j → j∈L) :
    (∑ i∈L,G.degree i)=(∑ j∈R,G.degree j) := by
  calc
    _ = ∑ i∈L,∑ j∈R,entry G i j := Finset.sum_congr rfl fun i hi => (degreeSum G R i (lr i hi)).symm
    _ = ∑ j∈R,∑ i∈L,entry G i j := Finset.sum_comm
    _ = ∑ j∈R,∑ i∈L,entry G j i := by
      refine Finset.sum_congr rfl fun j _=> Finset.sum_congr rfl fun i _=> ?_
      simp only [entry,G.adj_comm i j]
    _ = _ := Finset.sum_congr rfl fun j hj=>degreeSum G L j (rl j hj)

theorem charge (L D : Finset (Fin n)) (deg : ∀i∈L,G.degree i+(if i∈D then 1 else 0)=3) :
    (∑i∈L,G.degree i)+(L∩D).card=3*L.card := by
  classical
  have filt : L.filter (fun i => i∈D)=L∩D := by ext i; simp
  have cnt : (∑i∈L,if i∈D then 1 else 0)=(L∩D).card := by rw [←Finset.sum_filter,filt]; simp
  rw [←cnt,←Finset.sum_add_distrib]
  calc
    _ = ∑_i∈L,3 := Finset.sum_congr rfl deg
    _ = _ := by simp [Nat.mul_comm]

theorem partition (L R D : Finset (Fin n))
    (lr : ∀ i∈L,∀ j,G.Adj i j → j∈R)
    (rl : ∀ i∈R,∀ j,G.Adj i j → j∈L)
    (ld : ∀i∈L,G.degree i+(if i∈D then 1 else 0)=3)
    (rd : ∀i∈R,G.degree i+(if i∈D then 1 else 0)=3)
    (d3 : (L∩D).card+(R∩D).card=3) :
    ((L∩D).card=0 ∧ (R∩D).card=3 ∧ L.card+1=R.card) ∨
    ((L∩D).card=3 ∧ (R∩D).card=0 ∧ R.card+1=L.card) := by
  have eq := cross G L R lr rl
  have a := charge G L D ld
  have b := charge G R D rd
  exact sameColour _ _ _ _ (by omega) d3
end Balance6192
