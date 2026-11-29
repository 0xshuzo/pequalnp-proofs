import Mathlib
import PEqualNP.Defs

namespace Sparse17162
open Finset

/-- A zero-slack eligible cover cannot pay even one excess edge. -/
theorem count {V : Type*} [DecidableEq V] (U T : Finset V) (inside outside deg : V → ℕ)
    (E : ℕ) (cap : ∀ v ∈ U, outside v + (if v ∈ T then 1 else 0) ≤ 2)
    (min : ∀ v ∈ T, inside v + 1 ≤ deg v)
    (degreeMass : (∑ v ∈ T, deg v) ≤ 2*T.card+2)
    (small : T.card ≤ 1 → (∑ v ∈ T, inside v) ≤ 2*T.card)
    (sub : T ⊆ U) (accounts : 2*E = (∑ v ∈ T, inside v) + 2*(∑ v ∈ U, outside v)) :
    E ≤ 2*U.card := by
  classical
  have flags : (∑ v ∈ U, (if v ∈ T then 1 else 0 : ℕ)) = T.card := by
    have sets : U.filter (fun v => v∈T) = T := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun h => ⟨sub h,h⟩⟩
    simp only [Finset.sum_boole,sets,Nat.cast_id]
  have exits := Finset.sum_le_sum cap
  rw [Finset.sum_add_distrib, flags] at exits
  simp only [Finset.sum_const, smul_eq_mul] at exits
  have introCost := Finset.sum_le_sum min
  rw [Finset.sum_add_distrib] at introCost
  simp only [Finset.sum_const, smul_eq_mul, Nat.mul_one] at introCost
  by_cases h : T.card ≤ 1
  · have := small h
    omega
  · omega

theorem ambient {V : Type*} [Fintype V] [DecidableEq V] (T : Finset V) (deg : V → ℕ)
    (low : ∀ v, 2 ≤ deg v) (sum : (∑ v,deg v) ≤ 2*Fintype.card V+2) :
    (∑ v∈T,deg v) ≤ 2*T.card+2 := by
  classical
  have other := Finset.sum_le_sum (s := Tᶜ) (f := fun _ => 2) (g := deg) (fun i _ => low i)
  simp only [Finset.sum_const, smul_eq_mul] at other
  have joined := Finset.sum_add_sum_compl T deg
  have cards := Finset.card_add_card_compl T
  omega

end Sparse17162
namespace Sparse17162
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def hits (T : Finset V) (x : V) : ℕ := ∑ y ∈ T, if G.Adj x y then 1 else 0

lemma hits_eq (T : Finset V) (x : V) : hits G T x = ((G.neighborFinset x) ∩ T).card := by
  classical
  have sets : T.filter (fun z => G.Adj x z) = G.neighborFinset x ∩ T := by
    ext z
    simp [and_comm]
  simp only [hits,Finset.sum_boole,sets,Nat.cast_id]

lemma hits_pos {T : Finset V} {x : V} : 0 < hits G T x ↔ ∃ y∈T,G.Adj x y := by
  classical
  rw [hits_eq, Finset.card_pos]
  simp [Finset.Nonempty, and_comm]

lemma hits_partition (T : Finset V) (x : V) : hits G T x + hits G Tᶜ x = G.degree x := by
  classical
  calc
    _ = hits G Finset.univ x := Finset.sum_add_sum_compl T _
    _ = _ := by simp [hits_eq]

lemma symmetric (A B : Finset V) : (∑ x∈A,hits G B x) = ∑ x∈B,hits G A x := by
  classical
  unfold hits
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => by by_cases h : G.Adj x y <;> simp [h,G.adj_comm y x]))

/-- On a minimum-degree-two board with at most one excess edge, a zero-slack
cover with a private neighbor at every vertex has size at least half the edge count. -/
theorem graph_count (U : Finset V) (E : ℕ)
    (cover : ∀ x y,G.Adj x y → x∈U ∨ y∈U)
    (privateNeighbor : ∀ x∈U, ∃ y∈Uᶜ,G.Adj x y)
    (price : ∀ x∈U,hits G Uᶜ x + (if 0<hits G U x then 1 else 0) ≤ 2)
    (degree : ∀ x, 2 ≤ G.degree x) (mass : (∑ x,G.degree x) = 2*E)
    (sparse : E ≤ Fintype.card V + 1) : E ≤ 2*U.card := by
  classical
  let T := U.filter fun x => 0 < hits G U x
  have sub : T ⊆ U := Finset.filter_subset ..
  have inT (x : V) : x∈T ↔ x∈U ∧ 0 < hits G U x := Finset.mem_filter
  have support : (∑ v∈T,hits G U v) = ∑ v∈U,hits G U v := by
    apply Finset.sum_subset sub
    intro v vu vt
    exact Nat.eq_zero_of_not_pos (fun h => vt ((inT v).2 ⟨vu,h⟩))
  have rest (x : V) (hx : x∈Uᶜ) : hits G Uᶜ x = 0 := by
    by_contra h
    obtain ⟨y,hy,xy⟩ := (hits_pos G).1 (Nat.pos_of_ne_zero h)
    exact (cover x y xy).elim (Finset.mem_compl.mp hx) (Finset.mem_compl.mp hy)
  have dcOutside : (∑ x∈Uᶜ,G.degree x) = ∑ x∈U,hits G Uᶜ x := by
    rw [symmetric G U Uᶜ]
    apply Finset.sum_congr rfl
    intro x hx
    simpa [rest x hx] using (hits_partition G U x).symm
  have dcInside : (∑ x∈U,G.degree x) = (∑ x∈U,hits G U x)+(∑ x∈U,hits G Uᶜ x) := by
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => (hits_partition G U x).symm
  apply count U T (hits G U) (hits G Uᶜ) (fun x => G.degree x) E
  · intro v vu
    simpa only [inT,vu,true_and] using price v vu
  · intro x hx
    obtain ⟨y,hy,xy⟩ := privateNeighbor x (sub hx)
    have ho := (hits_pos G).2 ⟨y,hy,xy⟩
    have he := hits_partition G U x
    omega
  · exact ambient T (fun x => G.degree x) degree (by omega)
  · intro hT
    calc
      _ ≤ ∑ _x∈T, 2 := by
        apply Finset.sum_le_sum
        intro x hx
        rw [hits_eq]
        have le : G.neighborFinset x ∩ U ⊆ T := by
          intro y hy
          obtain ⟨yn,yu⟩ := Finset.mem_inter.mp hy
          exact (inT y).2 ⟨yu,(hits_pos G).2 ⟨x,sub hx,((G.mem_neighborFinset x y).mp yn).symm⟩⟩
        have := Finset.card_le_card le
        omega
      _ = _ := by simp [Nat.mul_comm]
  · exact sub
  · have total := Finset.sum_add_sum_compl U (fun x => G.degree x)
    rw [dcInside,dcOutside,mass,←support] at total
    omega
end Sparse17162
namespace Sparse17162
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def Covers (U : Finset V) : Prop := ∀ a b, G.Adj a b → a∈U ∨ b∈U

theorem affordable (U R : Finset V) (E b : ℕ)
    (cu : Covers G U) (cr : Covers G R) (cl : Covers G Rᶜ)
    (paid : U.card ≤ b)
    (localCost : ∀ x∈U,hits G Uᶜ x + (if 0<hits G U x then 1 else 0) + U.card ≤ 2+b)
    (degree : ∀ x, 2 ≤ G.degree x) (mass : (∑ x,G.degree x) = 2*E)
    (sparse : E ≤ Fintype.card V + 1) :
    ∃ W : Finset V, Covers G W ∧ E+W.card ≤ Fintype.card V+b := by
  classical
  by_contra missing
  have bad (W : Finset V) (cw : Covers G W) : Fintype.card V+b < E+W.card := by
    by_contra! good
    exact missing ⟨W,cw,good⟩
  have bu := bad U cu
  have eq : b = U.card := by omega
  have size : E = Fintype.card V+1 := by omega
  have privateNeigh : ∀ x∈U,∃ y∈Uᶜ,G.Adj x y := by
    intro x xu
    by_contra none
    have erased : Covers G (U.erase x) := by
      intro a c ac
      by_cases ax : a=x
      · subst a
        right
        apply Finset.mem_erase.mpr
        refine ⟨ac.ne.symm,?_⟩
        by_contra hc
        exact none ⟨c,Finset.mem_compl.mpr hc,ac⟩
      by_cases cx : c=x
      · subst c
        left
        apply Finset.mem_erase.mpr
        refine ⟨ax,?_⟩
        by_contra ha
        exact none ⟨a,Finset.mem_compl.mpr ha,ac.symm⟩
      exact (cu a c ac).imp (fun h => Finset.mem_erase.mpr ⟨ax,h⟩) (fun h => Finset.mem_erase.mpr ⟨cx,h⟩)
    have lower := bad (U.erase x) erased
    rw [Finset.card_erase_of_mem xu] at lower
    have pos := Finset.card_pos.mpr ⟨x,xu⟩
    omega
  have floor := graph_count G U E cu privateNeigh
    (fun x hx => by have := localCost x hx; omega) degree mass sparse
  have h1 := bad R cr
  have h2 := bad Rᶜ cl
  have h3 := Finset.card_add_card_compl R
  omega
end Sparse17162
