import PEqualNP.Defs

namespace PEqualNP.Outside.ForestBudget165
open Finset

/-- The erased root may denote a learned clause with any number of subsequent reads. -/
theorem budget (r : Nat) (g : Finset Nat) (parent : Nat × Bool → Nat)
    (w fee : Nat → Nat)
    (within : g ⊆ range (r+1)) (external : ∀ j∉g,w j=0 ∧ fee j=0)
    (eqn : ∀ j∈g, w j+fee j = 1+(w (parent (j,false))+w (parent (j,true))))
    (prior : ∀ j∈g,∀ b,parent (j,b)<j)
    (port : ∀ a∈g.product (univ : Finset Bool),∀ b∈g.product (univ : Finset Bool),
      w (parent a)≠0 → parent a=parent b → a=b) :
    w r+∑j∈g,fee j ≤ g.card := by
  classical
  let J := g.product (univ : Finset Bool)
  let H := J.filter (fun e=>w (parent e)≠0)
  have allw : (∑j∈range (r+1),w j)=∑j∈g,w j := by
    symm
    exact sum_subset within (fun j _ nj => (external j nj).1)
  have left : (∑j∈g,w j)+(∑j∈g,fee j)=g.card+∑e∈J,w (parent e) := by
    rw [←sum_add_distrib]
    have h := sum_congr rfl eqn
    rw [h,sum_add_distrib]
    simp only [sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
    congr 1
    change _ = ∑ e ∈ g ×ˢ (Finset.univ : Finset Bool), w (parent e)
    rw [Finset.sum_product]
    apply sum_congr rfl
    intro j _
    have both : (Finset.univ : Finset Bool)={false,true} := by decide
    simp [both,Nat.add_comm]
  have keep : (∑e∈J,w (parent e))=∑e∈H,w (parent e) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro e he excluded
    by_contra live
    exact excluded (mem_filter.mpr ⟨he,live⟩)
  have inj : ∀ a∈H,∀ b∈H,parent a=parent b→a=b := by
    intro a ha b hb
    obtain ⟨ap,aw⟩ := mem_filter.mp ha
    exact port a ap b (mem_filter.mp hb).1 aw
  have sub : H.image parent ⊆ range r := by
    intro k hk
    obtain ⟨⟨j,b⟩,h,rfl⟩ := mem_image.mp hk
    have site := (mem_product.mp (mem_filter.mp h).1).1
    have inside := mem_range.mp (within site)
    exact mem_range.mpr ((prior _ site b).trans_le (by omega))
  have bound : (∑ e∈H,w (parent e))≤∑j∈range r,w j := by
    calc
      _ = ∑ j∈H.image parent,w j := (sum_image inj).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (by simp)
  rw [←allw,sum_range_succ,keep] at left
  omega

/-- Split each retained physical inference between its principal tree and the cut forest. -/
theorem stage (r : Nat) (g cuts : Finset Nat) (parent : Nat × Bool → Nat) (w : Nat → Nat)
    (within : g ⊆ range (r+1)) (cs : cuts ⊆ g) (outside : ∀ j∉g,w j=0)
    (z : ∀ j∈cuts,w j=0)
    (ordinary : ∀ j∈g,j∉cuts → w j=1+(w (parent (j,false))+w (parent (j,true))))
    (prior : ∀ j∈g,∀ b,parent (j,b)<j)
    (port : ∀ a∈g.product (univ : Finset Bool),∀ b∈g.product (univ : Finset Bool),
      w (parent a)≠0 → parent a=parent b → a=b) :
    w r + ∑ j∈cuts,(1+(w (parent (j,false))+w (parent (j,true)))) ≤ g.card := by
  classical
  let cost := fun j => 1+(w (parent (j,false))+w (parent (j,true)))
  let fee := fun j=>if j∈cuts then cost j else 0
  have ext (j) (hj : j∉g) : w j=0 ∧ fee j=0 :=
    ⟨outside j hj,by simp [fee,show j∉cuts from fun h=>hj (cs h)]⟩
  have eqn (j) (hj : j∈g) : w j+fee j=cost j := by
    by_cases m : j∈cuts
    · simp [fee,m,z j m]
    · simp [fee,m,cost,ordinary j hj m]
  have a := budget r g parent w fee within ext eqn prior port
  have sc : (∑j∈g,fee j) = ∑j∈cuts,cost j := by
    calc
      _ = ∑j∈cuts,fee j := (sum_subset cs (fun _ _ no=>if_neg no)).symm
      _ = _ := sum_congr rfl (fun _ h=>if_pos h)
  rw [sc] at a
  exact a
end PEqualNP.Outside.ForestBudget165
