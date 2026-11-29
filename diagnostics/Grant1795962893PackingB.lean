import PEqualNP.Defs
namespace Carrier3722
def outer {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (U : Finset (Fin n)) (x : Fin n) :=
  (G.neighborFinset x) \ U

def need {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (U : Finset (Fin n)) (x : Fin n) :=
  (outer G U x).card + if ∃y∈U,G.Adj x y then 1 else 0

def possible {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (U : Finset (Fin n)) (b : ℕ) :=
  (∀ x y,G.Adj x y → x∈U ∨ y∈U) ∧ U.card≤b ∧
  (∀x,need G U x+U.card≤2+b) ∧
  (b≤U.card+1 → ∀x y,3≤(outer G U x).card → 3≤(outer G U y).card → x=y)

instance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (U : Finset (Fin n)) (b : ℕ) :
    Decidable (possible G U b) := by unfold possible; infer_instance

end Carrier3722
namespace Carrier3722

theorem hubMatching {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n)
    (Y : Finset (Fin n)) (neighbors : ∀ y∈Y,G.Adj x y)
    (other : ∃ z,G.Adj x z ∧ z∉Y)
    (endpt : Fin k × Bool → Fin n) (inj : Function.Injective endpt)
    (edges : ∀ i,G.Adj (endpt (i,false)) (endpt (i,true)))
    (avoid : ∀ t,endpt t≠x ∧ endpt t∉Y)
    (U : Finset (Fin n)) (b : ℕ) (profile : possible G U b) : k+Y.card≤b := by
  classical
  obtain ⟨cover,paid,localPrice,_⟩ := profile
  let pick (i : Fin k) := endpt (i,decide (endpt (i,false)∉U))
  have good (i : Fin k) : pick i∈U := by
    by_cases h : endpt (i,false)∈U
    · simpa [pick,h] using h
    · simpa [pick,h] using (cover _ _ (edges i)).resolve_left h
  have unique : Function.Injective pick := by
    intro a c h
    exact congrArg Prod.fst (inj h)
  let S := Finset.univ.image pick
  have size : S.card=k := by simp [S,Finset.card_image_of_injective _ unique]
  have covered : S⊆U := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact good i
  have sys (i) (hi : i∈S) : i≠x ∧ i∉Y := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact avoid _
  let A := Y∩U
  let B := Y\U
  have split : A.card+B.card=Y.card := by
    have ds : Disjoint A B := Finset.disjoint_left.mpr (fun w ha hb => (Finset.mem_sdiff.mp hb).2 (Finset.mem_inter.mp ha).2)
    have un : A∪B=Y := by ext; simp [A,B]
    rw [←Finset.card_union_of_disjoint ds,un]
  have dis : Disjoint S A := Finset.disjoint_left.mpr (fun t ht ha => (sys t ht).2 (Finset.mem_inter.mp ha).1)
  have sum : (S∪A).card=k+A.card := by rw [Finset.card_union_of_disjoint dis,size]
  have core : S∪A⊆U := Finset.union_subset covered Finset.inter_subset_right
  have small := Finset.card_le_card core
  rw [sum] at small
  by_cases xu : x∈U
  · have xY : x∉Y := fun hx => (neighbors x hx).ne rfl
    have fresh : x∉S∪A := by
      intro h
      rcases Finset.mem_union.mp h with hs|ha
      · exact (sys x hs).1 rfl
      · exact xY (Finset.mem_inter.mp ha).1
    have spend := Finset.card_le_card (Finset.insert_subset xu core)
    rw [Finset.card_insert_of_notMem fresh,sum] at spend
    have outerSub : B⊆outer G U x := by
      intro i hi
      obtain ⟨iy,iu⟩ := Finset.mem_sdiff.mp hi
      exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x i).mpr (neighbors i iy),iu⟩
    have lim := localPrice x
    by_cases seen : ∃ z∈U,G.Adj x z
    · have l := Finset.card_le_card outerSub
      rw [need,if_pos seen] at lim
      omega
    · obtain ⟨z,zx,zy⟩ := other
      have zU : z∉U := fun h => seen ⟨z,h,zx⟩
      have zB : z∉B := fun h => zy (Finset.mem_sdiff.mp h).1
      have zz : z∈outer G U x := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x z).mpr zx,zU⟩
      have more := Finset.card_le_card (Finset.insert_subset zz outerSub)
      rw [Finset.card_insert_of_notMem zB] at more
      rw [need,if_neg seen] at lim
      omega
  · have subset : Y⊆U := fun y hy => (cover _ _ (neighbors y hy)).resolve_left xu
    have eq : A=Y := Finset.inter_eq_left.mpr subset
    rw [eq] at small
    omega
end Carrier3722
