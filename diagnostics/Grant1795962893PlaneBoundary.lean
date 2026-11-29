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

namespace Plane17267
def rows : List ℕ := [523, 1046, 2092, 4184, 177, 354, 708, 1416, 2832, 5664, 3137, 6274, 4357]
def cell (p j : Fin 13) : Bool := (rows.getD p.val 0).testBit j.val
abbrev G : SimpleGraph (Fin 26) := SimpleGraph.fromRel fun p j =>
  p.val<13 ∧ 13≤j.val ∧ (rows.getD p.val 0).testBit (j.val-13)=true
instance : DecidableRel G.Adj := by unfold G; infer_instance
def bank : Finset (Fin 26) := Finset.univ.filter (fun i => i.val<13)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem admits_fifteen : possible G bank 15 := by decide +kernel
set_option maxRecDepth 10000 in
theorem no_row_fold : ∀ p q : Fin 13, ∃ j,cell p j=true ∧ cell q j=true := by decide +kernel
set_option maxRecDepth 10000 in
theorem no_col_fold : ∀ p q : Fin 13, ∃ i,cell i p=true ∧ cell i q=true := by decide +kernel

theorem matching_roof {m k : Nat} (Y : Finset (Fin m)) (image : Fin k → Fin m)
    (injected : Function.Injective image) (clear : ∀ i,image i∉Y) : k+Y.card≤m := by
  classical
  let S := Finset.univ.image image
  have eq : S.card=k := by simp [S,Finset.card_image_of_injective _ injected]
  have ds : Disjoint S Y := by
    apply Finset.disjoint_left.mpr
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact clear j
  have a := Finset.card_le_univ (S∪Y)
  rw [Finset.card_union_of_disjoint ds,eq,Fintype.card_fin] at a
  exact a
end Plane17267
end Carrier3722
