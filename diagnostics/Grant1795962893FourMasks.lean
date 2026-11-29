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

abbrev graph (rs : List ℕ) : SimpleGraph (Fin 10) := SimpleGraph.fromRel fun x y =>
  x.val<5 ∧ 5≤y.val ∧ (rs.getD x.val 0).testBit (y.val-5)=true
instance (rs : List ℕ) : DecidableRel (graph rs).Adj := by unfold graph; infer_instance
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem possible_mono {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (U : Finset (Fin n)) {b k : ℕ}
    (le : b≤k) (p : possible G U b) : possible G U k := by
  obtain ⟨c,l,bound,shared⟩ := p
  exact ⟨c,l.trans le,fun x => (bound x).trans (by omega),fun h => shared (le.trans h)⟩

theorem maskT155 : ∀ U : Finset (Fin 10), ¬possible (graph [3, 5, 10, 20, 25]) U 5 := by decide +kernel
theorem maskT335 : ∀ U : Finset (Fin 10), ¬possible (graph [3, 5, 9, 18, 28]) U 5 := by decide +kernel
theorem maskThree : ∀ U : Finset (Fin 10), ¬possible (graph [3, 5, 10, 22, 25]) U 6 := by decide +kernel
theorem maskFour : ∀ U : Finset (Fin 10), ¬possible (graph [3, 5, 9, 17, 30]) U 6 := by decide +kernel
end Carrier3722
