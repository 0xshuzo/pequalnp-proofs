import Mathlib
import PEqualNP.Defs
namespace Tangent17162
open PEqualNP.TopForm PEqualNP.MetaComplexity.NestedCover
open Finset
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem witnesses (no4 : NoFourCycle G) (deg : ∀ i,2≤G.degree i) (R T Y : Finset (Fin n))
    (bip : ∀ a b,G.Adj a b → (a∈R ↔ b∉R))
    (row : T ⊆ R) (column : ∀ i∈Y,i∉R)
    (f : Fin n → Fin n) (tangent : ∀ p∈T, G.Adj p (f p))
    (unique : ∀ p∈T,∀ t∈T,G.Adj t (f p) → t=p)
    (skip : ∀ p∈T,f p∉Y) :
    ∃ A : Fin n → Finset (Fin n),
      (∀ y∈Y,∀ p∈T,∃ a∈A p,G.Adj y a) ∧
      (∀ p∈T,(∀ a∈A p,∀ b∈A p,¬G.Adj a b) ∧ T.erase p⊆A p ∧ ∃ a∈A p,G.Adj p a) := by
  classical
  let A (p : Fin n) := insert (f p) (R.filter fun r => ¬G.Adj (f p) r)
  refine ⟨A,?_,?_⟩
  · intro y hy p hp
    have yp : y≠f p := fun e => skip _ hp (e ▸ hy)
    have two : 1 < (G.neighborFinset y).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact deg y
    obtain ⟨a,ay,b,by',ab⟩ := one_lt_card.mp two
    have ay' := (G.mem_neighborFinset y a).mp ay
    have by'' := (G.mem_neighborFinset y b).mp by'
    have rowOf {z} (h : G.Adj y z) : z∈R := by
      by_contra nz
      exact column _ hy ((bip y z h).2 nz)
    by_cases blocked : G.Adj (f p) a
    · have free : ¬G.Adj (f p) b := by
        intro both
        exact ab (card_le_one.mp (no4 y (f p) yp) a (mem_filter.mpr ⟨mem_univ _,ay',blocked⟩)
          b (mem_filter.mpr ⟨mem_univ _,by'',both⟩))
      exact ⟨b,mem_insert_of_mem (mem_filter.mpr ⟨rowOf by'',free⟩),by''⟩
    · exact ⟨a,mem_insert_of_mem (mem_filter.mpr ⟨rowOf ay',blocked⟩),ay'⟩
  · intro p hp
    refine ⟨?_,?_,f p,mem_insert_self ..,tangent p hp⟩
    · intro a ha b hb ab
      rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
      · exact G.loopless.irrefl _ ab
      · exact (mem_filter.mp hb).2 ab
      · exact (mem_filter.mp ha).2 ab.symm
      · exact ((bip _ _ ab).1 (mem_filter.mp ha).1) (mem_filter.mp hb).1
    · intro v hv
      obtain ⟨ne,vt⟩ := mem_erase.mp hv
      exact mem_insert_of_mem (mem_filter.mpr ⟨row vt,fun h => ne (unique p hp v vt h.symm)⟩)
end Tangent17162
