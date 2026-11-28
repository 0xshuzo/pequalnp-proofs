import Mathlib
import PEqualNP.Defs

namespace Moore18601
open PEqualNP.TopForm

def Robust {n} (G : SimpleGraph (Fin n)) :=
  ∀S : Finset (Fin n), S.card≤2 → (G.induce (↑S)ᶜ).Connected

theorem noEscape {V : Type} {G : SimpleGraph V} {u v : V}
    (alone : ∀ z, ¬G.Adj u z) (r : G.Reachable u v) : u=v := by
  rcases r with ⟨w⟩
  cases w with
  | nil => rfl
  | cons h _ => exact (alone _ h).elim

theorem atLeastThree {n} (G : SimpleGraph (Fin n)) (r : Robust G) : 3≤n := by
  by_contra! hn
  have w := r Finset.univ (by simpa using (show n≤2 by omega))
  obtain ⟨u⟩ := w.nonempty
  have hu := u.property
  simpa using hu

theorem minimumThree {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : Robust G)
    (large : 4≤n) (v : Fin n) : 3≤G.degree v := by
  classical
  let S := G.neighborFinset v
  by_contra! low
  have sz : S.card≤2 := by simpa [S] using (show G.degree v≤2 by omega)
  have vc : v ∈ Sᶜ := Finset.mem_compl.mpr (by simp [S])
  have con := r S sz
  have sub : Sᶜ ⊆ {v} := by
    intro u hu
    let a : (↑S : Set (Fin n))ᶜ := ⟨v,Finset.mem_compl.mp vc⟩
    let b : (↑S : Set (Fin n))ᶜ := ⟨u,Finset.mem_compl.mp hu⟩
    have isolated (z : (↑S : Set (Fin n))ᶜ) : ¬(G.induce (↑S)ᶜ).Adj a z := by
      intro hz
      apply z.property
      exact G.mem_neighborFinset.mpr hz
    have eq := congrArg Subtype.val (noEscape isolated (con.preconnected a b))
    exact Finset.mem_singleton.mpr eq.symm
  have lim := Finset.card_le_card sub
  have ct := Finset.card_compl_add_card S
  simp only [Finset.card_singleton,Fintype.card_fin] at lim ct
  omega

theorem colorEq {a b c : Fin 2} (h : a≠b) (k : b≠c) : a=c := by
  have ab : a.val≠b.val := fun eq => h (Fin.ext eq)
  have bc : b.val≠c.val := fun eq => k (Fin.ext eq)
  apply Fin.ext
  omega

def shore {n} (col : Fin n → Fin 2) (i : Fin 2) := Finset.univ.filter (fun x => col x=i)

theorem branchMoore {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (four : NoFourCycle G) (col : Fin n → Fin 2) (proper : ∀{x y},G.Adj x y → col x≠col y)
    (x : Fin n) :
    1+(∑y∈G.neighborFinset x, (G.degree y-1))≤(shore col (col x)).card := by
  classical
  let kids (y : Fin n) := (G.neighborFinset y).erase x
  let S := G.neighborFinset x
  have dis : (S : Set (Fin n)).PairwiseDisjoint kids := by
    intro a ha b hb ne
    change Disjoint (kids a) (kids b)
    apply Finset.disjoint_left.mpr
    intro z za zb
    have ax := (G.mem_neighborFinset.mp ha).symm
    have bx := (G.mem_neighborFinset.mp hb).symm
    obtain ⟨zx,az⟩ := Finset.mem_erase.mp za
    obtain ⟨_,bz⟩ := Finset.mem_erase.mp zb
    exact zx (Finset.card_le_one.mp (four a b ne) z
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,G.mem_neighborFinset.mp az,G.mem_neighborFinset.mp bz⟩)
      x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ax,bx⟩))
  have sub : insert x (S.biUnion kids) ⊆ shore col (col x) := by
    intro y hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_insert.mp hy with rfl|yy
    · rfl
    · obtain ⟨v,hv,hy⟩ := Finset.mem_biUnion.mp yy
      exact colorEq (proper (G.mem_neighborFinset.mp (Finset.mem_erase.mp hy).2).symm)
        (proper (G.mem_neighborFinset.mp hv).symm)
  have fresh : x∉S.biUnion kids := by
    intro h
    obtain ⟨v,_,hv⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_erase.mp hv).1 rfl
  have ct := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem fresh,Finset.card_biUnion dis] at ct
  have goods : (∑ v∈S,(kids v).card) = ∑v∈G.neighborFinset x,(G.degree v-1) := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [show kids v=(G.neighborFinset v).erase x from rfl,Finset.card_erase_of_mem
      (G.mem_neighborFinset.mpr (G.mem_neighborFinset.mp hv).symm),SimpleGraph.card_neighborFinset_eq_degree]
  omega
end Moore18601
