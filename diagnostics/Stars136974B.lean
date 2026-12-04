import PEqualNP.Defs
namespace PEqualNP.Outside.Grant136974Stars
abbrev V := Fin 10
abbrev M := Finset V
abbrev R := Finset (V × M)
def nbh : V → M := ![{1,7},{0,7},{5,6},{5,8},{8,9},{2,3,8},{2,7,9},{0,1,6,9},{3,4,5,9},{4,6,7,8}]
def edges : Finset (V × V) := {(0,1),(0,7),(1,7),(2,5),(2,6),(3,5),(3,8),(4,8),(4,9),(5,8),(6,7),(6,9),(7,9),(8,9)}
theorem card_edges : edges.card=14 := by decide
theorem common : ∀ u v : V,u≠v → (nbh u ∩ nbh v).card≤1 := by decide +kernel
theorem vertexCover : ∀ s : M,(∀ p ∈ edges,p.1 ∈ s ∨ p.2 ∈ s) → 6≤s.card := by decide +kernel
def edge (i j : V) : V×V := (min i j,max i j)
def atoms (p : V×M) : Finset (V×V) := p.2.image (edge p.1)
def events (r : R) : Finset (V×V) := r.biUnion atoms
def legal (r : R) : Prop := ∀ p∈r,p.2⊆nbh p.1
def avail (xs : List M) (m : M) : Prop := m.card≤1 ∨ m∈xs
inductive Bank : List M → ℕ → Prop
 | nil : Bank [] 0
 | gate {xs k a b} : Bank xs k → avail xs a → avail xs b → Bank ((a∪b)::xs) (k+1)

theorem rectangle (a b : M) (inside : ∀ i∈a,b⊆nbh i) : a.card≤1 ∨ b.card≤1 := by
 by_cases ha : a.card≤1
 · exact Or.inl ha
 right
 obtain ⟨i,hi,j,hj,diff⟩ := Finset.one_lt_card.mp (show 1<a.card by omega)
 have sub : b⊆nbh i ∩ nbh j := Finset.subset_inter (inside i hi) (inside j hj)
 exact (Finset.card_le_card sub).trans (common i j diff)

theorem free (r : R) (hf : ∀p∈r,p.2.card≤1) : (events r).card≤r.card := by
 induction r using Finset.induction_on with
 | empty => simp [events]
 | @insert p r hn ih =>
  have hp := hf p (Finset.mem_insert_self _ _)
  have old := ih (fun q hq => hf q (Finset.mem_insert_of_mem hq))
  have one : (atoms p).card≤1 := Finset.card_image_le.trans hp
  have split : events (insert p r)=atoms p ∪ events r := by simp [events]
  rw [split,Finset.card_insert_of_notMem hn]
  have h := Finset.card_union_le (atoms p) (events r)
  omega

theorem usage {xs k} (P : Bank xs k) (r : R) (L : legal r)
 (uses : ∀ q∈r,avail xs q.2) : (events r).card≤r.card+k := by
 induction P generalizing r with
 | nil =>
  have t := free r (fun q h => by simpa [avail] using uses q h)
  omega
 | @gate xs k a b P aOK bOK ih =>
  classical
  by_cases old : ∀ q∈r,avail xs q.2
  · have := ih r L old
    omega
  push Not at old
  obtain ⟨p,hp,bad⟩ := old
  have forced (q : V×M) (hq : q∈r) (no : ¬ avail xs q.2) : q.2=a∪b := by
   rcases uses q hq with x|x
   · exact False.elim (no (Or.inl x))
   · rcases List.mem_cons.mp x with e|e
     · exact e
     · exact False.elim (no (Or.inr e))
  have eq := forced p hp bad
  have leftover (q : V×M) (hq : q∈r.erase p) : avail xs q.2 := by
   obtain ⟨np,mq⟩ := Finset.mem_erase.mp hq
   by_contra no
   have e := (forced q mq no).trans eq.symm
   have ce : q.1=p.1 := by
    by_contra diff
    have m : q.2⊆nbh q.1 ∩ nbh p.1 := Finset.subset_inter (L q mq) (e ▸ L p hp)
    exact no (Or.inl ((Finset.card_le_card m).trans (common q.1 p.1 diff)))
   exact np (Prod.ext ce e)
  let r' := insert (p.1,a) (insert (p.1,b) (r.erase p))
  have sub : a∪b⊆nbh p.1 := eq ▸ L p hp
  have l' : legal r' := by
   intro q hq
   simp only [r',Finset.mem_insert] at hq
   rcases hq with rfl|rfl|m
   · exact Finset.Subset.trans Finset.subset_union_left sub
   · exact Finset.Subset.trans Finset.subset_union_right sub
   · exact L _ (Finset.mem_of_mem_erase m)
  have u' : ∀ q∈r',avail xs q.2 := by
   intro q hq
   simp only [r',Finset.mem_insert] at hq
   rcases hq with rfl|rfl|m
   · exact aOK
   · exact bOK
   · exact leftover q m
  have ev : events r=events r' := by
   rw [← Finset.insert_erase hp] at ⊢
   simp only [events,r',Finset.biUnion_insert,atoms,eq,Finset.image_union,Finset.union_assoc]
  have cap : r'.card≤r.card+1 := by
   have h1 := Finset.card_insert_le (p.1,a) (insert (p.1,b) (r.erase p))
   have h2 := Finset.card_insert_le (p.1,b) (r.erase p)
   have h3 := Finset.card_erase_of_mem hp
   have h4 : 0<r.card := Finset.card_pos.mpr ⟨p,hp⟩
   dsimp [r']
   omega
  have bound := ih r' l' u'
  rw [ev]
  omega

theorem price {xs k} (P : Bank xs k) (r : R) (L : legal r)
 (uses : ∀ q∈r,avail xs q.2) (coverage : edges⊆events r)
 (products top : ℕ) (gates : r.card≤products) (joins : products≤top+1) :
 19≤k+products+top := by
 have incident (p : V×V) (hp : p∈edges) : p.1∈r.image Prod.fst ∨ p.2∈r.image Prod.fst := by
  obtain ⟨w,hw,inside⟩ := Finset.mem_biUnion.mp (coverage hp)
  obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp inside
  have mem : w.1∈r.image Prod.fst := Finset.mem_image_of_mem _ hw
  subst p
  rcases le_total w.1 v with h|h
  · left;simpa [edge,min_eq_left h] using mem
  · right;simpa [edge,max_eq_left h] using mem
 have vc := vertexCover (r.image Prod.fst) incident
 have num : (r.image Prod.fst).card≤r.card := Finset.card_image_le
 have lo := usage P r L uses
 have sz := Finset.card_le_card coverage
 rw [card_edges] at sz
 omega
end PEqualNP.Outside.Grant136974Stars
