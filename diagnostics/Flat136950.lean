import PEqualNP.Defs
namespace PEqualNP.Outside.Grant136950Stars
abbrev V := Fin 10
abbrev M := Finset V
abbrev R := Finset (V × M)
def nbh : V → M := ![{4,5},{6,7},{4,9},{8,9},{0,2,9},{0,6,8},{1,5,7},{1,6,9},{3,5,9},{2,3,4,7,8}]
def edges : Finset (V × V) := {(0,4),(0,5),(1,6),(1,7),(2,4),(2,9),(3,8),(3,9),(4,9),(5,6),(5,8),(6,7),(7,9),(8,9)}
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
def cells (q : M×M) : Finset (V×V) := q.1.biUnion (fun a => q.2.image (edge a))
theorem edgeComm (a b : V) : edge a b=edge b a := by simp [edge,min_comm,max_comm]
theorem literal : (∀ i j : V,edge i j∈edges ↔ j∈nbh i) ∧
 (∀ i : V,edge i i∉edges) ∧ (∀ p∈edges,edge p.1 p.2=p) := by decide +kernel

theorem physicalCells (family : Finset (M×M))
 (agrees : ∀ i j : V, (∃ q∈family,∃ a∈q.1,∃ b∈q.2,
   (a=i ∨ a=j) ∧ (b=i ∨ b=j)) ↔ edge i j∈edges) :
 family.biUnion cells=edges := by
 have inside (q : M×M) (hq : q∈family) (a : V) (ha : a∈q.1) (b : V) (hb : b∈q.2) :
   edge a b∈edges := (agrees a b).mp ⟨q,hq,a,ha,b,hb,Or.inl rfl,Or.inr rfl⟩
 apply Finset.Subset.antisymm
 · intro e he
   obtain ⟨q,hq,hc⟩ := Finset.mem_biUnion.mp he
   obtain ⟨a,ha,hm⟩ := Finset.mem_biUnion.mp hc
   obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hm
   exact inside q hq a ha b hb
 · intro e he
   have ord := literal.2.2 e he
   have sorted : edge e.1 e.2∈edges := by simpa only [ord] using he
   obtain ⟨q,hq,a,ha,b,hb,aa,bb⟩ := (agrees e.1 e.2).mpr sorted
   refine Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_image.mpr ⟨b,hb,?_⟩⟩⟩
   have ok := inside q hq a ha b hb
   rcases aa with rfl|rfl <;> rcases bb with h|h
   · rw [h] at ok
     exact (literal.2.1 _ ok).elim
   · simpa only [h] using ord
   · rw [h,edgeComm]
     exact ord
   · rw [h] at ok
     exact (literal.2.1 _ ok).elim

theorem orient {xs : List M} (q : M×M) (alive : q.1.Nonempty ∧ q.2.Nonempty)
 (built : avail xs q.1 ∧ avail xs q.2) (safe : cells q⊆edges) :
 ∃ w : V×M, w.2⊆nbh w.1 ∧ avail xs w.2 ∧ atoms w=cells q := by
 have positive (a : V) (ha : a∈q.1) (b : V) (hb : b∈q.2) : edge a b∈edges :=
   safe (Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_image_of_mem _ hb⟩)
 have sides (a : V) (ha : a∈q.1) : q.2⊆nbh a :=
   fun b hb => (literal.1 a b).mp (positive a ha b hb)
 rcases rectangle _ _ sides with first|second
 · obtain ⟨a,ha⟩ := alive.1
   have one : q.1={a} := by
    ext v
    simpa only [Finset.mem_singleton] using
      (show v∈q.1 ↔ v=a from ⟨fun h => Finset.card_le_one.mp first _ h _ ha,fun e => e ▸ ha⟩)
   exact ⟨(a,q.2),sides a ha,built.2,by simp [atoms,cells,one]⟩
 · obtain ⟨b,hb⟩ := alive.2
   have one : q.2={b} := by
    ext v
    simpa only [Finset.mem_singleton] using
      (show v∈q.2 ↔ v=b from ⟨fun h => Finset.card_le_one.mp second _ h _ hb,fun e => e ▸ hb⟩)
   refine ⟨(b,q.1),(fun a ha => (literal.1 b a).mp ((edgeComm a b) ▸ positive a ha b hb)),built.1,?_⟩
   ext e
   simp only [atoms,cells,one,Finset.mem_image,Finset.mem_biUnion,Finset.mem_singleton]
   constructor
   · rintro ⟨a,ha,eq⟩
     exact ⟨a,ha,b,rfl,(edgeComm a b).trans eq⟩
   · rintro ⟨a,ha,v,hv,eq⟩
     rw [hv] at eq
     exact ⟨a,ha,(edgeComm b a).trans eq⟩

theorem flatPrice {xs k} (P : Bank xs k) (family : Finset (M×M))
 (alive : ∀ q∈family,q.1.Nonempty ∧ q.2.Nonempty)
 (built : ∀ q∈family,avail xs q.1 ∧ avail xs q.2)
 (agrees : ∀ i j : V, (∃ q∈family,∃ a∈q.1,∃ b∈q.2,
   (a=i ∨ a=j) ∧ (b=i ∨ b=j)) ↔ edge i j∈edges)
 (top : ℕ) (gather : family.card≤top+1) : 19≤k+family.card+top := by
 classical
 have allCells := physicalCells family agrees
 let all := {q // q∈family}
 have choices (q : all) : ∃ w : V×M,w.2⊆nbh w.1 ∧ avail xs w.2 ∧ atoms w=cells q.val := by
  apply orient q.val (alive _ q.property) (built _ q.property)
  intro x hx
  rw [← allCells]
  exact Finset.mem_biUnion.mpr ⟨q.val,q.property,hx⟩
 let pick (q : all) := Classical.choose (choices q)
 have props (q : all) := Classical.choose_spec (choices q)
 let requests := (Finset.univ : Finset all).image pick
 apply price P requests
 · intro w hw
   obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hw
   exact (props q).1
 · intro w hw
   obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hw
   exact (props q).2.1
 · intro e he
   rw [← allCells] at he
   obtain ⟨q,hq,h⟩ := Finset.mem_biUnion.mp he
   let i : all := ⟨q,hq⟩
   have hin : pick i∈requests := Finset.mem_image_of_mem pick (Finset.mem_univ _)
   exact Finset.mem_biUnion.mpr ⟨pick i,hin,(props i).2.2.symm ▸ h⟩
 · have card : requests.card≤(Finset.univ : Finset all).card := Finset.card_image_le
   simpa [all] using card
 · exact gather
end PEqualNP.Outside.Grant136950Stars
