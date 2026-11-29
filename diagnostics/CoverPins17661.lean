import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_17661.Fixt
open PEqualNP.CircuitLowerBounds PEqualNP.HeptadCover PEqualNP.GenericRejection
abbrev I := Fin 13
abbrev V := Fin 26
abbrev lines := singerLines3
def low (v : V) : I := ⟨v.val%13,Nat.mod_lt _ (by decide)⟩
def rel (p l : V) : Prop := p.val<13 ∧ 13≤l.val ∧ low p∈lines (low l)
def G : SimpleGraph V := SimpleGraph.fromRel rel
instance graphDec : DecidableRel G.Adj := by unfold G rel; infer_instance
def pointOf (u v : V) : I := low (min u v)
def lineOf (u v : V) : I := low (max u v)
def bits (u v : V) : V → Bool := fun i => decide (i=u ∨ i=v)
def selQ : Fin 31 → Finset I := ![{0,1,2,5},
{3,4,7,9},
{6,8,10,12},
{0,3,8,11},
{0,4,6,9},
{1,9,10,11},
{2,4,5,8},
{2,3,10,12},
{5,6,7,11},
{1,4,5,12},
{0,1,6,7},
{0,9,11,12},
{0,3,5,10},
{1,2,7,8},
{2,4,6,11},
{0,5,8,9},
{4,7,10,12},
{1,3,6,7},
{0,1,8,10},
{0,2,3,4},
{1,2,9,12},
{3,5,7,12},
{1,3,8,11},
{1,4,5,11},
{1,4,7,9},
{2,5,7,10},
{3,6,8,9},
{4,10,11,12},
{0,2,7,10},
{0,6,7,8},
{3,4,5,9}]
def sel : V → V → Fin 31 := ![![0, 0, 0, 3, 4, 0, 4, 10, 3, 4, 12, 3, 11, 0, 3, 4, 0, 0, 11, 3, 0, 0, 3, 0, 4, 0],
![0, 0, 0, 17, 9, 0, 10, 10, 13, 5, 5, 5, 9, 0, 0, 10, 0, 5, 0, 9, 0, 0, 10, 9, 0, 5],
![0, 0, 0, 7, 6, 0, 14, 13, 6, 20, 7, 14, 7, 6, 0, 0, 0, 7, 7, 0, 0, 0, 13, 6, 6, 0],
![3, 17, 7, 1, 1, 12, 17, 1, 3, 1, 7, 3, 7, 0, 3, 0, 0, 7, 1, 3, 0, 7, 3, 1, 12, 1],
![4, 9, 6, 1, 1, 6, 4, 1, 6, 1, 16, 14, 9, 6, 0, 4, 0, 0, 1, 9, 4, 0, 14, 1, 4, 1],
![0, 0, 0, 12, 6, 0, 8, 8, 6, 15, 12, 8, 9, 6, 8, 0, 0, 0, 0, 9, 0, 0, 0, 6, 6, 8],
![4, 10, 14, 17, 4, 8, 2, 8, 2, 4, 2, 8, 2, 2, 8, 2, 0, 2, 0, 0, 4, 10, 10, 0, 4, 8],
![10, 10, 13, 1, 1, 8, 8, 1, 13, 1, 16, 8, 16, 8, 8, 10, 13, 0, 1, 0, 0, 10, 10, 1, 0, 1],
![3, 13, 6, 3, 6, 6, 2, 13, 2, 15, 2, 3, 2, 2, 3, 2, 13, 2, 0, 3, 0, 0, 3, 6, 6, 0],
![4, 5, 20, 1, 1, 15, 4, 1, 15, 1, 5, 5, 11, 0, 11, 4, 5, 5, 1, 0, 4, 0, 0, 1, 4, 1],
![12, 5, 7, 7, 16, 12, 2, 16, 2, 5, 2, 5, 2, 2, 0, 2, 5, 2, 7, 12, 0, 7, 0, 0, 12, 5],
![3, 5, 14, 3, 14, 8, 8, 8, 3, 5, 5, 3, 11, 8, 3, 0, 5, 5, 11, 3, 11, 0, 3, 0, 0, 5],
![11, 9, 7, 7, 9, 9, 2, 16, 2, 11, 2, 11, 2, 2, 11, 2, 0, 2, 7, 9, 9, 7, 0, 9, 0, 0],
![0, 0, 6, 0, 6, 6, 2, 8, 2, 0, 2, 8, 2, 2, 8, 2, 25, 2, 16, 27, 14, 25, 14, 6, 6, 8],
![3, 0, 0, 3, 0, 8, 8, 8, 3, 11, 0, 3, 11, 8, 3, 29, 15, 26, 11, 3, 11, 21, 3, 21, 15, 8],
![4, 10, 0, 0, 4, 0, 2, 10, 2, 4, 2, 0, 2, 2, 29, 2, 18, 2, 16, 18, 4, 10, 10, 24, 4, 24],
![0, 0, 0, 0, 0, 0, 0, 13, 13, 5, 5, 5, 0, 25, 15, 18, 0, 5, 28, 18, 0, 0, 13, 13, 15, 5],
![0, 5, 7, 7, 0, 0, 2, 0, 2, 5, 2, 5, 2, 2, 26, 2, 5, 2, 7, 22, 20, 7, 22, 20, 26, 5],
![11, 0, 7, 1, 1, 0, 0, 1, 0, 1, 7, 11, 7, 16, 11, 16, 28, 7, 1, 27, 11, 7, 19, 1, 19, 1],
![3, 9, 0, 3, 9, 9, 0, 0, 3, 0, 12, 3, 9, 27, 3, 18, 18, 22, 27, 3, 9, 12, 3, 9, 12, 23],
![0, 0, 0, 0, 4, 0, 4, 0, 0, 4, 0, 11, 9, 14, 11, 4, 0, 20, 11, 9, 0, 0, 14, 9, 4, 23],
![0, 0, 0, 7, 0, 0, 10, 10, 0, 0, 7, 0, 7, 25, 21, 10, 0, 7, 7, 12, 0, 0, 10, 21, 12, 17],
![3, 10, 13, 3, 14, 0, 10, 10, 3, 0, 0, 3, 0, 14, 3, 10, 13, 22, 19, 3, 14, 10, 3, 13, 19, 17],
![0, 9, 6, 1, 1, 6, 0, 1, 6, 1, 0, 0, 9, 6, 21, 24, 13, 20, 1, 9, 9, 21, 13, 1, 6, 1],
![4, 0, 6, 12, 4, 6, 4, 0, 6, 4, 12, 0, 0, 6, 15, 4, 15, 26, 19, 12, 4, 12, 19, 6, 4, 30],
![0, 5, 0, 1, 1, 8, 8, 1, 0, 1, 5, 5, 0, 8, 8, 24, 5, 5, 1, 23, 23, 17, 17, 1, 30, 1]]
def on (q : Finset I) : V → Bool := Fin.append (fun p => decide (p∈q)) (fun l => decide (l∈missLines lines q))
theorem on_row (q : Finset I) : List.ofFn (on q) = incidenceInput q (missLines lines q) := by
  unfold on incidenceInput; rw [List.ofFn_fin_append]
theorem rowsValid (k : Fin 31) : selQ k∈quadrangles lines := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩,?_⟩
  · exact (show ∀ i : Fin 31, (selQ i).card=4 by decide +kernel) k
  · exact (show ∀ (i : Fin 31) (l : I), (selQ i∩lines l).card≤2 by decide +kernel) k
theorem pairCovered : ∀ u v : V, ¬G.Adj u v →
    on (selQ (sel u v)) u=true ∧ on (selQ (sel u v)) v=true := by decide +kernel
theorem pairEdge : ∀ u v : V, G.Adj u v → pointOf u v∈lines (lineOf u v) ∧
    List.ofFn (bits u v)=incidenceInput {pointOf u v} {lineOf u v} := by decide +kernel
theorem ecard : G.edgeFinset.card=52 := by decide +kernel
theorem cross : ∀ a b : V, a≠b → (Finset.univ.filter (fun w => G.Adj a w ∧ G.Adj b w)).card≤1 := by decide +kernel
theorem four (a b c d : V) (ac : a≠c) (bd : b≠d) : ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) := by
  rintro ⟨e,f,g,h⟩
  have sub : ({b,d} : Finset V) ⊆ Finset.univ.filter (fun w => G.Adj a w ∧ G.Adj c w) := by
    intro w hw
    rcases (show w=b ∨ w=d by simpa only [Finset.mem_insert,Finset.mem_singleton] using hw) with rfl|rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,f.symm⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.symm,g⟩
  have count := Finset.card_le_card sub
  rw [Finset.card_pair bd] at count
  have := cross a c ac
  omega
def left (i : I) : V := Fin.castAdd 13 i
def right (i : I) : V := Fin.natAdd 13 i
theorem matching : ∀ i : I, G.Adj (left i) (right i) := by decide
theorem labels : ∀ i : I, low (left i)=i ∧ low (right i)=i := by decide
theorem coverFloor (T : Finset V) (h : ∀ u v, G.Adj u v → u∈T ∨ v∈T) : 13≤T.card := by
  classical
  have sub : (Finset.univ : Finset I) ⊆ T.image low := by
    intro i _
    rcases h _ _ (matching i) with x|y
    · exact Finset.mem_image.mpr ⟨_,x,(labels i).1⟩
    · exact Finset.mem_image.mpr ⟨_,y,(labels i).2⟩
  have s := Finset.card_le_card sub
  exact (show 13≤(T.image low).card by simpa using s).trans (Finset.card_image_le)
end PEqualNP.Outside.L_meta_17661.Fixt
