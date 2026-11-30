import PEqualNP.Defs
namespace FourSites8949
open Finset
theorem rectangle {A B : Type*} [DecidableEq A] [DecidableEq B] (X : Finset A) (Y : Finset B)
    (F : Finset (A × B)) (sub : F ⊆ X ×ˢ Y)
    (sq : ∀ i j a b, i ≠ j → a ≠ b →
      ¬((i,a)∈F ∧ (i,b)∈F ∧ (j,a)∈F ∧ (j,b)∈F))
    (lo : 0 < X.card + Y.card) (small : X.card + Y.card ≤ 4) :
    F.card < X.card+Y.card := by
  classical
  have bounds : F.card ≤ X.card*Y.card := by simpa using card_le_card sub
  have arith : ∀ x y : Fin 5, 0<x.val+y.val → x.val+y.val≤4 → x.val=2 ∧ y.val=2 ∨ x.val*y.val<x.val+y.val := by decide
  obtain eq | low := arith ⟨X.card,by omega⟩ ⟨Y.card,by omega⟩ lo small
  · obtain ⟨hx,hy⟩ := eq
    change X.card=2 at hx
    change Y.card=2 at hy
    by_contra! dense
    have all : F = X ×ˢ Y := Finset.eq_of_subset_of_card_le sub (by simpa [hx,hy] using dense)
    obtain ⟨i,ix,j,jx,ij⟩ := Finset.one_lt_card.mp (show 1<X.card by omega)
    obtain ⟨a,ay,b,bY,ab⟩ := Finset.one_lt_card.mp (show 1<Y.card by omega)
    apply sq i j a b ij ab
    simp [all,ix,jx,ay,bY]
  · exact bounds.trans_lt low
end FourSites8949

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


end Sparse17162
namespace GraphSites8949
open Finset Sparse17162
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def crosses (R : Finset V) : Prop := ∀ a b, G.Adj a b → (a∈R ↔ b∉R)
def squares : Prop := ∀ i j a b : V, i≠j → a≠b → ¬(G.Adj i a ∧ G.Adj i b ∧ G.Adj j a ∧ G.Adj j b)
def links (L Q : Finset V) := (L ×ˢ Q).filter fun p => G.Adj p.1 p.2

theorem edgeCount (L Q : Finset V) : (links G L Q).card = ∑ x∈L,hits G Q x := by
  classical
  rw [links,Finset.card_filter,Finset.sum_product]
  rfl

theorem induced (R T : Finset V) (cross : crosses G R) (square : squares G)
    (pos : 0<T.card) (small : T.card≤4) : (∑ x∈T,hits G T x) < 2*T.card := by
  classical
  let L := T∩R
  let Q := T\R
  have apart : Disjoint L Q := by
    refine disjoint_left.mpr ?_
    exact fun _ hl hq => (mem_sdiff.mp hq).2 (mem_inter.mp hl).2
  have parts : L∪Q = T := by ext x; simp [L,Q]; tauto
  have sizes := card_union_of_disjoint apart
  rw [parts] at sizes
  have price := FourSites8949.rectangle L Q (links G L Q) (filter_subset ..)
    (fun i j a b ij ab h => square i j a b ij ab
      ⟨(mem_filter.mp h.1).2,(mem_filter.mp h.2.1).2,(mem_filter.mp h.2.2.1).2,(mem_filter.mp h.2.2.2).2⟩)
    (by omega) (by omega)
  have zero (A : Finset V) (indep : ∀ i∈A,∀ j∈A,¬G.Adj i j) (i : V) (hi : i∈A) :
      hits G A i = 0 := by
    unfold hits
    apply sum_eq_zero
    intro j hj
    simp [indep i hi j hj]
  have left (i) (hi : i∈L) : hits G T i = hits G Q i := by
    have n := zero L (fun x hx y hy xy => ((cross x y xy).1 (mem_inter.mp hx).2) (mem_inter.mp hy).2) i hi
    change (∑ j∈T, if G.Adj i j then 1 else 0) = _
    rw [←parts,sum_union apart]
    change hits G L i + hits G Q i = hits G Q i
    omega
  have right (i) (hi : i∈Q) : hits G T i = hits G L i := by
    have n := zero Q (fun x hx y hy xy => (mem_sdiff.mp hx).2 ((cross x y xy).2 (mem_sdiff.mp hy).2)) i hi
    change (∑ j∈T, if G.Adj i j then 1 else 0) = _
    rw [←parts,sum_union apart]
    change hits G L i + hits G Q i = hits G L i
    omega
  have accounting : (∑ x∈T,hits G T x) = 2*(links G L Q).card := by
    calc
      _ = (∑ x∈L,hits G T x) + ∑ x∈Q,hits G T x := by
        rw [←sum_union apart,parts]
      _ = (∑ x∈L,hits G Q x) + ∑ x∈Q,hits G L x := by rw [sum_congr rfl left,sum_congr rfl right]
      _ = _ := by rw [edgeCount,symmetric G Q L]; omega
  omega
end GraphSites8949
