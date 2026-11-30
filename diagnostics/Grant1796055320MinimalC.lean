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
  have parts : L∪Q = T := by ext x; simp [L,Q]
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
namespace Excess8949
open Finset
-- Zero-slack carriers with two excess edges must contain a dense induced set of at most four vertices.
theorem four {V : Type*} [DecidableEq V] (U T : Finset V) (outside inside deg : V → Nat)
    (edges : Nat) (sub : T ⊆ U)
    (sz : edges = 2*U.card)
    (account : 2*edges = (∑ x ∈ T,inside x) + 2*(∑ x ∈ U,outside x))
    (cap : ∀ x∈U, outside x + (if x∈T then 1 else 0) ≤ 2)
    (privateN : ∀ x∈T, inside x+1 ≤ deg x)
    (mass : (∑ x∈T,deg x) ≤ 2*T.card+4) :
    T.card ≤ 4 ∧ 2*T.card ≤ ∑ x∈T,inside x := by
  classical
  have eq : U.filter (fun x => x∈T) = T := by ext x; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
  have a := sum_le_sum cap
  rw [sum_add_distrib] at a
  simp only [sum_boole,eq,Nat.cast_id,sum_const,smul_eq_mul] at a
  have b := sum_le_sum privateN
  rw [sum_add_distrib] at b
  simp only [sum_const,smul_eq_mul,Nat.mul_one] at b
  omega

-- One unmatched surplus unit on a whole shore cannot pay its two excess incidences.
theorem shore {V : Type*} [DecidableEq V] (S : Finset V) (deg : V → Nat)
    (cap : ∀ x∈S, deg x ≤ 3)
    (single : ∀ x∈S,∀ y∈S,3 ≤ deg x → 3 ≤ deg y → x=y) :
    (∑ x∈S,deg x) ≤ 2*S.card+1 := by
  classical
  by_cases existsBig : ∃ x∈S,3≤deg x
  · obtain ⟨x,hx,big⟩ := existsBig
    have small : (∑ y∈S.erase x,deg y) ≤ ∑ _y∈S.erase x,2 := by
      apply sum_le_sum
      intro y hy
      have h := mem_erase.mp hy
      by_contra! three
      exact h.1 (single y h.2 x hx three big)
    have all := sum_erase_add S deg hx
    rw [sum_const,smul_eq_mul,card_erase_of_mem hx] at small
    have pos := card_pos.mpr ⟨x,hx⟩
    have last := cap x hx
    omega
  · have uniform : (∑ y∈S,deg y) ≤ ∑ _y∈S,2 := by
      apply sum_le_sum
      intro y hy
      by_contra! wrong
      exact existsBig ⟨y,hy,wrong⟩
    simp only [sum_const,smul_eq_mul] at uniform
    omega
end Excess8949
namespace Sparse17162
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
theorem sparse_two_minimal (U : Finset V) (E : ℕ)
    (cover : ∀ x y,G.Adj x y → x∈U ∨ y∈U)
    (privateNeighbor : ∀ x∈U, ∃ y∈Uᶜ,G.Adj x y)
    (price : ∀ x∈U,hits G Uᶜ x + (if 0<hits G U x then 1 else 0) ≤ 2)
    (degree : ∀ x, 2 ≤ G.degree x) (mass : (∑ x,G.degree x) = 2*E)
    (sparse : E ≤ Fintype.card V + 2) (hequal : E=2*U.card)
    (R : Finset V) (cross : GraphSites8949.crosses G R) (square : GraphSites8949.squares G)
    (internal : ∃ x∈U,∃y∈U,G.Adj x y) : False := by
  classical
  let T := U.filter fun x => 0 < hits G U x
  have sub : T ⊆ U := Finset.filter_subset ..
  have inT (x : V) : x∈T ↔ x∈U ∧ 0 < hits G U x := Finset.mem_filter
  have support : (∑ v∈T,hits G U v) = ∑ v∈U,hits G U v := by
    apply Finset.sum_subset sub
    intro v vu vt
    exact Nat.eq_zero_of_not_pos (fun h => vt ((inT v).2 ⟨vu,h⟩))
  have rest (x : V) (hx : x∈Uᶜ) : hits G Uᶜ x = 0 := by
    by_contra h
    obtain ⟨y,hy,xy⟩ := (hits_pos G).1 (Nat.pos_of_ne_zero h)
    exact (cover x y xy).elim (Finset.mem_compl.mp hx) (Finset.mem_compl.mp hy)
  have dcOutside : (∑ x∈Uᶜ,G.degree x) = ∑ x∈U,hits G Uᶜ x := by
    rw [symmetric G U Uᶜ]
    apply Finset.sum_congr rfl
    intro x hx
    simpa [rest x hx] using (hits_partition G U x).symm
  have dcInside : (∑ x∈U,G.degree x) = (∑ x∈U,hits G U x)+(∑ x∈U,hits G Uᶜ x) := by
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => (hits_partition G U x).symm
  have flagCost : ∀ v ∈ U, hits G Uᶜ v + (if v∈T then 1 else 0) ≤ 2 := by
    intro v vu
    simpa only [inT,vu,true_and] using price v vu
  have privateMass : ∀ x∈T,hits G U x+1 ≤ G.degree x := by
    intro x hx
    obtain ⟨y,hy,xy⟩ := privateNeighbor x (sub hx)
    have outside := (hits_pos G).2 ⟨y,hy,xy⟩
    have he := hits_partition G U x
    omega
  have capMass : (∑ v∈T,G.degree v) ≤ 2*T.card+4 := by
    have other := Finset.sum_le_sum (s := Tᶜ) (f := fun _ => 2) (g := fun x => G.degree x) (fun i _ => degree i)
    simp only [Finset.sum_const,smul_eq_mul] at other
    have sums := Finset.sum_add_sum_compl T (fun x => G.degree x)
    have cards := Finset.card_add_card_compl T
    omega
  have acct : 2*E = (∑ x∈T,hits G U x) + 2*(∑ x∈U,hits G Uᶜ x) := by
    have total := Finset.sum_add_sum_compl U (fun x => G.degree x)
    rw [dcInside,dcOutside,mass,←support] at total
    omega
  obtain ⟨small,dense⟩ := Excess8949.four U T _ _ _ E sub hequal acct flagCost privateMass capMass
  have tt : 0<T.card := by
    by_contra! empty
    have e : T=∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨x,hx,y,hy,xy⟩ := internal
    have h : x∈T := (inT x).2 ⟨hx,(hits_pos G).2 ⟨y,hy,xy⟩⟩
    simp [e] at h
  have converted (x : V) (hx : x∈T) : hits G U x = hits G T x := by
    rw [hits_eq,hits_eq]
    apply congrArg Finset.card
    ext y
    constructor
    · intro h
      obtain ⟨hxy,yu⟩ := Finset.mem_inter.mp h
      exact Finset.mem_inter.mpr ⟨hxy,(inT y).2 ⟨yu,(hits_pos G).2 ⟨x,sub hx,((G.mem_neighborFinset x y).mp hxy).symm⟩⟩⟩
    · intro h
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h).1,sub (Finset.mem_inter.mp h).2⟩
  have actual := GraphSites8949.induced G R T cross square tt small
  have sameSum : (∑ x∈T,hits G U x) = ∑ x∈T,hits G T x :=
    Finset.sum_congr rfl converted
  exact (Nat.not_le_of_lt actual) (calc
    2*T.card ≤ ∑ x∈T,hits G U x := dense
    _ = ∑ x∈T,hits G T x := sameSum)
end Sparse17162
