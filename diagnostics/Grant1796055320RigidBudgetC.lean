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
namespace Sparse17162
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def ShoreOf (R Q : Finset V) := Q=R ∨ Q=Rᶜ
def IndependentIn (Q : Finset V) := ∀ x∈Q,∀ y∈Q,¬G.Adj x y

theorem independent_zero {Q : Finset V} (indep : IndependentIn G Q) {x : V} (h : x∈Q) : hits G Q x = 0 := by
  unfold hits
  exact sum_eq_zero (fun y hy => by simp [indep x h y hy])

theorem shapes {R : Finset V} {k E : Nat} (size : Fintype.card V=2*k) (balance : R.card=k)
    (cross : GraphSites8949.crosses G R) (mass : (∑ x,G.degree x)=2*E)
    {S : Finset V} (side : ShoreOf R S) :
    S.card=k ∧ IndependentIn G S ∧ (∑ x∈S,G.degree x)=E := by
  classical
  have l : IndependentIn G R := fun x hx y hy e => ((cross x y e).1 hx) hy
  have r : IndependentIn G Rᶜ := fun x hx y hy e => (mem_compl.mp hx) ((cross x y e).2 (mem_compl.mp hy))
  have left : (∑ x∈R,G.degree x) = ∑ x∈R,hits G Rᶜ x := by
    apply sum_congr rfl
    intro x hx
    have h := hits_partition G R x
    rw [independent_zero G l hx] at h
    omega
  have right : (∑ x∈Rᶜ,G.degree x) = ∑ x∈Rᶜ,hits G R x := by
    apply sum_congr rfl
    intro x hx
    have h := hits_partition G R x
    rw [independent_zero G r hx] at h
    omega
  have equal := symmetric G R Rᶜ
  have sum := sum_add_sum_compl R (fun x => G.degree x)
  have cards := card_add_card_compl R
  rcases side with rfl | rfl
  · exact ⟨balance,l,by omega⟩
  · exact ⟨by omega,r,by omega⟩

theorem deleteOne {U : Finset V} (cov : ∀x y,G.Adj x y → x∈U ∨ y∈U) (p : V)
    (none : ¬∃ y∈Uᶜ,G.Adj p y) : ∀x y,G.Adj x y → x∈U.erase p ∨ y∈U.erase p := by
  intro x y xy
  by_cases a : x=p
  · subst x
    exact Or.inr (mem_erase.mpr ⟨xy.ne.symm,by by_contra h; exact none ⟨y,mem_compl.mpr h,xy⟩⟩)
  by_cases b : y=p
  · subst y
    exact Or.inl (mem_erase.mpr ⟨xy.ne,by by_contra h; exact none ⟨x,mem_compl.mpr h,xy.symm⟩⟩)
  exact (cov x y xy).imp (fun h => mem_erase.mpr ⟨a,h⟩) (fun h => mem_erase.mpr ⟨b,h⟩)

theorem sparseTwoBudget (R U : Finset V) (E k b : Nat)
    (size : Fintype.card V=2*k) (balance : R.card=k) (extra : E=2*k+2)
    (cross : GraphSites8949.crosses G R) (square : GraphSites8949.squares G)
    (rigid : ∀ S : Finset V, (∀x y,G.Adj x y → x∈S ∨ y∈S) → S.card ≤ k → ShoreOf R S)
    (degree : ∀ v,2≤G.degree v) (mass : (∑ x,G.degree x)=2*E)
    (cov : ∀x y,G.Adj x y → x∈U ∨ y∈U) (paid : U.card≤b)
    (price : ∀ x∈U,hits G Uᶜ x + (if 0<hits G U x then 1 else 0) + U.card ≤ 2+b)
    (single : b≤U.card+1 → ∀ x y,3≤hits G Uᶜ x → 3≤hits G Uᶜ y → x=y) :
    k+2 ≤ b := by
  classical
  by_contra! below
  by_cases small : U.card ≤ k
  · obtain ⟨uc,indep,em⟩ := shapes G size balance cross mass (rigid U cov small)
    have eg (x) (hx : x∈U) : hits G Uᶜ x = G.degree x := by
      have h := hits_partition G U x
      rw [independent_zero G indep hx] at h
      omega
    have cap (x) (hx : x∈U) : G.degree x ≤ 3 := by
      have h := price x hx
      rw [eg x hx] at h
      omega
    have only : ∀ x∈U,∀ y∈U,3≤G.degree x → 3≤G.degree y → x=y := by
      intro x hx y hy dx dy
      exact single (by omega) x y (by rwa [eg x hx]) (by rwa [eg y hy])
    have tot := Excess8949.shore U _ cap only
    omega
  have uc : U.card=k+1 := by omega
  have exactB : b=U.card := by omega
  have rates : ∀ x∈U,hits G Uᶜ x + (if 0<hits G U x then 1 else 0) ≤ 2 := by
    intro x hx
    have := price x hx
    omega
  have privateN : ∀ x∈U,∃ y∈Uᶜ,G.Adj x y := by
    intro p hp
    by_contra none
    let S := U.erase p
    have sp : S.card=k := by simp [S,card_erase_of_mem hp,uc]
    obtain ⟨_,indep,em⟩ := shapes G size balance cross mass (rigid S (deleteOne G cov p none) sp.le)
    have degCap (x) (hx : x∈S) : G.degree x ≤ 2 := by
      have xu : x∈U := mem_of_mem_erase hx
      have one : hits G U x ≤ 1 := by
        rw [hits_eq]
        have sub : G.neighborFinset x ∩ U ⊆ {p} := by
          intro y hy
          obtain ⟨xy,yu⟩ := mem_inter.mp hy
          by_contra h
          have yp : y≠p := by simpa using h
          exact indep x hx y (mem_erase.mpr ⟨yp,yu⟩) ((G.mem_neighborFinset x y).mp xy)
        exact (card_le_card sub).trans (by simp)
      have h := hits_partition G U x
      have r := rates x xu
      by_cases positive : 0<hits G U x
      · rw [if_pos positive] at r
        omega
      · rw [if_neg positive] at r
        omega
    have h := sum_le_sum degCap
    simp only [sum_const,smul_eq_mul] at h
    omega
  have internal : ∃ x∈U,∃y∈U,G.Adj x y := by
    by_contra no
    have other : ∀x y,G.Adj x y → x∈Uᶜ ∨ y∈Uᶜ := by
      intro x y h
      by_cases hx : x∈U
      · exact Or.inr (mem_compl.mpr (fun hy => no ⟨x,hx,y,hy,h⟩))
      · exact Or.inl (mem_compl.mpr hx)
    have total := card_add_card_compl U
    have h := (shapes G size balance cross mass (rigid Uᶜ other (by omega))).1
    omega
  exact sparse_two_minimal G U E cov privateN rates degree mass (by omega) (by omega) R cross square internal
end Sparse17162
