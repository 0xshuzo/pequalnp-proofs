import Mathlib
import PEqualNP.Defs
namespace Pencil17162
open Finset
variable {V : Type*} [DecidableEq V]
lemma pieces (S U : Finset V) : (S\U).card+(S∩U).card=S.card := by
  have eq : S\U=S\(S∩U) := by ext; simp
  rw [eq,card_sdiff_add_card_eq_card inter_subset_left]

theorem nine (U R : Finset V) (b : Nat) (size : R.card=13) (near : 12≤(R∩U).card)
    (chart : ∀ v∈R,∃ T Y : Finset V, v∈T ∧ T.card=4 ∧ Y.card=9 ∧ Disjoint R Y ∧
      (Y\U).card+U.card≤(T∩U).card+b) : 18≤b := by
  classical
  have feasible (v : V) (vr : v∈R) :
      ∃ T : Finset V, v∈T ∧ T.card=4 ∧ 9+(R∩U).card ≤ (T∩U).card+b := by
    obtain ⟨T,Y,vt,ts,ys,dis,lim⟩ := chart v vr
    have sub : (R∩U)∪(Y∩U)⊆U := union_subset inter_subset_right inter_subset_right
    have le := card_le_card sub
    rw [card_union_of_disjoint (dis.mono inter_subset_left inter_subset_left)] at le
    have spl := pieces Y U
    exact ⟨T,vt,ts,by omega⟩
  by_cases all : R⊆U
  · obtain ⟨v,hv⟩ := card_pos.mp (show 0<R.card by omega)
    obtain ⟨T,vt,ts,limit⟩ := feasible v hv
    rw [inter_eq_left.mpr all,size] at limit
    have le := card_le_card (inter_subset_left : T∩U⊆T)
    omega
  · obtain ⟨v,vr,vu⟩ := Finset.not_subset.mp all
    obtain ⟨T,vt,ts,limit⟩ := feasible v vr
    have sub : T∩U ⊆ T.erase v := by
      intro t ht
      obtain ⟨tt,tu⟩ := mem_inter.mp ht
      exact mem_erase.mpr ⟨fun eq => vu (eq ▸ tu),tt⟩
    have le := card_le_card sub
    rw [card_erase_of_mem vt,ts] at le
    omega

theorem expansion (A B : Finset V) (neighbors : V → Finset V)
    (inc : ∀x∈A,neighbors x⊆B)
    (two : ∀x∈A,∀y∈A,x≠y → 7≤(neighbors x ∪ neighbors y).card)
    (three : ∀x∈A,∀y∈A,∀z∈A,x≠y → x≠z → y≠z →
      9≤(neighbors x ∪ neighbors y ∪ neighbors z).card) :
    (2≤A.card → 7≤B.card) ∧ (3≤A.card → 9≤B.card) := by
  constructor
  · intro h
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp h
    exact (two x hx y hy ne).trans (card_le_card (union_subset (inc x hx) (inc y hy)))
  · intro h
    obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.mp h
    exact (three x hx y hy z hz xy xz yz).trans (card_le_card (union_subset (union_subset (inc x hx) (inc y hy)) (inc z hz)))

theorem dichotomy (r c : Nat) (r7 : 2≤13-r → 7≤c) (c7 : 2≤13-c → 7≤r)
    (r9 : 3≤13-r → 9≤c) (c9 : 3≤13-c → 9≤r) : 12≤r ∨ 12≤c ∨ 18≤r+c := by omega
end Pencil17162
namespace Plane17162
open Finset PEqualNP.TopForm
def rows : List ℕ := [523, 1046, 2092, 4184, 177, 354, 708, 1416, 2832, 5664, 3137, 6274, 4357]
def cell (p j : Fin 13) : Bool := (rows.getD p.val 0).testBit j.val
abbrev G : SimpleGraph (Fin 26) := SimpleGraph.fromRel fun p j =>
  p.val<13 ∧ 13≤j.val ∧ (rows.getD p.val 0).testBit (j.val-13)=true
instance : DecidableRel G.Adj := by unfold G; infer_instance
def nearby (v : Fin 26) : Finset (Fin 26) := ([{13,14,16,22},{14,15,17,23},{15,16,18,24},{16,17,19,25},{13,17,18,20},{14,18,19,21},{15,19,20,22},{16,20,21,23},{17,21,22,24},{18,22,23,25},{13,19,23,24},{14,20,24,25},{13,15,21,25},{0,4,10,12},{0,1,5,11},{1,2,6,12},{0,2,3,7},{1,3,4,8},{2,4,5,9},{3,5,6,10},{4,6,7,11},{5,7,8,12},{0,6,8,9},{1,7,9,10},{2,8,10,11},{3,9,11,12}] : List (Finset (Fin 26))).getD v.val ∅
def hubs (v : Fin 26) : Finset (Fin 26) := ([{0,4,10,12},{0,1,5,11},{1,2,6,12},{0,2,3,7},{1,3,4,8},{2,4,5,9},{3,5,6,10},{4,6,7,11},{5,7,8,12},{0,6,8,9},{1,7,9,10},{2,8,10,11},{3,9,11,12},{13,14,16,22},{14,15,17,23},{15,16,18,24},{16,17,19,25},{13,17,18,20},{14,18,19,21},{15,19,20,22},{16,20,21,23},{17,21,22,24},{18,22,23,25},{13,19,23,24},{14,20,24,25},{13,15,21,25}] : List (Finset (Fin 26))).getD v.val ∅
def marks (v : Fin 26) : Finset (Fin 26) := ([{13,15,16,18,19,20,21,22,24},{14,16,17,19,20,21,22,23,25},{13,15,17,18,20,21,22,23,24},{14,16,18,19,21,22,23,24,25},{13,15,17,19,20,22,23,24,25},{13,14,16,18,20,21,23,24,25},{13,14,15,17,19,21,22,24,25},{13,14,15,16,18,20,22,23,25},{13,14,15,16,17,19,21,23,24},{14,15,16,17,18,20,22,24,25},{13,15,16,17,18,19,21,23,25},{13,14,16,17,18,19,20,22,24},{14,15,17,18,19,20,21,23,25},{0,2,4,5,6,7,8,10,11},{1,3,5,6,7,8,9,11,12},{0,2,4,6,7,8,9,10,12},{0,1,3,5,7,8,9,10,11},{1,2,4,6,8,9,10,11,12},{0,2,3,5,7,9,10,11,12},{0,1,3,4,6,8,10,11,12},{0,1,2,4,5,7,9,11,12},{0,1,2,3,5,6,8,10,12},{0,1,2,3,4,6,7,9,11},{1,2,3,4,5,7,8,10,12},{0,2,3,4,5,6,8,9,11},{1,3,4,5,6,7,9,10,12}] : List (Finset (Fin 26))).getD v.val ∅
def side (s : Bool) : Finset (Fin 26) := univ.filter fun v => decide (v.val<13)=s
def onLeft (v : Fin 26) : Bool := decide (v.val<13)
def port (v t : Fin 26) : Fin 26 :=
  if t≠v then ⟨(t.val+13)%26, Nat.mod_lt _ (by decide)⟩
  else if v.val<13 then ⟨13+((v.val+1)%13),by have := Nat.mod_lt (v.val+1) (by decide : 0<13);omega⟩
  else ⟨(v.val+12)%13,by have := Nat.mod_lt (v.val+12) (by decide : 0<13);omega⟩

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

theorem sides : ∀ s : Bool,(side s).card=13 ∧ side (!s)=(side s)ᶜ ∧
    (∀ x∈side s,onLeft x=s) ∧ (∀ x y,G.Adj x y → (x∈side s ↔ y∉side s)) := by decide +kernel
theorem graphs : NoFourCycle G ∧ (∀v,2≤G.degree v) ∧
    (∀x y : Fin 26,y∈nearby x ↔ G.Adj x y) := by decide +kernel
theorem pairs : ∀ x y : Fin 26,onLeft x=onLeft y → x≠y → 7≤(nearby x ∪ nearby y).card := by decide +kernel
theorem triples : ∀ x y z : Fin 26,onLeft x=onLeft y → onLeft x=onLeft z →
    x≠y → x≠z → y≠z → 9≤(nearby x ∪ nearby y ∪ nearby z).card := by decide +kernel
theorem pencils : ∀ v, v∈hubs v ∧ (hubs v).card=4 ∧ (marks v).card=9 ∧
    Disjoint (side (onLeft v)) (marks v) ∧ hubs v ⊆ side (onLeft v) ∧
    (∀ y∈marks v,∃t∈hubs v,G.Adj y t) ∧
    (∀ t∈hubs v,G.Adj t (port v t)) ∧
    (∀ p∈hubs v,∀t∈hubs v,G.Adj t (port v p) → t=p) ∧ (∀p∈hubs v,port v p∉marks v) := by decide +kernel
end Plane17162
namespace Tangent17162
def AllCharts {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (b : ℕ) : Prop :=
  ∀ (R T Y : Finset (Fin n)) (tgt : Fin n → Fin n),
    (∀ a c,G.Adj a c → (a∈R ↔ c∉R)) → T⊆R → (∀i∈Y,i∉R) →
    (∀i∈Y,∃t∈T,G.Adj i t) → (∀p∈T,G.Adj p (tgt p)) →
    (∀p∈T,∀t∈T,G.Adj t (tgt p) → t=p) → (∀p∈T,tgt p∉Y) →
    (Y \ U).card+U.card≤(T∩U).card+b

end Tangent17162
namespace Plane17162
open Finset  PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm

theorem floor_profile (U : Finset (Fin 26)) (b : ℕ)
    (cov : ∀i j,G.Adj i j → i∈U ∨ j∈U) (uc : U.card≤b) (all : Tangent17162.AllCharts G U b) :
    18≤b := by
  classical
  have exp (s : Bool) :
      (2≤13-((side s)∩U).card → 7≤((side (!s))∩U).card) ∧
      (3≤13-((side s)∩U).card → 9≤((side (!s))∩U).card) := by
    have holes : ((side s)\U).card=13-((side s)∩U).card := by
      have a := Pencil17162.pieces (side s) U
      have z := (sides s).1
      omega
    rw [←holes]
    apply Pencil17162.expansion _ _ nearby
    · intro x hx y hy
      obtain ⟨sx,xu⟩ := mem_sdiff.mp hx
      have edge := (graphs.2.2 x y).1 hy
      have other := ((sides s).2.2.2 x y edge).1 sx
      rw [(sides s).2.1]
      exact mem_inter.mpr ⟨mem_compl.mpr other,(cov x y edge).resolve_left xu⟩
    · intro x hx y hy xy
      exact pairs x y (((sides s).2.2.1 x (mem_sdiff.mp hx).1).trans
        ((sides s).2.2.1 y (mem_sdiff.mp hy).1).symm) xy
    · intro x hx y hy z hz xy xz yz
      have xh := (sides s).2.2.1 x (mem_sdiff.mp hx).1
      have yh := (sides s).2.2.1 y (mem_sdiff.mp hy).1
      have zh := (sides s).2.2.1 z (mem_sdiff.mp hz).1
      exact triples x y z (xh.trans yh.symm) (xh.trans zh.symm) xy xz yz
  have full (s : Bool) (near : 12≤(side s ∩ U).card) : 18≤b := by
    apply Pencil17162.nine U (side s) b (sides s).1 near
    intro v vSide
    have orient := (sides s).2.2.1 v vSide
    obtain ⟨vt,nt,ny,dis,rr,reach,tan,uniq,skip⟩ := pencils v
    rw [orient] at dis rr
    exact ⟨hubs v,marks v,vt,nt,ny,dis,all (side s) (hubs v) (marks v) (port v)
      (sides s).2.2.2 rr (fun i hi h => disjoint_left.mp dis h hi) reach tan uniq skip⟩
  have p1 := exp true
  have p2 := exp false
  rcases Pencil17162.dichotomy _ _ p1.1 p2.1 p1.2 p2.2 with h|h|h
  · exact full true h
  · exact full false h
  · have ds : Disjoint (side true ∩ U) (side false ∩ U) := by
      apply disjoint_left.mpr
      intro i it if'
      have a := (sides true).2.2.1 i (mem_inter.mp it).1
      have b := (sides false).2.2.1 i (mem_inter.mp if').1
      simp_all
    have lim := card_le_card (union_subset (inter_subset_right : side true ∩ U ⊆ U)
      (inter_subset_right : side false ∩ U ⊆ U))
    rw [card_union_of_disjoint ds] at lim
    omega

end Plane17162
