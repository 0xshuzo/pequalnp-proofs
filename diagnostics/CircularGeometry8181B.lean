import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_8181
theorem rankForest {V : Type} (G : SimpleGraph V) (r : V → Nat) (inj : Function.Injective r)
    (step : ∀ i j, G.Adj i j → r i + 1 = r j ∨ r j + 1 = r i) : G.IsAcyclic := by
  classical
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro u v uv
  rw [SimpleGraph.isBridge_iff]
  intro reach
  let k := min (r u) (r v)
  have sep (x y : V) (adj : G.Adj x y) (hx : r x ≤ k) (hy : ¬r y ≤ k) : s(x,y) = s(u,v) := by
    have h := step _ _ adj
    rcases step _ _ uv with pos|neg
    · have eq : k = r u := Nat.min_eq_left (by omega)
      have e1 : x = u := inj (by omega)
      have e2 : y = v := inj (by omega)
      rw [e1,e2]
    · have eq : k = r v := Nat.min_eq_right (by omega)
      have e1 : x = v := inj (by omega)
      have e2 : y = u := inj (by omega)
      rw [e1,e2,Sym2.eq_swap]
  have fixed (x y : V) (h : (G.deleteEdges {s(u,v)}).Adj x y) : r x ≤ k ↔ r y ≤ k := by
    obtain ⟨adj,no⟩ := SimpleGraph.deleteEdges_adj.mp h
    constructor
    · intro hx
      by_contra hy
      exact no (by simp [sep x y adj hx hy])
    · intro hy
      by_contra hx
      have e := sep y x adj.symm hy hx
      exact no (by simpa [Sym2.eq_swap] using (show s(y,x) ∈ ({s(u,v)} : Set (Sym2 V)) from by simp [e]))
  obtain ⟨w⟩ := reach
  have walk {x y : V} (p : (G.deleteEdges {s(u,v)}).Walk x y) : r x ≤ k ↔ r y ≤ k := by
    induction p with
    | nil => rfl
    | cons h p ih => exact (fixed _ _ h).trans ih
  have eq := walk w
  dsimp [k] at eq
  rcases step _ _ uv with h|h <;> omega

end PEqualNP.Outside.L_meta_8181

namespace PEqualNP.Outside.L_meta_8181.Circular

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
structure Order {n : Nat} (G : SimpleGraph (Fin n)) (p : Fin n) where
  rank : Fin n → Nat
  atRank : Nat → Fin n
  lt : ∀ u, rank u < n
  inj : Function.Injective rank
  label : ∀ i, i < n → rank (atRank i)=i
  start : rank p=0
  adj : ∀ u v, G.Adj u v ↔ rank u+1=rank v ∨ rank v+1=rank u ∨
    rank u=0 ∧ rank v+1=n ∨ rank v=0 ∧ rank u+1=n

def segment {n : Nat} (G : SimpleGraph (Fin n)) (r : Fin n → Nat)
    (start stop : Nat) : SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ start ≤ r u ∧ r u < stop ∧ start ≤ r v ∧ r v < stop
  symm := ⟨by rintro x y ⟨xy,a,b,c,d⟩; exact ⟨xy.symm,c,d,a,b⟩⟩
  loopless := ⟨by intro u h; exact h.1.ne rfl⟩

variable {n : Nat} {G : SimpleGraph (Fin n)} {p : Fin n}

theorem segmentForest (ord : Order G p) {s h : Nat} (hs : 0<s) :
    (segment G ord.rank s h).IsAcyclic := by
  apply PEqualNP.Outside.L_meta_8181.rankForest _ ord.rank ord.inj
  rintro i j ⟨adj,li,hi,lj,hj⟩
  have eq := (ord.adj i j).mp adj
  omega

theorem intervalEdge (ord : Order G p) {s h i : Nat} (si : s ≤ i) (ih : i+1<h)
    (hn : h ≤ n) : (segment G ord.rank s h).Adj (ord.atRank i) (ord.atRank (i+1)) := by
  have i0 := ord.label i (by omega)
  have i1 := ord.label (i+1) (by omega)
  exact ⟨(ord.adj _ _).mpr (Or.inl (by omega)),by omega,by omega,by omega,by omega⟩

theorem intervalCount (ord : Order G p) (s m : Nat) (hn : s+m+1 ≤ n) :
    m ≤ (segment G ord.rank s (s+m+1)).edgeSet.ncard := by
  classical
  let edge (i : Fin m) := s(ord.atRank (s+i.val),ord.atRank (s+i.val+1))
  have inj : Function.Injective edge := by
    intro i j eq
    have il := i.isLt
    have jl := j.isLt
    have e0 := ord.label (s+i.val) (by omega)
    have e1 := ord.label (s+i.val+1) (by omega)
    have e2 := ord.label (s+j.val) (by omega)
    have e3 := ord.label (s+j.val+1) (by omega)
    rcases Sym2.eq_iff.mp eq with a|a
    · have eq1 := congrArg ord.rank a.1
      exact Fin.ext (by omega)
    · have eq1 := congrArg ord.rank a.1
      have eq2 := congrArg ord.rank a.2
      omega
  let S := Finset.univ.image edge
  have num : S.card=m := by simp [S,Finset.card_image_of_injective _ inj]
  have sub : (S : Set (Sym2 (Fin n))) ⊆ (segment G ord.rank s (s+m+1)).edgeSet := by
    rintro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    change (segment G ord.rank s (s+m+1)).Adj (ord.atRank (s+i.val)) (ord.atRank (s+i.val+1))
    exact intervalEdge ord (s:=s) (h:=s+m+1) (i:=s+i.val) (by omega) (by have := i.isLt; omega) hn
  calc
    m = S.card := num.symm
    _ ≤ _ := (Set.ncard_coe_finset _).symm.le.trans (Set.ncard_le_ncard sub)

theorem intervalCover (ord : Order G p) (s m t : Nat) (hn : s+m+1 ≤ n) (fit : 2*t ≤ m+1)
    (S : Finset (Fin n)) (cov : ∀ u v, (segment G ord.rank s (s+m+1)).Adj u v → u∈S ∨ v∈S) :
    t ≤ S.card := by
  classical
  let f (i : Fin t) := if ord.atRank (s+2*i.val)∈S then ord.atRank (s+2*i.val)
    else ord.atRank (s+2*i.val+1)
  have mem (i : Fin t) : f i∈S := by
    have lt := i.isLt
    have adj := intervalEdge ord (s:=s) (h:=s+m+1) (i:=s+2*i.val) (by omega) (by omega) hn
    have take := cov _ _ adj
    dsimp [f]
    split_ifs <;> tauto
  have inj : Function.Injective f := by
    intro i j same
    have il := i.isLt
    have jl := j.isLt
    have a := ord.label (s+2*i.val) (by omega)
    have b := ord.label (s+2*i.val+1) (by omega)
    have c := ord.label (s+2*j.val) (by omega)
    have d := ord.label (s+2*j.val+1) (by omega)
    have eq := congrArg ord.rank same
    dsimp [f] at eq
    split_ifs at eq <;> apply Fin.ext <;> omega
  calc
    t = (Finset.univ : Finset (Fin t)).card := by simp
    _ ≤ S.card := Finset.card_le_card_of_injOn f (fun i _ => mem i) (fun _ _ _ _ h => inj h)

theorem cycleSquare {k : Nat} (hk : 3 ≤ k) (K : SimpleGraph (Fin (2*k)))
    (all : ∀ v, Nonempty (Order K v)) :
    ∀ i j a b, i≠j → a≠b → K.Adj i a → K.Adj i b → K.Adj j a → K.Adj j b → False := by
  intro i j a b ij ab ia ib ja jb
  obtain ⟨o⟩ := all i
  have h0 := o.start
  have neq : o.rank i ≠ o.rank j := fun h => ij (o.inj h)
  have diff : o.rank a ≠ o.rank b := fun h => ab (o.inj h)
  have ha := (o.adj _ _).mp ia
  have hb := (o.adj _ _).mp ib
  have hc := (o.adj _ _).mp ja
  have hd := (o.adj _ _).mp jb
  omega

end PEqualNP.Outside.L_meta_8181.Circular
