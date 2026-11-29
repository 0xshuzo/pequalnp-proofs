import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_60338

noncomputable section
open Finset
open scoped BigOperators

def mass {X : Type*} [Fintype X] (e : X → ℕ) (P : X → Prop) : ℕ := by
  classical
  exact ∑ x, if P x then e x else 0

lemma uniqueHits {I X : Type*} [Fintype I] [Fintype X]
    (e : X → ℕ) (hit : I → X → Prop)
    (holes : ∀ i j, i ≠ j → mass e (fun x => hit i x ∧ hit j x) = 0)
    (total : (∑ x, e x) ≤ ∑ i, mass e (hit i)) :
    ∀ x, 0 < e x → ∃! i, hit i x := by
  classical
  have sep : ∀ x, 0 < e x → ∀ i j, hit i x → hit j x → i = j := by
    intro x hx i j hi hj
    by_contra h
    have hzero := holes i j h
    unfold mass at hzero
    have eq := (Finset.sum_eq_zero_iff.mp hzero) x (Finset.mem_univ _)
    simp [hi,hj] at eq
    omega
  let v (x : X) := ∑ i, if hit i x then e x else 0
  have lew (x : X) : v x ≤ e x := by
    by_cases h : 0 < e x
    · by_cases he : ∃ i, hit i x
      · obtain ⟨i,hi⟩ := he
        unfold v
        rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro j _ hji
          have hn : ¬hit j x := fun hj => hji (sep x h j i hj hi)
          simp [hn]
        · simp
      · simp [v,show ∀ i, ¬hit i x from fun i hi => he ⟨i,hi⟩]
    · have hx : e x = 0 := by omega
      simp [v,hx]
  have full : (∑ x, e x) ≤ ∑ x, v x := by
    unfold mass at total
    unfold v
    rw [Finset.sum_comm] at total
    exact total
  intro x hx
  have ex : ∃ i, hit i x := by
    by_contra he
    have zero : v x = 0 := by
      simp [v,show ∀ i, ¬hit i x from fun i hi => he ⟨i,hi⟩]
    have bad : (∑ y, v y) < ∑ y, e y :=
      Finset.sum_lt_sum (fun y _ => lew y) ⟨x,Finset.mem_univ _,by omega⟩
    omega
  obtain ⟨i,hi⟩ := ex
  exact ⟨i,hi,fun j hj => sep x hx j i hj hi⟩

abbrev Labels (a c d : ℕ) := Sum (Fin a) (Sum (Fin c) (Fin d))
abbrev Row (a c d : ℕ) := Finset (Labels a c d × Bool)
abbrev Cells (a c d : ℕ) := Fin a × Fin c × Fin d
variable {a c d : ℕ}

def tri (p : Cells a c d) : Row a c d := by
  classical
  let s : Finset (Labels a c d) := {Sum.inl p.1, Sum.inr (Sum.inl p.2.1), Sum.inr (Sum.inr p.2.2)}
  exact Finset.univ.filter (fun v => v.2 = decide (v.1 ∈ s))

@[simp] lemma triLeft (p : Cells a c d) (i : Fin a) :
    (Sum.inl i,true) ∈ tri p ↔ i=p.1 := by classical simp [tri]
@[simp] lemma triMid (p : Cells a c d) (j : Fin c) :
    (Sum.inr (Sum.inl j),true) ∈ tri p ↔ j=p.2.1 := by classical simp [tri]
@[simp] lemma triRight (p : Cells a c d) (k : Fin d) :
    (Sum.inr (Sum.inr k),true) ∈ tri p ↔ k=p.2.2 := by classical simp [tri]
@[simp] lemma triPair (p : Cells a c d) (i : Labels a c d) :
    (i,false) ∈ tri p ↔ (i,true) ∉ tri p := by
  classical
  simp [tri]

lemma triInj : Function.Injective (@tri a c d) := by
  intro p q h
  have hL : (Sum.inl p.1,true) ∈ tri q := h ▸ (triLeft p p.1).2 rfl
  have hM : (Sum.inr (Sum.inl p.2.1),true) ∈ tri q := h ▸ (triMid p p.2.1).2 rfl
  have hR : (Sum.inr (Sum.inr p.2.2),true) ∈ tri q := h ▸ (triRight p p.2.2).2 rfl
  exact Prod.ext ((triLeft _ _).1 hL) (Prod.ext ((triMid _ _).1 hM) ((triRight _ _).1 hR))

lemma triRecover (x : Row a c d)
    (mix : ∀ i, (i,false) ∈ x ↔ (i,true) ∉ x)
    (L : ∃! i : Fin a, (Sum.inl i,true) ∈ x)
    (M : ∃! j : Fin c, (Sum.inr (Sum.inl j),true) ∈ x)
    (R : ∃! k : Fin d, (Sum.inr (Sum.inr k),true) ∈ x) :
    ∃ p : Cells a c d, tri p=x := by
  obtain ⟨i,hi,ui⟩ := L
  obtain ⟨j,hj,uj⟩ := M
  obtain ⟨k,hk,uk⟩ := R
  let p : Cells a c d := (i,j,k)
  have ht (l : Labels a c d) : (l,true) ∈ tri p ↔ (l,true) ∈ x := by
    rcases l with v | v
    · exact (triLeft p v).trans ⟨fun h => h.symm ▸ hi,ui v⟩
    · rcases v with v | v
      · exact (triMid p v).trans ⟨fun h => h.symm ▸ hj,uj v⟩
      · exact (triRight p v).trans ⟨fun h => h.symm ▸ hk,uk v⟩
  refine ⟨p,?_⟩
  ext ⟨l,b⟩
  cases b with
  | false => exact (triPair p l).trans ((not_congr (ht l)).trans (mix l).symm)
  | true => exact ht l

def push {J X : Type*} [Fintype J] (f : J → X) (w : J → ℕ) (x : X) : ℕ := by
  classical exact ∑ i, if f i=x then w i else 0

lemma pushRecover {J X : Type*} [Fintype J] (f : J → X) (hf : Function.Injective f)
    (w : X → ℕ) (hs : ∀ x, 0 < w x → ∃ i, f i=x) :
    w = push f (w ∘ f) := by
  classical
  funext x
  by_cases h : ∃ i, f i=x
  · obtain ⟨i,rfl⟩ := h
    unfold push
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [show f j ≠ f i from fun e => hji (hf e)]
    · simp
  · have hw : w x = 0 := by by_contra hn; exact h (hs x (Nat.pos_of_ne_zero hn))
    simp [push,hw,show ∀ i, f i ≠ x from fun i e => h ⟨i,e⟩]

lemma pushTest {J X : Type*} [Fintype J] [Fintype X] (f : J → X) (w : J → ℕ)
    (P : X → Prop) [DecidablePred P] :
    (∑ x, if P x then push f w x else 0) = ∑ i, if P (f i) then w i else 0 := by
  classical
  have norm (x : X) : (if P x then push f w x else 0) =
      ∑ i, if f i=x then (if P x then w i else 0) else 0 := by
    by_cases h : P x <;> simp [push,h]
  simp_rw [norm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (f i)]
  · simp
  · intro x _ h
    simp [Ne.symm h]
  · simp

variable {a c d : ℕ}
def La (i : Fin a) (x : Row a c d) := (Sum.inl i,true) ∈ x
def Lb (j : Fin c) (x : Row a c d) := (Sum.inr (Sum.inl j),true) ∈ x
def Lc (k : Fin d) (x : Row a c d) := (Sum.inr (Sum.inr k),true) ∈ x

lemma pushMass {J X : Type*} [Fintype J] [Fintype X] (f : J → X) (w : J → ℕ)
    (P : X → Prop) : mass (push f w) P = mass w (P ∘ f) := by
  classical exact pushTest f w P

lemma cellAB (t : Cells a c d → ℕ) (i : Fin a) (j : Fin c) :
    mass (push tri t) (fun x => La i x ∧ Lb j x) = ∑ k : Fin d, t (i,j,k) := by
  classical
  rw [pushMass tri t (fun x => La i x ∧ Lb j x) ]
  unfold mass
  simp [La,Lb,Cells,Function.comp_def,Fintype.sum_prod_type,ite_and,Finset.sum_ite_irrel,eq_comm]
  rw [Finset.sum_comm]; simp

lemma cellAC (t : Cells a c d → ℕ) (i : Fin a) (k : Fin d) :
    mass (push tri t) (fun x => La i x ∧ Lc k x) = ∑ j : Fin c, t (i,j,k) := by
  classical
  rw [pushMass tri t (fun x => La i x ∧ Lc k x) ]
  unfold mass
  simp [La,Lc,Cells,Function.comp_def,Fintype.sum_prod_type,ite_and,Finset.sum_ite_irrel,eq_comm]

lemma cellBC (t : Cells a c d → ℕ) (j : Fin c) (k : Fin d) :
    mass (push tri t) (fun x => Lb j x ∧ Lc k x) = ∑ i : Fin a, t (i,j,k) := by
  classical
  rw [pushMass tri t (fun x => Lb j x ∧ Lc k x) ]
  unfold mass
  simp [Lb,Lc,Cells,Function.comp_def,Fintype.sum_prod_type,ite_and,Finset.sum_ite_irrel,eq_comm]

lemma pushExpand (T : Cells a c d → ℕ) (x : Row a c d) :
    push tri T x = ∑ i : Fin a, ∑ j : Fin c, ∑ k : Fin d, if tri (i,j,k)=x then T (i,j,k) else 0 := by
  classical
  simp only [push, Cells, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : tri (i,j,k)=x <;> simp [h]

lemma tabulate (e : Row a c d → ℕ) (b : ℕ)
    (AB : Fin a → Fin c → ℕ) (AC : Fin a → Fin d → ℕ) (BC : Fin c → Fin d → ℕ)
    (budget : (∑ x, e x) ≤ b)
    (mixed : ∀ x, 0 < e x → ∀ i, (i,false) ∈ x ↔ (i,true) ∉ x)
    (sa : ∀ i j : Fin a, i ≠ j → mass e (fun x => La i x ∧ La j x) = 0)
    (sb : ∀ i j : Fin c, i ≠ j → mass e (fun x => Lb i x ∧ Lb j x) = 0)
    (sc : ∀ i j : Fin d, i ≠ j → mass e (fun x => Lc i x ∧ Lc j x) = 0)
    (ta : b ≤ ∑ i : Fin a, mass e (La i))
    (tb : b ≤ ∑ j : Fin c, mass e (Lb j))
    (tc : b ≤ ∑ k : Fin d, mass e (Lc k))
    (hab : ∀ i j, mass e (fun x => La i x ∧ Lb j x) = AB i j)
    (hac : ∀ i k, mass e (fun x => La i x ∧ Lc k x) = AC i k)
    (hbc : ∀ j k, mass e (fun x => Lb j x ∧ Lc k x) = BC j k) :
    ∃ t : Fin a → Fin c → Fin d → ℕ,
      e = (fun x => ∑ i : Fin a, ∑ j : Fin c, ∑ k : Fin d,
        if tri (i,j,k) = x then t i j k else 0) ∧
      (∀ i j, ∑ k : Fin d, t i j k = AB i j) ∧
      (∀ i k, ∑ j : Fin c, t i j k = AC i k) ∧
      (∀ j k, ∑ i : Fin a, t i j k = BC j k) := by
  classical
  have hs (x) (hx : 0 < e x) : ∃ p : Cells a c d, tri p=x :=
    triRecover x (mixed x hx) (uniqueHits e La sa (budget.trans ta) x hx)
      (uniqueHits e Lb sb (budget.trans tb) x hx) (uniqueHits e Lc sc (budget.trans tc) x hx)
  let T := e ∘ (@tri a c d)
  have eq : e = push tri T := pushRecover tri triInj e hs
  refine ⟨fun i j k => T (i,j,k), ?_, ?_, ?_, ?_⟩
  · funext x
    exact (congrFun eq x).trans (pushExpand T x)
  · intro i j
    rw [eq] at hab
    exact (cellAB T i j).symm.trans (hab i j)
  · intro i k
    rw [eq] at hac
    exact (cellAC T i k).symm.trans (hac i k)
  · intro j k
    rw [eq] at hbc
    exact (cellBC T j k).symm.trans (hbc j k)

def pickLabel (l : Labels a c d) (x : Row a c d) := (l,true)∈x

lemma massExchange {J X : Type*} [Fintype J] [Fintype X] (T : J → ℕ) (f : J → X)
    (hit : J → Prop) (P : X → Prop) (eq : ∀ j, P (f j) ↔ hit j) :
    mass (push f T) P = mass T hit := by
  rw [pushMass]
  congr 1
  funext j
  exact propext (eq j)

lemma noDouble (T : Cells a c d → ℕ) (i j : Labels a c d)
    (h : ∀ p : Cells a c d, ¬(pickLabel i (tri p) ∧ pickLabel j (tri p))) :
    mass (push tri T) (fun x => pickLabel i x ∧ pickLabel j x) = 0 := by
  rw [pushMass]
  simp [mass,Function.comp_def,h]

lemma marginalTotals {J K : Type*} [Fintype J] [Fintype K] [DecidableEq K]
    (T : J → ℕ) (coord : J → K) :
    (∑ i : K, mass T (fun j => coord j=i)) = ∑ j, T j := by
  classical
  unfold mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (coord j)]
  · simp
  · intro k _ hn
    simp [Ne.symm hn]
  · simp

lemma groupSums (T : Cells a c d → ℕ) :
    (∑ i : Fin a, mass (push tri T) (La i)) = ∑ p, T p := by
  calc
    _ = ∑ i : Fin a, mass T (fun p => p.1=i) := Finset.sum_congr rfl (fun i _ =>
      massExchange T tri _ _ (fun p => by simp [La,eq_comm]))
    _ = _ := marginalTotals T Prod.fst

lemma groupSumsB (T : Cells a c d → ℕ) :
    (∑ j : Fin c, mass (push tri T) (Lb j)) = ∑ p, T p := by
  calc
    _ = ∑ j : Fin c, mass T (fun p => p.2.1=j) := Finset.sum_congr rfl (fun j _ =>
      massExchange T tri _ _ (fun p => by simp [Lb,eq_comm]))
    _ = _ := marginalTotals T (fun p => p.2.1)

lemma groupSumsC (T : Cells a c d → ℕ) :
    (∑ k : Fin d, mass (push tri T) (Lc k)) = ∑ p, T p := by
  calc
    _ = ∑ k : Fin d, mass T (fun p => p.2.2=k) := Finset.sum_congr rfl (fun k _ =>
      massExchange T tri _ _ (fun p => by simp [Lc,eq_comm]))
    _ = _ := marginalTotals T (fun p => p.2.2)

lemma recoverSimilar (e : Row a c d → ℕ) (b : ℕ) (T : Cells a c d → ℕ)
    (totalT : (∑ p,T p)=b) (eb : (∑ x, e x)≤b)
    (pol : ∀ x, 0<e x → ∀ i, (i,false)∈x ↔ (i,true)∉x)
    (one : ∀ i, mass e (pickLabel i) = mass (push tri T) (pickLabel i))
    (two : ∀ i j, i≠j → mass e (fun x => pickLabel i x ∧ pickLabel j x) =
      mass (push tri T) (fun x => pickLabel i x ∧ pickLabel j x)) :
    ∃ t : Fin a → Fin c → Fin d → ℕ,
      e = (fun x => ∑ i : Fin a, ∑ j : Fin c, ∑ k : Fin d,
        if tri (i,j,k)=x then t i j k else 0) ∧
      (∀ i j, ∑ k, t i j k = ∑ k, T (i,j,k)) ∧
      (∀ i k, ∑ j, t i j k = ∑ j, T (i,j,k)) ∧
      (∀ j k, ∑ i, t i j k = ∑ i, T (i,j,k)) := by
  apply tabulate e b _ _ _ eb pol
  · intro i j ne
    exact (two (.inl i) (.inl j) (by simpa)).trans (noDouble T _ _ (fun p h =>
      ne (((triLeft p i).mp h.1).trans ((triLeft p j).mp h.2).symm)))
  · intro i j ne
    exact (two (.inr (.inl i)) (.inr (.inl j)) (by simpa)).trans (noDouble T _ _ (fun p h =>
      ne (((triMid p i).mp h.1).trans ((triMid p j).mp h.2).symm)))
  · intro i j ne
    exact (two (.inr (.inr i)) (.inr (.inr j)) (by simpa)).trans (noDouble T _ _ (fun p h =>
      ne (((triRight p i).mp h.1).trans ((triRight p j).mp h.2).symm)))
  · rw [←totalT,←groupSums T]
    exact (Finset.sum_congr rfl (fun i _ => (one (.inl i)).symm)).le
  · rw [←totalT,←groupSumsB T]
    exact (Finset.sum_congr rfl (fun i _ => (one (.inr (.inl i))).symm)).le
  · rw [←totalT,←groupSumsC T]
    exact (Finset.sum_congr rfl (fun i _ => (one (.inr (.inr i))).symm)).le
  · intro i j
    exact (two (.inl i) (.inr (.inl j)) (by simp)).trans (cellAB T i j)
  · intro i k
    exact (two (.inl i) (.inr (.inr k)) (by simp)).trans (cellAC T i k)
  · intro j k
    exact (two (.inr (.inl j)) (.inr (.inr k)) (by simp)).trans (cellBC T j k)

lemma massAndSwap {X : Type*} [Fintype X] (w : X → ℕ) (P Q : X → Prop) :
    mass w (fun x => P x ∧ Q x) = mass w (fun x => Q x ∧ P x) := by
  unfold mass
  congr 1
  funext x
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp,hq]

lemma partitionMass {J K : Type*} [Fintype J] [Fintype K] [DecidableEq K]
    (T : J → ℕ) (coord : J → K) (P : J → Prop) :
    (∑ k, mass T (fun p => P p ∧ coord p=k)) = mass T P := by
  classical
  unfold mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : P j <;> simp [h]

lemma singleByPair {K : Type} [Fintype K] [DecidableEq K] (T : Cells a c d → ℕ)
    (coord : Cells a c d → K) (P : Row a c d → Prop) (Q : K → Row a c d → Prop)
    (h : ∀ j p, Q j (tri p) ↔ coord p=j) :
    (∑ j, mass (push tri T) (fun x => P x ∧ Q j x)) = mass (push tri T) P := by
  rw [pushMass tri T P,←partitionMass T coord (P ∘ tri)]
  exact Finset.sum_congr rfl (fun j _ => massExchange T tri _ _ (fun p => and_congr_right (fun _ => h j p)))

lemma equalProfiles (T U : Cells a c d → ℕ)
    (ab : ∀ (i : Fin a) (j : Fin c), (∑ k, T (i,j,k))=∑ k,U (i,j,k))
    (ac : ∀ (i : Fin a) (k : Fin d), (∑ j, T (i,j,k))=∑ j,U (i,j,k))
    (bc : ∀ (j : Fin c) (k : Fin d), (∑ i, T (i,j,k))=∑ i,U (i,j,k)) :
    (∀ i, mass (push tri T) (pickLabel i)=mass (push tri U) (pickLabel i)) ∧
    (∀ i j, i≠j → mass (push tri T) (fun x => pickLabel i x ∧ pickLabel j x) =
      mass (push tri U) (fun x => pickLabel i x ∧ pickLabel j x)) := by
  let cross (i j : Labels a c d) := mass (push tri T) (fun x => pickLabel i x ∧ pickLabel j x) =
    mass (push tri U) (fun x => pickLabel i x ∧ pickLabel j x)
  have sab (i : Fin a) (j : Fin c) : cross (.inl i) (.inr (.inl j)) :=
    (cellAB T i j).trans ((ab i j).trans (cellAB U i j).symm)
  have sac (i : Fin a) (k : Fin d) : cross (.inl i) (.inr (.inr k)) :=
    (cellAC T i k).trans ((ac i k).trans (cellAC U i k).symm)
  have sbc (j : Fin c) (k : Fin d) : cross (.inr (.inl j)) (.inr (.inr k)) :=
    (cellBC T j k).trans ((bc j k).trans (cellBC U j k).symm)
  have flip {i j} (h : cross i j) : cross j i := (massAndSwap _ _ _).trans (h.trans (massAndSwap _ _ _))
  have sng {K : Type} [Fintype K] [DecidableEq K] (i : Labels a c d)
      (coord : Cells a c d → K) (label : K → Labels a c d)
      (hh : ∀ j p, pickLabel (label j) (tri p) ↔ coord p=j)
      (hc : ∀ j, cross i (label j)) :
      mass (push tri T) (pickLabel i)=mass (push tri U) (pickLabel i) := by
    rw [←singleByPair T coord (pickLabel i) (fun j => pickLabel (label j)) hh,
      ←singleByPair U coord (pickLabel i) (fun j => pickLabel (label j)) hh]
    exact Finset.sum_congr rfl (fun j _ => hc j)
  constructor
  · intro l
    rcases l with i | (j | k)
    · exact sng _ (fun p => p.2.1) (fun j => .inr (.inl j))
        (fun j p => (triMid p j).trans eq_comm) (sab i)
    · exact sng _ (fun p => p.1) Sum.inl
        (fun i p => (triLeft p i).trans eq_comm) (fun i => flip (sab i j))
    · exact sng _ (fun p => p.1) Sum.inl
        (fun i p => (triLeft p i).trans eq_comm) (fun i => flip (sac i k))
  · intro l m ne
    have same (op : ∀ p : Cells a c d, ¬ (pickLabel l (tri p) ∧ pickLabel m (tri p))) :
        cross l m := (noDouble T l m op).trans (noDouble U l m op).symm
    rcases l with i | (j | k) <;> rcases m with i' | (j' | k')
    · apply same
      intro p h
      exact ne (congrArg Sum.inl (((triLeft p i).mp h.1).trans ((triLeft p i').mp h.2).symm))
    · exact sab i j'
    · exact sac i k'
    · exact flip (sab i' j)
    · apply same
      intro p h
      exact ne (congrArg (fun j : Fin c => (Sum.inr (Sum.inl j) : Labels a c d))
        (((triMid p j).mp h.1).trans ((triMid p j').mp h.2).symm))
    · exact sbc j k'
    · exact flip (sac i' k)
    · exact flip (sbc j' k)
    · apply same
      intro p h
      exact ne (congrArg (fun k : Fin d => (Sum.inr (Sum.inr k) : Labels a c d))
        (((triRight p k).mp h.1).trans ((triRight p k').mp h.2).symm))

end
end PEqualNP.Outside.L_meta_60338
