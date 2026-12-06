import PEqualNP.Defs
import Mathlib.Data.List.Sublists
import Mathlib.Logic.Equiv.Fintype

namespace PEqualNP.Outside.L_lib_26135

abbrev P := Fin 3
abbrev Form := ℕ → P → ℕ

def base : List (List ℕ) :=
  [[0,2,4],[2,5,12],[0,3,14],[2,6,10],[4,9,11],[0,5,16],[0,7,8],
   [13,7,9],[15,9,10],[17,6,11]]

def code (r : ℕ) (p : P) := (base.getD r []).getD p.val 0
def sg (l : ℕ) := l % 2 == 1
def mix (b : P → Bool) := ∃ p q, b p ≠ b q
def good (F : Form) (u : ℕ → P → ℕ) (A : ℕ → Bool) (i : ℕ) :=
  mix (fun p => A (u i p) != sg (F i p))
def vr (F : Form) (i : ℕ) (p : P) := F i p / 2

theorem shape : ∀ i : Fin 10, (base.getD i.val []).length = 3 ∧
    ∀ p : P, vr code i p < 9 ∧ ∀ q : P, q ≠ p → vr code i q ≠ vr code i p := by
  decide +kernel

theorem occurs : ∀ v : Fin 9, ∃ i : Fin 10, ∃ p : P, vr code i p = v.val := by
  decide +kernel

def wit (i : ℕ) : ℕ := [224,61,18,65,57,116,19,3,41,9].getD i 0
theorem repairs : ∀ i j : Fin 10, j ≠ i → ∃ p q : P,
    ((wit i).testBit (vr code j p) != sg (code j p)) ≠
    ((wit i).testBit (vr code j q) != sg (code j q)) := by decide +kernel

theorem impossible (A : ℕ → Bool) (h : ∀ i : Fin 10, good code (vr code) A i) : False := by
  have chk : ∀ a : Fin 9 → Bool, ∃ i : Fin 10, ∀ p q : P,
      (a ⟨vr code i p, ((shape i).2 p).1⟩ != sg (code i p)) =
      (a ⟨vr code i q, ((shape i).2 q).1⟩ != sg (code i q)) := by decide +kernel
  obtain ⟨i,hi⟩ := chk (fun v => A v.val)
  obtain ⟨p,q,hpq⟩ := h i
  exact hpq (hi p q)

def root (a b : ℕ) : Form := fun i => code (if i < 10 then i else if i = 10 then a else b)

structure Lift (m s : ℕ) (F : Form) where
  u : ℕ → P → ℕ
  label : ℕ → ℕ
  ub : ∀ i, i < m → ∀ p, u i p < m
  lb : ∀ x, x < m → label x < s
  aligned : ∀ i, i < m → ∀ p, label (u i p) = vr F i p
  distinct : ∀ i, i < m → ∀ p q, p ≠ q → vr F i p ≠ vr F i q
  used : ∀ x, x < m → ∃ i, i < m ∧ ∃ p, u i p = x
  bad : ∀ A, ¬ ∀ i, i < m → good F u A i
  minimal : ∀ i, i < m → ∃ A, ∀ j, j < m → j ≠ i → good F u A j

theorem twice {F m s} (H : Lift m s F) (x : ℕ) (hx : x < m) :
    ∃ i < m, ∃ j < m, i ≠ j ∧ (∃ p, H.u i p = x) ∧ ∃ p, H.u j p = x := by
  obtain ⟨i,hi,p,hp⟩ := H.used x hx
  by_contra! hn
  have off (j) (hj : j < m) (hji : j ≠ i) (k : P) : H.u j k ≠ x := by
    intro e
    exact hn i hi j hj hji.symm ⟨p,hp⟩ k e
  obtain ⟨A,hA⟩ := H.minimal i hi
  have other : ∀ a : P, ∃ q : P, q ≠ a := by decide
  obtain ⟨q, hq⟩ := other p
  have qx : H.u i q ≠ x := by
    intro e
    apply H.distinct i hi q p hq
    rw [← H.aligned i hi q, ← H.aligned i hi p,e,hp]
  let b := A (H.u i q) != sg (F i q)
  let B (y : ℕ) := if y = x then (!b != sg (F i p)) else A y
  apply H.bad B
  intro j hj
  by_cases e : j = i
  · subst j
    refine ⟨p,q,?_⟩
    simp [B,hp,qx,b]
  · obtain ⟨a,c,d⟩ := hA j hj e
    exact ⟨a,c,by simpa only [B,ite_eq_right (off j hj e a),ite_eq_right (off j hj e c)] using d⟩

theorem twoLength {L : List ℕ} {i j : ℕ} (h : i ≠ j) (hi : i ∈ L) (hj : j ∈ L) :
    2 ≤ L.length := by
  have sub : ({i,j} : Finset ℕ) ⊆ L.toFinset :=
    Finset.insert_subset (by simpa) (Finset.singleton_subset_iff.mpr (by simpa))
  have b := (Finset.card_le_card sub).trans L.toFinset_card_le
  rwa [Finset.card_pair h] at b

theorem lengths (p : ℕ → Bool) (L : List ℕ) :
    (L.filter p).length + (L.filter (fun j => !p j)).length = L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih => cases e : p x <;> simp [e] <;> omega

def edges : List (List (ℕ × ℕ × ℕ)) := [
  [(2,6,18),(5,6,116),(0,2,224),(5,2,228),(5,0,230),(0,5,280),(2,5,282),(2,0,286),(6,5,394),(6,2,492)],
  [(3,1,65),(2,3,169),(0,1,224),(2,1,225),(2,0,229),(0,2,280),(1,2,284),(1,0,285),(3,2,340),(1,3,444)],
  [(4,1,57),(4,5,178),(0,5,224),(1,5,226),(1,0,227),(0,1,280),(5,1,281),(5,0,283),(5,4,329),(1,4,450)],
  [(7,9,3),(6,9,19),(3,9,65),(6,7,117),(7,3,163),(3,7,340),(9,7,372),(7,6,386),(9,3,438),(9,6,484)],
  [(7,6,3),(8,4,41),(8,6,101),(8,7,109),(7,8,130),(7,4,162),(4,7,333),(6,8,394),(4,8,454),(6,7,492)],
  [(9,8,9),(9,4,25),(3,8,65),(9,3,139),(8,4,146),(4,8,333),(3,9,340),(8,9,406),(8,3,414),(4,9,454)],
  [(7,1,3),(1,7,61)],[(2,8,18),(8,2,41)],[(9,5,9),(5,9,116)]]

def typ (a b i : ℕ) := if i < 10 then i else if i = 10 then a else b

theorem edgeCert : ∀ v : Fin 9, ∀ t ∈ edges.getD v.val [], ∀ r : Fin 10, ∀ sel : Bool,
    (r.val = t.1 → sel = true) → (r.val = t.2.1 → sel = false) →
    ∃ p q : P,
    ((if vr code r p = v.val then sel else t.2.2.testBit (vr code r p)) != sg (code r p)) ≠
    ((if vr code r q = v.val then sel else t.2.2.testBit (vr code r q)) != sg (code r q)) := by
  decide +kernel

def mask : List ℕ → ℕ
  | [] => 0
  | i :: t => 2^i ||| mask t

theorem maskBit (L : List ℕ) (i : ℕ) : (mask L).testBit i = true ↔ i ∈ L := by
  induction L with
  | nil => simp [mask]
  | cons j L ih => simp only [mask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,ih,List.mem_cons]; tauto

def permits (m a b v w : ℕ) : Bool :=
  (edges.getD v []).all fun t =>
    let outside := fun j => !w.testBit j
    (outside t.1 || w.testBit t.2.1) ||
    (decide (10 < m) && ((a == t.1 && outside 10) || (a == t.2.1 && w.testBit 10))) ||
    (decide (11 < m) && ((b == t.1 && outside 11) || (b == t.2.1 && w.testBit 11)))

theorem permitted {m a b} (mb : m ≤ 12) (aa : a < 10) (bb : b < 10)
    (H : Lift m 9 (root a b)) (v : Fin 9) (mark : ℕ → Bool) (w : ℕ)
    (spec : ∀ i < m, ∀ p, vr (root a b) i p = v.val → mark (H.u i p) = w.testBit i) :
    permits m a b v.val w = true := by
  classical
  apply List.all_eq_true.mpr
  intro t ht
  by_contra hn
  simp only [Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    beq_iff_eq,not_or,not_and, Bool.not_eq_false] at hn
  let A (z : ℕ) := if H.label z = v.val then mark z else t.2.2.testBit (H.label z)
  apply H.bad A
  intro i hi
  let r := typ a b i
  have hr : r < 10 := by dsimp [r,typ]; split <;> first | assumption | split <;> assumption
  have c : root a b i = code r := rfl
  have on (h : r = t.1) : w.testBit i = true := by
    rcases (show i < 10 ∨ i = 10 ∨ i = 11 by omega) with h0|h0|h0
    · have e : i = t.1 := by simpa [r,typ,h0] using h
      rw [e]; simpa using hn.1.1.1
    · subst i; have e : a = t.1 := by simpa [r,typ] using h
      simpa using (hn.1.2 hi).1 e
    · subst i; have e : b = t.1 := by simpa [r,typ] using h
      simpa using (hn.2 hi).1 e
  have off (h : r = t.2.1) : w.testBit i = false := by
    rcases (show i < 10 ∨ i = 10 ∨ i = 11 by omega) with h0|h0|h0
    · have e : i = t.2.1 := by simpa [r,typ,h0] using h
      rw [e]; simpa using hn.1.1.2
    · subst i; have e : a = t.2.1 := by simpa [r,typ] using h
      simpa using (hn.1.2 hi).2 e
    · subst i; have e : b = t.2.1 := by simpa [r,typ] using h
      simpa using (hn.2 hi).2 e
  have val (p : P) : A (H.u i p) =
      if vr code r p = v.val then w.testBit i else t.2.2.testBit (vr code r p) := by
    have e : H.label (H.u i p) = vr code r p := H.aligned i hi p
    simp only [A,e]
    split
    · exact spec i hi p (by assumption)
    · rfl
  obtain ⟨p,q,h⟩ := edgeCert v t ht ⟨r,hr⟩ (w.testBit i) on off
  exact ⟨p,q,by simpa only [val,c] using h⟩

abbrev Key := ℕ × ℕ

def occRows : List (List ℕ) :=
  [[0,2,5,6],[0,1,2,3],[0,1,4,5],[3,6,7,9],[4,6,7,8],[3,4,8,9],[1,7],[2,8],[5,9]]

def slots (m a b v : ℕ) :=
  let L := occRows.getD v []
  L ++ (if 10 < m ∧ a ∈ L then [10] else []) ++ (if 11 < m ∧ b ∈ L then [11] else [])

def anchor (a v : ℕ) : ℕ :=
  ((occRows.getD v []).filter (· != a)).headD 0

theorem incidence : ∀ v : Fin 9, ∀ i : Fin 10,
    i.val ∈ occRows.getD v.val [] ↔ ∃ p : P, vr code i p = v.val := by decide +kernel

theorem anchored : ∀ v : Fin 9, ∀ a : Fin 10,
    anchor a v < 10 ∧ ∃ p : P, vr code (anchor a v) p = v.val := by decide +kernel

def pool (m a b : ℕ) : List Key :=
  (List.range 9).flatMap fun v =>
    let L := slots m a b v
    (L.sublists.filter fun S =>
      decide (2 ≤ S.length ∧ S.length + 2 ≤ L.length ∧ anchor a v ∉ S) &&
        permits m a b v (mask S)).map (fun S => (v,mask S))

def verify (m a b : ℕ) (D : List Key) : ℕ → List Key → Bool
  | 0, L => decide (m = 12 ∧ a = b ∧ ∀ t ∈ L,
      t.2 = 2^a + 1024 ∨ t.2 = 2^a + 2048 ∨ t.2 = 3072)
  | k+1, L => D.all fun t =>
      (L.any fun z => t.1 == z.1 &&
        ((t.2 &&& z.2 != 0) || !permits m a b t.1 (t.2 ||| z.2))) || verify m a b D k (t::L)

def validated (m a b : ℕ) := verify m a b (pool m a b) (m-9) []

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem casesOK : ∀ e : Fin 3, ∀ a b : Fin 10,
    validated (10+e.val) a.val b.val = true := by decide +kernel

theorem slotsSpec {m a b v i : ℕ} (ma : 10 ≤ m) (mb : m ≤ 12) (av : a < 10) (bv : b < 10)
    (hv : v < 9) : i ∈ slots m a b v ↔ i < m ∧ ∃ p, vr (root a b) i p = v := by
  have orig (j : ℕ) (hj : j < 10) : j ∈ occRows.getD v [] ↔ ∃ p, vr code j p = v :=
    incidence ⟨v,hv⟩ ⟨j,hj⟩
  have lim : ∀ v : Fin 9, ∀ j ∈ occRows.getD v.val [], j < 10 := by decide
  have small : i ∈ occRows.getD v [] → i < 10 := lim ⟨v,hv⟩ i
  by_cases lt : i < 10
  · have h : i ≠ 10 := by omega
    have h' : i ≠ 11 := by omega
    simpa [slots,vr,root,lt,show i<m by omega,h,h'] using orig i lt
  · have h : i ∉ occRows.getD v [] := fun e => lt (small e)
    rcases (show i = 10 ∨ i = 11 ∨ 12 ≤ i by omega) with e|e|he
    · subst i
      simp [slots,vr,root,-List.getD_eq_getElem?_getD,h,orig a av]
    · subst i
      simp [slots,vr,root,-List.getD_eq_getElem?_getD,h,orig b bv]
    · have h0 : ¬ i < m := by omega
      simp [slots,-List.getD_eq_getElem?_getD,h,h0,show i ≠ 10 by omega,show i ≠ 11 by omega]

theorem poolFinish {m a b} (ma : 10 ≤ m) (mb : m ≤ 12) (aa : a < 10) (bb : b < 10)
    (H : Lift m 9 (root a b)) :
    ∃ (E : List (Fin m)) (key : Fin m → Key) (anc : Fin 9 → Fin m),
      E.length = 3 ∧ m = 12 ∧ a = b ∧
      (∀ x : Fin m, x ∉ E → x = anc ⟨H.label x,H.lb x x.isLt⟩) ∧
      (∀ x : Fin m, ∀ i < m, (key x).2.testBit i = true ↔ ∃ p, H.u i p = x.val) ∧
      (∀ x ∈ E, (key x).2 = 2^a+1024 ∨ (key x).2 = 2^a+2048 ∨ (key x).2 = 3072) := by
  classical
  have va (v : Fin 9) : anchor a v < 10 ∧ ∃ p, vr code (anchor a v) p = v.val := anchored v ⟨a,aa⟩
  choose pos hp using fun v => (va v).2
  let anc (v : Fin 9) : Fin m := ⟨H.u (anchor a v) (pos v),H.ub _ (by have := (va v).1; omega) _⟩
  have ac (v : Fin 9) : H.label (anc v) = v.val := by
    dsimp [anc]
    rw [H.aligned _ (by have := (va v).1; omega)]
    simpa [vr,root,(va v).1] using hp v
  have inj : Function.Injective anc := fun x y e => Fin.ext ((ac x).symm.trans ((congrArg (fun z : Fin m => H.label z) e).trans (ac y)))
  let E := ((Finset.univ.image anc)ᶜ : Finset (Fin m)).toList
  have out (x : Fin m) : x ∉ E → x = anc ⟨H.label x,H.lb x x.isLt⟩ := by
    simp only [E,Finset.mem_toList,Finset.mem_compl,not_not,Finset.mem_image,Finset.mem_univ,true_and]
    rintro ⟨v,rfl⟩
    exact congrArg anc (Fin.ext (ac v).symm)
  have notAnc (x : Fin m) (hx : x ∈ E) (v : Fin 9) : x ≠ anc v := by
    rintro rfl
    simp [E] at hx
  have card : E.length = m-9 := by simp [E,Finset.card_compl,Finset.card_image_of_injective _ inj]
  let S (x : Fin m) := (slots m a b (H.label x)).filter (fun i => decide (∃ p, H.u i p = x.val))
  let key (x : Fin m) : Key := (H.label x,mask (S x))
  have ms (x : Fin m) (i) : i ∈ S x ↔ i < m ∧ ∃ p, H.u i p = x.val := by
    rw [show S x = _ from rfl,List.mem_filter,slotsSpec ma mb aa bb (H.lb x x.isLt),decide_eq_true_eq]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · rintro ⟨hi,p,hp'⟩
      exact ⟨⟨hi,p,by rw [← H.aligned i hi p,hp']⟩,p,hp'⟩
  have unique (x : Fin m) (i) (hi : i < m) (p) (e : vr (root a b) i p = H.label x)
      (h : ∃ q, H.u i q = x.val) : H.u i p = x.val := by
    obtain ⟨q,hq⟩ := h
    by_cases he : p = q
    · rwa [he]
    · exact False.elim (H.distinct i hi p q he (e.trans ((congrArg H.label hq).symm.trans (H.aligned i hi q))))
  have spec (x : Fin m) (i) (hi : i < m) : (key x).2.testBit i = true ↔ ∃ p, H.u i p = x.val := by
    simp [key,maskBit,ms,hi]
  have bit (x : Fin m) (i) (hi : i < m) (p) (ev : vr (root a b) i p = H.label x) :
      decide (H.u i p = x.val) = (key x).2.testBit i := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,spec x i hi]
    exact ⟨fun h => ⟨p,h⟩,unique x i hi p ev⟩
  have ok (x : Fin m) (hx : x ∈ E) : key x ∈ pool m a b := by
    let v : Fin 9 := ⟨H.label x,H.lb x x.isLt⟩
    let y := anc v
    have yn : x ≠ y := notAnc x hx v
    let L := slots m a b v.val
    let hit (i : ℕ) := decide (∃ p, H.u i p = x.val)
    have s2 : 2 ≤ (S x).length := by
      obtain ⟨i,hi,j,hj,ne,ix,jx⟩ := twice H x x.isLt
      exact twoLength ne ((ms x i).2 ⟨hi,ix⟩) ((ms x j).2 ⟨hj,jx⟩)
    have no (i) (hi : i < m) (p) (e : H.u i p = y.val) : ¬ ∃ q, H.u i q = x.val := by
      intro h
      have ev : vr (root a b) i p = H.label x := (H.aligned i hi p).symm.trans ((congrArg H.label e).trans (ac v))
      exact yn (Fin.ext ((unique x i hi p ev h).symm.trans e))
    have rem (i) (hi : i < m) (h : ∃ p, H.u i p = y.val) : i ∈ L.filter (fun j => !hit j) := by
      obtain ⟨p,e⟩ := h
      have z : i ∈ L := (slotsSpec ma mb aa bb v.isLt).2 ⟨hi,p,(H.aligned i hi p).symm.trans ((congrArg H.label e).trans (ac v))⟩
      simp [hit,z,no i hi p e]
    obtain ⟨i,hi,j,hj,ne,iy,jy⟩ := twice H y y.isLt
    have r2 := twoLength ne (rem i hi iy) (rem j hj jy)
    have sz := lengths hit L
    have hlen : (S x).length + 2 ≤ L.length := by change (L.filter hit).length + 2 ≤ _; omega
    have na : anchor a v ∉ S x := fun h => no _ ((ms x _).1 h).1 (pos v) rfl ((ms x _).1 h).2
    apply List.mem_flatMap.mpr
    refine ⟨v.val,List.mem_range.mpr v.isLt,List.mem_map.mpr ⟨S x,List.mem_filter.mpr ⟨List.mem_sublists.mpr (List.filter_sublist ..),?_⟩,rfl⟩⟩
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true ⟨s2,hlen,na⟩,permitted mb aa bb H v (fun z => decide (z = x.val)) _ (bit x)⟩
  have dis (x y : Fin m) (ne : x ≠ y) (e : (key x).1 = (key y).1) :
      (key x).2 &&& (key y).2 = 0 := by
    by_contra hn
    obtain ⟨i,h⟩ := Nat.exists_testBit_of_ne_zero hn
    rw [Nat.testBit_and,Bool.and_eq_true] at h
    obtain ⟨hi,p,hp'⟩ := (ms x i).1 ((maskBit _ i).1 h.1)
    have hit := (spec y i hi).1 h.2
    have vy : vr (root a b) i p = H.label y := (H.aligned i hi p).symm.trans ((congrArg H.label hp').trans e)
    exact ne (Fin.ext (hp'.symm.trans (unique y i hi p vy hit)))
  have both (x y : Fin m) (e : (key x).1 = (key y).1) :
      permits m a b (key x).1 ((key x).2 ||| (key y).2) = true := by
    apply permitted mb aa bb H ⟨_,H.lb x x.isLt⟩ (fun z => decide (z=x.val) || decide (z=y.val))
    intro i hi p hp'
    rw [Nat.testBit_or,bit x i hi p hp',bit y i hi p (hp'.trans e)]
  have walk (xs acc : List (Fin m)) (nd : (xs ++ acc).Nodup) (sub : xs ⊆ E)
      (h : verify m a b (pool m a b) xs.length (acc.map key) = true) :
      m = 12 ∧ a = b ∧ ∀ x ∈ xs ++ acc,
        (key x).2 = 2^a+1024 ∨ (key x).2 = 2^a+2048 ∨ (key x).2 = 3072 := by
    induction xs generalizing acc with
    | nil => simpa [verify] using h
    | cons x xs ih =>
      have h' := List.all_eq_true.mp h (key x) (ok x (sub (List.mem_cons_self ..)))
      have none : ((acc.map key).any fun z => (key x).1 == z.1 &&
          (((key x).2 &&& z.2 != 0) || !permits m a b (key x).1 ((key x).2 ||| z.2))) = false := by
        rw [List.any_eq_false]
        intro z hz
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
        by_cases he : (key x).1 = (key y).1
        · have ne : x ≠ y := fun e => (List.nodup_cons.mp nd).1 (List.mem_append_right _ (e ▸ hy))
          simp [dis x y ne he,both x y he]
        · simp [he]
      rw [none,Bool.false_or] at h'
      have nd' : (xs ++ x :: acc).Nodup := (List.perm_middle (a := x) (l₁ := xs) (l₂ := acc)).nodup_iff.mpr nd
      obtain ⟨mm,ab,p⟩ := ih (x::acc) nd' (fun _ hx => sub (List.mem_cons_of_mem _ hx)) h'
      exact ⟨mm,ab,by simpa [or_assoc,or_left_comm,or_comm] using p⟩
  have hc := casesOK (⟨m-10,by omega⟩ : Fin 3) ⟨a,aa⟩ ⟨b,bb⟩
  change validated (10+(m-10)) a b = true at hc
  rw [show 10+(m-10) = m by omega] at hc
  have nd : E.Nodup := Finset.nodup_toList _
  obtain ⟨mm,ab,p⟩ := walk E [] (by simpa using nd) (fun _ h => h) (by simpa only [validated,card,List.map_nil] using hc)
  exact ⟨E,key,anc,by omega,mm,ab,out,spec,by simpa using p⟩

def copyRow (a : ℕ) (j : P) := if j = 0 then a else if j = 1 then 10 else 11
def pairWord (a : ℕ) (j : P) := if j = 0 then 3072 else if j = 1 then 2^a+2048 else 2^a+1024

theorem pairs : ∀ a : Fin 10, ∀ d : P, ∀ i : Fin 12, (pairWord a d).testBit i = true ↔
    ∃ j : P, j ≠ d ∧ copyRow a j = i.val := by decide +kernel

theorem mono : ∀ a : Fin 10, ∀ p q : P,
    ((wit a).testBit (vr code a p) != sg (code a p)) =
    ((wit a).testBit (vr code a q) != sg (code a q)) := by decide +kernel

theorem finish {m a b} (ma : 10 ≤ m) (mb : m ≤ 12) (aa : a < 10) (bb : b < 10)
    (H : Lift m 9 (root a b)) : False := by
  classical
  obtain ⟨E,key,anc,card,mm,ab,out,spec,types⟩ := poolFinish ma mb aa bb H
  subst m; subst b
  let X := {x : Fin 12 // x ∈ E}
  have pat (x : X) : ∃ d : P, (key x.val).2 = pairWord a d := by
    rcases types x.val x.property with e|e|e
    · exact ⟨2,e⟩
    · exact ⟨1,e⟩
    · exact ⟨0,e⟩
  choose miss hm using pat
  have inc (x : X) (i : ℕ) (hi : i < 12) :
      (∃ p, H.u i p = x.val.val) ↔ ∃ j, j ≠ miss x ∧ copyRow a j = i := by
    rw [← spec x.val i hi,hm]
    exact pairs ⟨a,aa⟩ (miss x) ⟨i,hi⟩
  have cr : ∀ z : Fin 10, ∀ j : P, copyRow z j < 12 ∧ root z z (copyRow z j) = code z := by
    intro z j
    fin_cases j <;> simp [copyRow,root,z.isLt]; omega
  have ci : Function.Injective (copyRow a) := by
    have chk : ∀ z : Fin 10, ∀ i j : P, copyRow z i = copyRow z j → i = j := by decide
    exact fun i j => chk ⟨a,aa⟩ i j
  have distinct (i) (hi : i < 12) (p q : P) (ne : p ≠ q) : H.u i p ≠ H.u i q := by
    intro e
    exact H.distinct i hi p q ne ((H.aligned i hi p).symm.trans ((congrArg H.label e).trans (H.aligned i hi q)))
  by_cases differ : ∃ x y : X, miss x ≠ miss y
  · obtain ⟨x,y,diff⟩ := differ
    let W (z : ℕ) := (wit a).testBit (H.label z)
    let B (z : ℕ) := if z = x.val.val ∨ z = y.val.val then !W z else W z
    apply H.bad B
    intro i hi
    by_cases inside : ∃ j, copyRow a j = i
    · obtain ⟨j,rfl⟩ := inside
      let i := copyRow a j
      have data : root a a i = code a := (cr ⟨a,aa⟩ j).2
      have hp : ∃ p, H.u i p = x.val.val ∨ H.u i p = y.val.val := by
        by_cases h : j = miss x
        · obtain ⟨p,hp⟩ := (inc y i hi).2 ⟨j,h ▸ diff,rfl⟩
          exact ⟨p,Or.inr hp⟩
        · obtain ⟨p,hp⟩ := (inc x i hi).2 ⟨j,h,rfl⟩
          exact ⟨p,Or.inl hp⟩
      have hq : ∃ q, ¬ (H.u i q = x.val.val ∨ H.u i q = y.val.val) := by
        by_contra! h
        have n01 := distinct i hi 0 1 (by decide)
        have n12 := distinct i hi 1 2 (by decide)
        have n02 := distinct i hi 0 2 (by decide)
        rcases h 0 with h0|h0 <;> rcases h 1 with h1|h1 <;> rcases h 2 with h2|h2 <;> grind
      obtain ⟨p,hp⟩ := hp
      obtain ⟨q,hq⟩ := hq
      have eq : (W (H.u i p) != sg (root a a i p)) = (W (H.u i q) != sg (root a a i q)) := by
        simp only [W,H.aligned i hi,vr,data]
        exact mono ⟨a,aa⟩ p q
      refine ⟨p,q,?_⟩
      change (B (H.u i p) != sg (root a a i p)) ≠ (B (H.u i q) != sg (root a a i q))
      simp only [B,ite_eq_left hp,ite_eq_right hq,← eq]
      cases W (H.u i p) <;> cases sg (root a a i p) <;> decide
    · have ia : i ≠ a := fun e => inside ⟨0,e.symm⟩
      have it : i < 10 := by
        have h1 : i ≠ 10 := fun e => inside ⟨1,e.symm⟩
        have h2 : i ≠ 11 := fun e => inside ⟨2,e.symm⟩
        omega
      have no (z : X) (p : P) : H.u i p ≠ z.val.val := by
        intro e
        obtain ⟨t,_,et⟩ := (inc z i hi).1 ⟨p,e⟩
        exact inside ⟨t,et⟩
      obtain ⟨p,q,hn⟩ := repairs ⟨a,aa⟩ ⟨i,it⟩ (fun e => ia (congrArg Fin.val e))
      exact ⟨p,q,by simpa only [B,no x,no y,or_self,ite_false,W,H.aligned i hi,vr,root,ite_eq_left it] using hn⟩
  · have non : E ≠ [] := by rintro he; simp [he] at card
    let x₀ : X := ⟨E.head non,List.head_mem non⟩
    have same (x : X) : miss x = miss x₀ := by by_contra e; exact differ ⟨x,x₀,e⟩
    have two : ∀ d : P, ∃ j k : P, j ≠ k ∧ j ≠ d ∧ k ≠ d := by decide
    obtain ⟨j,k,ne,jd,kd⟩ := two (miss x₀)
    let i := copyRow a j
    let t := copyRow a k
    obtain ⟨hi,di⟩ := cr ⟨a,aa⟩ j
    obtain ⟨ht,dt⟩ := cr ⟨a,aa⟩ k
    have eqL (p : P) : H.label (H.u i p) = H.label (H.u t p) := by
      rw [H.aligned i hi p,H.aligned t ht p]; simp only [vr,di,dt,i,t]
    have hit (x : X) : (∃ p, H.u i p = x.val.val) ∧ ∃ p, H.u t p = x.val.val :=
      ⟨(inc x i hi).2 ⟨j,by rwa [same],rfl⟩,(inc x t ht).2 ⟨k,by rwa [same],rfl⟩⟩
    have force (r) (hr : r < 12) (p) (z : Fin 12)
        (h : ∃ q, H.u r q = z.val) (e : H.label (H.u r p) = H.label z.val) : H.u r p = z.val := by
      obtain ⟨q,hq⟩ := h
      by_cases h : p = q
      · rwa [h]
      · exact False.elim (H.distinct r hr p q h ((H.aligned r hr p).symm.trans
          (e.trans ((congrArg H.label hq).symm.trans (H.aligned r hr q)))))
    have eu (p : P) : H.u i p = H.u t p := by
      let xi : Fin 12 := ⟨H.u i p,H.ub i hi p⟩
      let xt : Fin 12 := ⟨H.u t p,H.ub t ht p⟩
      by_cases h : xi ∈ E
      · exact (force t ht p xi (hit ⟨xi,h⟩).2 (eqL p).symm).symm
      by_cases h' : xt ∈ E
      · exact force i hi p xt (hit ⟨xt,h'⟩).1 (eqL p)
      exact congrArg Fin.val ((out xi h).trans ((congrArg anc (Fin.ext (eqL p))).trans (out xt h').symm))
    obtain ⟨A,hA⟩ := H.minimal i hi
    apply H.bad A
    intro r hr
    by_cases h : r = i
    · subst r
      have z := hA t ht (fun e => ne (ci e.symm))
      simpa only [good,eu,di,dt,i,t] using z
    · exact hA r hr h

def atRow {m : ℕ} (g : Fin m → Fin 10) (u : Fin m → P → ℕ)
    (A : ℕ → Bool) (j : Fin m) :=
  mix (fun p => A (u j p) != sg (code (g j) p))

theorem ordered {m : ℕ} (g : Fin m → Fin 10) (u : Fin m → P → ℕ) (lab : ℕ → ℕ)
    (ub : ∀ j p, u j p < m)
    (al : ∀ j p, lab (u j p) = vr code (g j) p)
    (occ : ∀ x < m, ∃ j p, u j p = x)
    (bad : ∀ A, ¬ ∀ j, atRow g u A j)
    (minl : ∀ j, ∃ A, ∀ k, k ≠ j → atRow g u A k)
    (bound : m ≤ 12) : False := by
  classical
  have sur : Function.Surjective g := by
    intro r
    by_contra! h
    apply bad (fun x => (wit r).testBit (lab x))
    intro j
    simpa only [atRow,mix,al] using repairs r (g j) (h j)
  have ge : 10 ≤ m := by simpa using Fintype.card_le_of_surjective g sur
  choose rep hr using sur
  let emb (r : Fin 10) : Fin m := ⟨r.val,by omega⟩
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair emb rep
    (fun _ _ e => Fin.ext (congrArg (fun z : Fin m => z.val) e))
    (fun x y e => (hr x).symm.trans ((congrArg g e).trans (hr y)))
  let pick (i : ℕ) := σ ⟨i % m,Nat.mod_lt _ (by omega)⟩
  have atFin (i : Fin m) : pick i.val = σ i := by simp [pick,Nat.mod_eq_of_lt i.isLt]
  have back (j : Fin m) : pick (σ.symm j).val = j := by rw [atFin,σ.apply_symm_apply]
  let a := g (pick 10)
  let b := g (pick 11)
  have data (i) (hi : i < m) : root a b i = code (g (pick i)) := by
    by_cases h : i < 10
    · let r : Fin 10 := ⟨i,h⟩
      have ep : pick i = rep r := (atFin (emb r)).trans (hσ r)
      simp [root,h,ep,hr,r]
    · have alt : i = 10 ∨ i = 11 := by omega
      rcases alt with rfl|rfl
      · simp [root,a]
      · simp [root,b]
  let U (i : ℕ) := u (pick i)
  have convertRow (i) (hi : i < m) (A) : good (root a b) U A i ↔ atRow g u A (pick i) := by
    simp only [good,atRow,U,data i hi]
  have H : Lift m 9 (root a b) := {
    u := U
    label := lab
    ub := fun i _ p => ub (pick i) p
    lb := by
      intro x hx
      obtain ⟨j,p,rfl⟩ := occ x hx
      rw [al]; exact ((shape _).2 p).1
    aligned := fun i hi p => by simpa only [U,vr,data i hi] using al (pick i) p
    distinct := fun i hi p q hn => by
      simpa only [vr,data i hi] using ((shape (g (pick i))).2 q).2 p hn
    used := by
      intro x hx
      obtain ⟨j,p,h⟩ := occ x hx
      exact ⟨(σ.symm j).val,(σ.symm j).isLt,p,by simpa only [U,back] using h⟩
    bad := by
      intro A h
      apply bad A
      intro j
      have e := (convertRow _ (σ.symm j).isLt A).1 (h _ (σ.symm j).isLt)
      rwa [back] at e
    minimal := by
      intro i hi
      obtain ⟨A,hA⟩ := minl (pick i)
      refine ⟨A,fun j hj ne => (convertRow j hj A).2 (hA _ ?_)⟩
      have e1 := atFin (⟨i,hi⟩ : Fin m)
      have e2 := atFin (⟨j,hj⟩ : Fin m)
      exact fun e => ne (congrArg Fin.val (σ.injective (e2.symm.trans (e.trans e1)))) }
  exact finish ge bound a.isLt b.isLt H

def raw (F : List (List ℕ)) (A : ℕ → Bool) (i : ℕ) :=
  ∃ p : ℕ, p < (F.getD i []).length ∧ ∃ q : ℕ, q < (F.getD i []).length ∧
    (A ((F.getD i []).getD p 0 / 2) != sg ((F.getD i []).getD p 0)) ≠
    (A ((F.getD i []).getD q 0 / 2) != sg ((F.getD i []).getD q 0))

def img (f : ℕ → ℕ) (l : ℕ) := 2*(f (l/2)/2) + (f (l/2)%2 + l%2)%2

theorem imgVar (f l) : img f l / 2 = f (l/2)/2 := by unfold img; omega

theorem imgSign (f l) : sg (img f l) = (sg (f (l/2)) != sg l) := by
  unfold sg img
  rcases Nat.mod_two_eq_zero_or_one (f (l/2)) with h|h <;>
    rcases Nat.mod_two_eq_zero_or_one l with e|e <;> simp [Nat.add_mod,h,e]

theorem rawBase (i : Fin 10) (A : ℕ → Bool) :
    raw base A i ↔ good code (vr code) A i := by
  have len := (shape i).1
  constructor
  · rintro ⟨p,hp,q,hq,hn⟩
    exact ⟨⟨p,by omega⟩,⟨q,by omega⟩,hn⟩
  · rintro ⟨p,q,hn⟩
    exact ⟨p.val,by rw [len]; exact p.isLt,q.val,by rw [len]; exact q.isLt,hn⟩

theorem noFold (C : List (List ℕ)) (f : ℕ → ℕ)
    (hb : ∀ i < C.length, ∀ p < (C.getD i []).length, (C.getD i []).getD p 0 / 2 < C.length)
    (hu : ∀ v < C.length, ∃ i < C.length, ∃ p < (C.getD i []).length, (C.getD i []).getD p 0 / 2 = v)
    (bad : ¬ ∃ A, ∀ i < C.length, raw C A i)
    (minimal : ∀ i < C.length, ∃ A, ∀ j < C.length, j ≠ i → raw C A j)
    (onto : ∀ i < C.length, ∃ j < base.length, (C.getD i []).map (img f) = base.getD j [])
    (sz : C.length ≤ 12) : False := by
  classical
  let I := Fin C.length
  have sel (i : I) : ∃ r : Fin 10, (C.getD i.val []).map (img f) = base.getD r.val [] := by
    obtain ⟨j,hj,e⟩ := onto i i.isLt
    exact ⟨⟨j,hj⟩,e⟩
  choose g hg using sel
  have len (i : I) : (C.getD i.val []).length = 3 := by
    have e := congrArg List.length (hg i)
    simpa only [List.length_map,(shape (g i)).1] using e
  let l (i : I) (p : P) := (C.getD i.val []).getD p.val 0
  have im (i : I) (p : P) : img f (l i p) = code (g i) p := by
    have hp : p.val < (C.getD i.val []).length := by rw [len]; exact p.isLt
    have hq : p.val < (base.getD (g i).val []).length := by rw [(shape _).1]; exact p.isLt
    have e := congrArg (fun t : List ℕ => t[p.val]?) (hg i)
    change ((C.getD i.val []).map (img f))[p.val]? = (base.getD (g i).val [])[p.val]? at e
    rw [List.getElem?_map,List.getElem?_eq_getElem hp,List.getElem?_eq_getElem hq] at e
    simpa only [l,code,List.getD_eq_getElem _ _ hp,List.getD_eq_getElem _ _ hq] using Option.some.inj e
  let u (i : I) (p : P) := l i p / 2
  let flip (A : ℕ → Bool) (x : ℕ) := A x != sg (f x)
  have equiv (i : I) (A : ℕ → Bool) : raw C A i.val ↔ atRow g u (flip A) i := by
    have val (p : P) : ((flip A) (u i p) != sg (code (g i) p)) = (A (u i p) != sg (l i p)) := by
      rw [← im,imgSign]
      change ((A (u i p) != sg (f (u i p))) != (sg (f (u i p)) != sg (l i p))) = _
      cases A (u i p) <;> cases sg (f (u i p)) <;> cases sg (l i p) <;> rfl
    constructor
    · rintro ⟨p,hp,q,hq,hn⟩
      rw [len] at hp hq
      refine ⟨⟨p,hp⟩,⟨q,hq⟩,?_⟩
      simpa only [val] using hn
    · rintro ⟨p,q,hn⟩
      simp only [val] at hn
      exact ⟨p.val,by rw [len]; exact p.isLt,q.val,by rw [len]; exact q.isLt,hn⟩
  apply ordered g u (fun x => f x / 2) _ _ _ _ _ sz
  · intro i p; exact hb i i.isLt p.val (by rw [len]; exact p.isLt)
  · intro i p; change f (l i p / 2) / 2 = code (g i) p / 2
    rw [← imgVar,im]
  · intro x hx
    obtain ⟨j,hj,p,hp,e⟩ := hu x hx
    rw [len ⟨j,hj⟩] at hp
    exact ⟨⟨j,hj⟩,⟨p,hp⟩,e⟩
  · intro A hh
    apply bad
    refine ⟨flip A,fun i hi => (equiv ⟨i,hi⟩ _).2 ?_⟩
    have e : flip (flip A) = A := by funext x; simp [flip]
    rw [e]; exact hh _
  · intro i
    obtain ⟨A,hA⟩ := minimal i i.isLt
    exact ⟨flip A,fun j h => (equiv j A).1 (hA j j.isLt (fun e => h (Fin.ext e)))⟩

end PEqualNP.Outside.L_lib_26135

open PEqualNP.Outside.L_lib_26135 in
theorem PEqualNP.Outside.L_lib_26135 : (∃ (Cl : List (List ℕ)) (n : ℕ),
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
  let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
  n ≤ 9 ∧
  (∀ c : ℕ, c < Cl.length → (((Cl.getD c []).length = 2 ∨ (Cl.getD c []).length = 3) ∧
     (∀ p : ℕ, p < (Cl.getD c []).length → ((Cl.getD c []).getD p 0 / 2 < n ∧
        (∀ q : ℕ, q < p → (Cl.getD c []).getD q 0 / 2 ≠ (Cl.getD c []).getD p 0 / 2))))) ∧
  (∀ v : ℕ, v < n → ∃ c : ℕ, c < Cl.length ∧ ∃ p : ℕ, p < (Cl.getD c []).length ∧ (Cl.getD c []).getD p 0 / 2 = v) ∧
  bad Cl ∧ minl Cl ∧ Cl.length = n + 1 ∧
  ¬ ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ Cl.length + 2) := by
  refine ⟨base,9,?_⟩
  dsimp only
  refine ⟨by decide,?_,?_,?_,?_,rfl,?_⟩
  · intro i hi
    let r : Fin 10 := ⟨i,hi⟩
    have len := (shape r).1
    refine ⟨Or.inr len,fun p hp => ?_⟩
    let t : P := ⟨p,by change (base.getD i []).length = 3 at len; omega⟩
    refine ⟨((shape r).2 t).1,fun q hq => ?_⟩
    let w : P := ⟨q,by have := t.isLt; change p < 3 at this; omega⟩
    exact ((shape r).2 t).2 w (fun e => (Nat.ne_of_lt hq) (congrArg Fin.val e))
  · intro v hv
    obtain ⟨i,p,h⟩ := occurs ⟨v,hv⟩
    exact ⟨i.val,i.isLt,p.val,by rw [(shape i).1]; exact p.isLt,h⟩
  · rintro ⟨A,h⟩
    exact impossible A (fun i => (rawBase i A).1 (h i i.isLt))
  · intro i hi
    let r : Fin 10 := ⟨i,hi⟩
    exact ⟨(wit r).testBit,fun j hj hji => (rawBase ⟨j,hj⟩ _).2
      (repairs r ⟨j,hj⟩ (fun e => hji (congrArg Fin.val e)))⟩
  · rintro ⟨C,f,⟨⟨hb,hu⟩,bad,minl,onto⟩,sz⟩
    exact noFold C f hb hu bad minl onto sz
