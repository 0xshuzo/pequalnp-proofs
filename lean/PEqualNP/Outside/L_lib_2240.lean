import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2240_aux

open Finset Function PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)
open scoped Classical

noncomputable section

abbrev Word (k : Nat) := Finset (Fin k)
def bits {k : Nat} (x : Word k) := List.ofFn (fun i => decide (i∈x))
def dual {k : Nat} (x : Word k) := List.ofFn (fun i : Fin k => decide (i∉x))
def ins {k l : Nat} (x y : Word k) (r : Word l) := bits x++dual x++bits y++bits r
def receive {l : Nat} (t : Nat) (x r : Word l) := r ⊆ x ∧ x.card ≤ r.card+t
def odd (n : Nat) := decide (n%2=1)

def Code (l t e : Nat) :=
  ∃ S : Finset (Word l), 2^e ≤ S.card ∧ ∀ a∈S, ∀ c∈S,
    a≠c → ∀ r, ¬(receive t a r ∧ receive t c r)

def hwire (C : Circuit) (x : List Bool) (i : Nat) := (C.wires x).getD i false
abbrev negs (G : List Gate) := PEqualNP.NotBracket.notCount (Circuit.mk G 0)
abbrev Basis (G : List Gate) := FanInTwo (Circuit.mk G 0)

structure Fit (k l t e b cap : Nat) where
  E : Circuit
  C : Circuit
  h : Word k → Word l
  tap : Fin l → Nat
  u : Nat
  v : Nat
  eBasis : FanInTwo E
  eBack : ReadsBack k E
  eNeg : PEqualNP.NotBracket.notCount E ≤ e
  taps : ∀ i, tap i < k+E.size
  encodes : ∀ y i, hwire E (bits y) (tap i)=decide (i∈h y)
  cBasis : FanInTwo C
  cBack : ReadsBack (3*k+l) C
  cNeg : PEqualNP.NotBracket.notCount C ≤ b
  uBound : u < 3*k+l+C.size
  vBound : v < 3*k+l+C.size
  size : E.size+C.size ≤ cap
  decodes : ∀ (x y : Word k) (r : Word l), receive t (h y) r →
    hwire C (ins x y r) u=odd (x∩y).card ∧ hwire C (ins x y r) v= !(odd (x∩y).card)

def lev (w z : List Bool) := ∀ i, w.getD i false ≤ z.getD i false
def gateVal (g : Gate) (w : List Bool) := g.op.eval (g.inputs.map (fun i => w.getD i false))
def feed (w : List Bool) (g : Gate) := w++[gateVal g w]
def run (G : List Gate) (w : List Bool) := G.foldl feed w

theorem op_cases {g : Gate} (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    g.op=.and ∨ g.op=.or ∨ g.op=.not := by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using h

theorem mono_gate (g : Gate) {w z : List Bool} (h : lev w z)
    (op : g.op=.and ∨ g.op=.or) : gateVal g w ≤ gateVal g z := by
  unfold gateVal
  rcases op with he|he
  · rw [he]
    simp only [GateOp.eval,List.all_map,Bool.le_iff_imp,List.all_eq_true,Function.comp_apply,id_eq]
    exact fun hh i hi => Bool.le_iff_imp.mp (h i) (hh i hi)
  · rw [he]
    simp only [GateOp.eval,List.any_map,Bool.le_iff_imp,List.any_eq_true,Function.comp_apply,id_eq]
    rintro ⟨i,hi,hv⟩
    exact ⟨i,hi,Bool.le_iff_imp.mp (h i) hv⟩

theorem anti_gate (g : Gate) {w z : List Bool} (h : lev w z) (op : g.op=.not) :
    gateVal g z ≤ gateVal g w := by
  unfold gateVal
  rw [op]
  cases he : g.inputs with
  | nil => simp [GateOp.eval]
  | cons i is =>
    have hm := h i
    cases hW : w.getD i false <;> cases hZ : z.getD i false <;> simp_all [GateOp.eval]

theorem lev_append {w z a b : List Bool} (e : w.length=z.length) (h : lev w z) (k : lev a b) :
    lev (w++a) (z++b) := by
  intro i
  by_cases hi : i<w.length
  · rw [List.getD_append _ _ _ _ hi,List.getD_append _ _ _ _ (e ▸ hi)]
    exact h i
  · rw [List.getD_append_right _ _ _ _ (by omega),List.getD_append_right _ _ _ _ (by omega),e]
    exact k _

theorem lev_one {a b : Bool} (h : a≤b) : lev [a] [b] := by
  intro i
  cases i with
  | zero => exact h
  | succ i => exact le_rfl

theorem neg_cons (g : Gate) (G : List Gate) : negs (g::G)= negs G + if g.op=.not then 1 else 0 := by
  unfold negs PEqualNP.NotBracket.notCount
  by_cases h : g.op=.not <;> simp [h,Nat.add_comm]

def score : List Gate → List Bool → Nat
  | [],_ => 0
  | g::G,w => (if g.op=.not ∧ gateVal g w=false then 2^negs G else 0) + score G (feed w g)

theorem score_bound (G : List Gate) (w : List Bool) : score G w < 2^negs G := by
  induction G generalizing w with
  | nil => change 0 < 1; omega
  | cons g G ih =>
    have h := ih (feed w g)
    rw [score,neg_cons]
    by_cases p : g.op=.not
    · rw [if_pos p,pow_succ]
      split <;> omega
    · rw [if_neg p,Nat.add_zero]
      have pn : ¬(g.op=.not ∧ gateVal g w=false) := fun c => p c.1
      simpa only [if_neg pn,zero_add] using h

theorem score_order (G : List Gate) (hg : Basis G) {w z : List Bool} (h : lev w z)
    (hl : w.length=z.length) :
    score G w ≤ score G z ∧ (score G w=score G z → lev (run G w) (run G z)) := by
  induction G generalizing w z with
  | nil => exact ⟨le_rfl,fun _ => h⟩
  | cons g G ih =>
    let x := gateVal g w
    let y := gateVal g z
    have ht : Basis G := fun r hr => hg r (List.mem_cons_of_mem _ hr)
    have he : (feed w g).length=(feed z g).length := by simp [feed,hl]
    have f (hxy : x≤y) := ih ht (lev_append hl h (lev_one hxy)) he
    have cases' := op_cases (hg g (by simp)).1
    by_cases hn : g.op=.not
    · have ha := anti_gate g h hn
      change y≤x at ha
      by_cases heq : x=y
      · obtain ⟨less,same⟩ := f heq.le
        have he' : gateVal g w=gateVal g z := heq
        simp only [score,he']
        exact ⟨Nat.add_le_add_left less _,fun hh => same (Nat.add_left_cancel hh)⟩
      · have fin : ∀ x y : Bool, y≤x → x≠y → x=true ∧ y=false := by decide
        have hx := fin x y ha heq
        have H₁ : ¬(g.op=.not ∧ gateVal g w=false) := by
          change ¬ (g.op=.not ∧ x=false)
          simp [hx.1]
        have H₂ : g.op=.not ∧ gateVal g z=false := ⟨hn,hx.2⟩
        simp only [score,if_neg H₁,if_pos H₂,zero_add]
        have bl := score_bound G (feed w g)
        exact ⟨by omega,fun h => by omega⟩
    · have hxy : x≤y := mono_gate g h (by tauto)
      have H₁ : ¬(g.op=.not ∧ gateVal g w=false) := fun c => hn c.1
      have H₂ : ¬(g.op=.not ∧ gateVal g z=false) := fun c => hn c.1
      simp only [score,if_neg H₁,if_neg H₂,zero_add]
      exact f hxy

theorem bits_len {k : Nat} (x : Word k) : (bits x).length=k := by simp [bits]
theorem dual_len {k : Nat} (x : Word k) : (dual x).length=k := by simp [dual]
theorem ins_len {k l : Nat} (x y : Word k) (r : Word l) : (ins x y r).length=3*k+l := by
  simp only [ins,List.length_append,bits_len,dual_len]
  omega

theorem bits_le {k : Nat} {x y : Word k} (h : x⊆y) : lev (bits x) (bits y) := by
  intro i
  by_cases hi : i<k
  · simp only [bits,List.getD_eq_getElem?_getD,List.getElem?_ofFn,hi,dif_pos,Option.getD_some]
    exact Bool.le_iff_imp.mpr (fun e => decide_eq_true (h (of_decide_eq_true e)))
  · have hb : k ≤ i := by omega
    rw [List.getD_eq_default _ _ (by rwa [bits_len]),
      List.getD_eq_default _ _ (by rwa [bits_len])]

theorem input_le {k l : Nat} (x : Word k) {y z : Word k} {r s : Word l}
    (hy : y⊆z) (hr : r⊆s) : lev (ins x y r) (ins x z s) := by
  unfold ins
  apply lev_append _ _ (bits_le hr)
  · simp [bits_len]
  · exact lev_append rfl (fun _ => le_rfl) (bits_le hy)

def pref {k : Nat} (j : Fin (k+1)) : Word k := univ.filter (fun i => i.val<j.val)
def testRow {k : Nat} (S : Finset (Fin (k+1))) : Word k :=
  univ.filter (fun i => i.castSucc∈S)

theorem pref_le {k : Nat} {i j : Fin (k+1)} (h : i≤j) : pref i ⊆ pref j := by
  intro l hl
  exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hl).2 h⟩

theorem test_count {k : Nat} (S : Finset (Fin (k+1))) (j : Fin (k+1)) :
    (testRow S ∩ pref j).card=(S.filter (·<j)).card := by
  have he : (testRow S∩pref j).image Fin.castSucc = S.filter (·<j) := by
    ext d
    constructor
    · intro hd
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_inter.mp hi).1).2,(mem_filter.mp (mem_inter.mp hi).2).2⟩
    · intro hd
      obtain ⟨hs,hh⟩ := mem_filter.mp hd
      let i : Fin k := ⟨d.val,by have hd := d.isLt; have hj := j.isLt; change d.val<j.val at hh; omega⟩
      have eq : i.castSucc=d := Fin.ext rfl
      exact mem_image.mpr ⟨i,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,eq.symm ▸ hs⟩,
        mem_filter.mpr ⟨mem_univ _,hh⟩⟩,eq⟩
  rw [←he,card_image_of_injective _ (Fin.castSucc_injective _)]

def orderOf {k : Nat} (S : Finset (Fin k)) := S.orderIsoOfFin rfl
def atOrd {k : Nat} (S : Finset (Fin k)) (i : Fin S.card) : Fin k := (orderOf S i).val
theorem at_mem {k : Nat} (S : Finset (Fin k)) (i : Fin S.card) : atOrd S i∈S :=
  (orderOf S i).property

theorem at_le {k : Nat} (S : Finset (Fin k)) (i j : Fin S.card) :
    atOrd S i ≤ atOrd S j ↔ i≤j := (orderOf S).le_iff_le

theorem at_lt {k : Nat} (S : Finset (Fin k)) (i j : Fin S.card) :
    atOrd S i < atOrd S j ↔ i<j := (orderOf S).lt_iff_lt

theorem at_both {k : Nat} (S : Finset (Fin k)) (i : Fin S.card) :
    (S.filter (· < atOrd S i)).card=i.val ∧
    (S.filter (· ≤ atOrd S i)).card=i.val+1 ∧
    (S.filter (fun x => atOrd S i ≤ x)).card=S.card-i.val := by
  have bij : Injective (atOrd S) := fun _ _ h => (orderOf S).injective (Subtype.ext h)
  have e (p : Fin S.card → Prop) (q : Fin k → Prop) [DecidablePred p] [DecidablePred q]
      (h : ∀ j, p j ↔ q (atOrd S j)) :
      (univ.filter p).image (atOrd S)=S.filter q := by
    ext j
    constructor
    · intro hj
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
      exact mem_filter.mpr ⟨at_mem S v,(h v).mp (mem_filter.mp hv).2⟩
    · intro hj
      obtain ⟨hj,hq⟩ := mem_filter.mp hj
      let i := (orderOf S).symm ⟨j,hj⟩
      have eq : atOrd S i=j := congrArg Subtype.val ((orderOf S).apply_symm_apply _)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(h i).mpr (eq.symm ▸ hq)⟩,eq⟩
  constructor
  · rw [←e (· < i) (· < atOrd S i) (fun j => (at_lt S j i).symm),card_image_of_injective _ bij,
      show univ.filter (· < i)=Iio i by ext x; simp, Fin.card_Iio]
  constructor
  · rw [←e (· ≤ i) (· ≤ atOrd S i) (fun j => (at_le S j i).symm),card_image_of_injective _ bij,
      show univ.filter (· ≤ i)=Iic i by ext x; simp, Fin.card_Iic]
  · rw [←e (fun j => i ≤ j) (fun j => atOrd S i ≤ j) (fun j => (at_le S i j).symm),
      card_image_of_injective _ bij,show univ.filter (fun j => i ≤ j)=Ici i by ext x; simp, Fin.card_Ici]

theorem dual_bounds (a b : Bool) : a≤b → (!a)≤(!b) → a=b := by revert a b; decide

theorem subchain {k l t e b cap : Nat} (D : Fit k l t e b cap)
    (S : Finset (Fin (k+1))) (R : Fin (k+1) → Word l)
    (valid : ∀ j∈S, receive t (D.h (pref j)) (R j))
    (mono : ∀ i∈S, ∀ j∈S, i≤j → R i⊆R j) :
    S.card≤2^b := by
  classical
  let X := testRow S
  let y (j : Fin S.card) := pref (atOrd S j)
  let s (j : Fin S.card) := R (atOrd S j)
  let rank (j : Fin S.card) := score D.C.gates (ins X (y j) (s j))
  have hap (j : Fin S.card) : (X∩y j).card=j.val :=
    (test_count S (atOrd S j)).trans (at_both S j).1
  have nstep (j : Nat) (hj : j+1<S.card) :
      rank ⟨j,by omega⟩ < rank ⟨j+1,hj⟩ := by
    let i : Fin S.card := ⟨j,by omega⟩
    let z : Fin S.card := ⟨j+1,hj⟩
    have oi : atOrd S i ≤ atOrd S z := (at_le S i z).mpr (Nat.le_succ _)
    have hl : lev (ins X (y i) (s i)) (ins X (y z) (s z)) :=
      input_le X (pref_le oi) (mono _ (at_mem S i) _ (at_mem S z) oi)
    obtain ⟨hm,he⟩ := score_order D.C.gates D.cBasis hl (by simp [ins_len])
    change rank i ≤ rank z at hm
    apply lt_of_le_of_ne hm
    intro eq
    have Y := he eq
    have d₁ := D.decodes X (y i) (s i) (valid _ (at_mem S i))
    have d₂ := D.decodes X (y z) (s z) (valid _ (at_mem S z))
    have g₁ : hwire D.C (ins X (y i) (s i)) D.u ≤ hwire D.C (ins X (y z) (s z)) D.u := Y D.u
    have g₂ : hwire D.C (ins X (y i) (s i)) D.v ≤ hwire D.C (ins X (y z) (s z)) D.v := Y D.v
    rw [d₁.1,d₂.1,hap,hap] at g₁
    rw [d₁.2,d₂.2,hap,hap] at g₂
    have hp := dual_bounds _ _ g₁ g₂
    change odd j=odd (j+1) at hp
    by_cases k0 : j%2=1
    · have k1 : (j+1)%2≠1 := by omega
      simp [odd,k0,k1] at hp
    · have k1 : (j+1)%2=1 := by omega
      simp [odd,k0,k1] at hp
  have count (j : Nat) (h : j<S.card) : j≤rank ⟨j,h⟩ := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have h' : j<S.card := by omega
      exact Nat.succ_le_of_lt ((ih h').trans_lt (nstep j h))
  by_cases h : S.card=0
  · simp [h]
  · let j : Fin S.card := ⟨S.card-1,by omega⟩
    have he := count j.val j.isLt
    have hs := score_bound D.C.gates (ins X (y j) (s j))
    have hu : 2^negs D.C.gates ≤ 2^b := Nat.pow_le_pow_right (by omega) D.cNeg
    change rank j < _ at hs
    change S.card-1≤rank j at he
    omega

def band {k l t e b cap : Nat} (D : Fit k l t e b cap) (i : Fin (k+1)) : Fin (2^e) :=
  ⟨score D.E.gates (bits (pref i)),(score_bound _ _).trans_le (Nat.pow_le_pow_right (by omega) D.eNeg)⟩

theorem band_mono {k l t e b cap : Nat} (D : Fit k l t e b cap) :
    Monotone (band D) := by
  intro i j h
  exact (score_order _ D.eBasis (bits_le (pref_le h)) (by simp [bits_len])).1

theorem same_band_mono {k l t e b cap : Nat} (D : Fit k l t e b cap) {i j : Fin (k+1)}
    (h : i≤j) (e : band D i=band D j) : D.h (pref i) ⊆ D.h (pref j) := by
  have he := (score_order _ D.eBasis (bits_le (pref_le h)) (by simp [bits_len])).2 (congrArg Fin.val e)
  intro x hx
  have h₁ : hwire D.E (bits (pref i)) (D.tap x) ≤ hwire D.E (bits (pref j)) (D.tap x) := he _
  rw [D.encodes,D.encodes] at h₁
  exact of_decide_eq_true (Bool.le_iff_imp.mp h₁ (decide_eq_true hx))

def ranks {k l t e b cap : Nat} (D : Fit k l t e b cap) (i : Fin (2^e)) :=
  univ.filter (fun j => band D j=i)

theorem band_bound {k l t e b cap : Nat} (D : Fit k l t e b cap) (i : Fin (2^e)) :
    (ranks D i).card≤2^b := by
  apply subchain D (ranks D i) (fun j => D.h (pref j))
  · intro _ _
    exact ⟨Subset.refl _,by omega⟩
  · intro x hx y hy hxy
    exact same_band_mono D hxy ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

theorem band_sum {k l t e b cap : Nat} (D : Fit k l t e b cap) :
    (∑ i : Fin (2^e), (ranks D i).card)=k+1 := by
  have he := Finset.card_eq_sum_card_fiberwise (f := band D) (s := univ) (t := univ)
    (fun i _ => mem_univ (band D i))
  simpa only [ranks,card_univ,Fintype.card_fin] using he.symm

theorem necessary {k l t e b cap : Nat} (D : Fit k l t e b cap) : k+1 ≤ 2^e*2^b := by
  calc
    k+1 = ∑ i : Fin (2^e), (ranks D i).card := (band_sum D).symm
    _ ≤ ∑ i : Fin (2^e), 2^b := sum_le_sum (fun i _ => band_bound D i)
    _ = _ := by simp

theorem sdiff_inter {l : Nat} (a b : Word l) : a \ (a∩b) = a\b := by
  ext i
  simp only [mem_sdiff,mem_inter]
  tauto

theorem can_clip {l t : Nat} (a b : Word l) (h : (a\b).card≤t) : receive t a (a∩b) := by
  have he : (a\(a∩b)).card=a.card-(a∩b).card := card_sdiff_of_subset inter_subset_left
  rw [sdiff_inter] at he
  have hr := card_le_card (inter_subset_left : a∩b ⊆ a)
  exact ⟨inter_subset_left,by omega⟩

theorem receive_diff {l t : Nat} {a b r : Word l} (h : receive t a r) (j : r⊆b) :
    (a\b).card≤t := by
  have hp := card_le_card (show r⊆a∩b from subset_inter h.1 j)
  have he : (a\(a∩b)).card=a.card-(a∩b).card := card_sdiff_of_subset inter_subset_left
  rw [sdiff_inter] at he
  have h := h.2
  omega

theorem sdiff_mono {l : Nat} {a b c : Word l} (h : a⊆b) : a\c ⊆ b\c := by
  intro x hx
  exact mem_sdiff.mpr ⟨h (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩

theorem terminal_code {k l t e b cap : Nat} (D : Fit k l t e b cap)
    (near : (2^e-1)*2^b<k+1) : Code l t e := by
  let B := 2^b
  let A := 2^e
  let Sz (i : Fin A) := (ranks D i).card
  let deficit (i : Fin A) := B-Sz i
  have low (i) : Sz i ≤ B := band_bound D i
  have ht : (∑ i : Fin A,deficit i)+(k+1)=A*B := by
    rw [←band_sum D,←sum_add_distrib]
    calc
      _ = ∑ _i : Fin A, B := sum_congr rfl (fun i _ => Nat.sub_add_cancel (low i))
      _ = _ := by simp
  have posA : 0 < A := pow_pos (by decide) _
  have expand : (A-1)*B+B=A*B := by
    calc
      _ = (A-1+1)*B := by rw [Nat.add_mul,Nat.one_mul]
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤A)]
  have small : (∑ i : Fin A,deficit i)<B := by change (A-1)*B<k+1 at near; omega
  let loss (i : Fin A) := ∑ j∈Iic i, deficit j
  have loss_lt (i : Fin A) : loss i<B :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans_lt small
  have loss_lo (i : Fin A) : deficit i ≤ loss i :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_Iic.mpr le_rfl)
  have loss_incr {i j : Fin A} (h : i < j) : loss i+deficit j ≤ loss j := by
    have hn : j∉Iic i := by simp [not_le_of_gt h]
    have sub : insert j (Iic i) ⊆ Iic j := by
      intro u hu
      rcases mem_insert.mp hu with rfl|hu
      · exact mem_Iic.mpr le_rfl
      · exact mem_Iic.mpr ((mem_Iic.mp hu).trans h.le)
    have he := sum_le_sum_of_subset_of_nonneg (f := deficit) sub (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert hn,add_comm] at he
    exact he
  let p (i : Fin A) := B-loss i
  have pl (i : Fin A) : 0 < p i := by have h := loss_lt i; dsimp [p]; omega
  have pu (i : Fin A) : p i ≤ Sz i := by
    have ha := loss_lo i
    have hb := low i
    dsimp [deficit] at ha
    dsimp [p]
    omega
  let idx (i : Fin A) : Fin (ranks D i).card := ⟨p i-1,by
    have h := pl i
    have he := pu i
    change p i-1<Sz i
    omega⟩
  let rep (i : Fin A) := atOrd (ranks D i) (idx i)
  let value (x : Fin (k+1)) := D.h (pref x)
  let word (i : Fin A) := value (rep i)
  have rep_in (i) : band D (rep i)=i := (mem_filter.mp (at_mem (ranks D i) (idx i))).2
  have sep {i j : Fin A} (h : i<j) : t<(word i \ word j).card := by
    by_contra! close
    let F := (ranks D i).filter (· ≤ rep i)
    let T := (ranks D j).filter (fun x => rep j ≤ x)
    let K := F∪T
    have ftag {x} (h : x∈F) : band D x=i := (mem_filter.mp (mem_filter.mp h).1).2
    have ttag {x} (h : x∈T) : band D x=j := (mem_filter.mp (mem_filter.mp h).1).2
    have fcap : F.card=p i := by
      have hn := (at_both (ranks D i) (idx i)).2.1
      change F.card=p i-1+1 at hn
      have ha := pl i
      omega
    have tcap : T.card=Sz j-(p j-1) := (at_both (ranks D j) (idx j)).2.2
    have dis : Disjoint F T := disjoint_left.mpr (fun x hx hy => h.ne ((ftag hx).symm.trans (ttag hy)))
    have large : B<K.card := by
      have hi := loss_lt i
      have hj := loss_lt j
      have hp := pu j
      have h1 := pl j
      have hh := loss_incr h
      have hz := low j
      change loss i+(B-Sz j)≤loss j at hh
      rw [card_union_of_disjoint dis,fcap,tcap]
      dsimp [p] at *
      omega
    let recv (x : Fin (k+1)) : Word l :=
      if band D x=i then value x ∩ word j else value x
    have val (x) (hx : x∈K) : receive t (D.h (pref x)) (recv x) := by
      rcases mem_union.mp hx with hF|hT
      · rw [show recv x=value x∩word j from if_pos (ftag hF)]
        apply can_clip
        have hf : value x⊆word i :=
          same_band_mono D (mem_filter.mp hF).2 ((ftag hF).trans (rep_in i).symm)
        exact (card_le_card (sdiff_mono hf)).trans close
      · rw [show recv x=value x from if_neg (fun g => h.ne (g.symm.trans (ttag hT)))]
        change receive t (value x) (value x)
        exact ⟨Subset.rfl,by omega⟩
    have mon (x) (hx : x∈K) (y) (hy : y∈K) (hxy : x≤y) : recv x⊆recv y := by
      rcases mem_union.mp hx with ax|ax <;> rcases mem_union.mp hy with ay|ay
      · have h₀ := ftag ax
        have h₁ := ftag ay
        rw [show recv x=value x∩word j from if_pos h₀,show recv y=value y∩word j from if_pos h₁]
        intro u hu
        exact mem_inter.mpr ⟨same_band_mono D hxy (h₀.trans h₁.symm) (mem_inter.mp hu).1,(mem_inter.mp hu).2⟩
      · rw [show recv x=value x∩word j from if_pos (ftag ax),
          show recv y=value y from if_neg (fun g => h.ne (g.symm.trans (ttag ay)))]
        exact inter_subset_right.trans (same_band_mono D (mem_filter.mp ay).2 ((rep_in j).trans (ttag ay).symm))
      · have g := band_mono D hxy
        rw [ttag ax,ftag ay] at g
        exact (not_le_of_gt h g).elim
      · rw [show recv x=value x from if_neg (fun g => h.ne (g.symm.trans (ttag ax))),
          show recv y=value y from if_neg (fun g => h.ne (g.symm.trans (ttag ay)))]
        exact same_band_mono D hxy ((ttag ax).trans (ttag ay).symm)
    exact (not_le_of_gt large (subchain D K recv val mon))
  have inj : Injective word := by
    intro x y g
    rcases lt_trichotomy x y with ht|ht|ht
    · have nh := sep ht
      simp [g] at nh
    · exact ht
    · have nh := sep ht
      simp [g] at nh
  refine ⟨(univ : Finset (Fin A)).image word,by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin],?_⟩
  intro p hp q hq ne z h
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  obtain ⟨j,_,rfl⟩ := mem_image.mp hq
  have he : i≠j := fun e => ne (congrArg word e)
  rcases lt_or_gt_of_ne he with l|l
  · exact not_le_of_gt (sep l) (receive_diff h.1 h.2.1)
  · exact not_le_of_gt (sep l) (receive_diff h.2 h.1.1)

section Build

structure Source (X : Type) where
  width : Nat
  input : X → List Bool
  len : ∀ x, (input x).length=width

def Good (n : Nat) (G : List Gate) := ReadsBack n ⟨G,0⟩ ∧ Basis G
def Has {X : Type} (S : Source X) (G : List Gate) (f : X → Bool) :=
  ∃ j < S.width+G.length, ∀ x, (run G (S.input x)).getD j false=f x

structure Step (n : Nat) (G H : List Gate) (s b : Nat) : Prop where
  valid : Good n H
  initialPart : G<+:H
  size : H.length ≤ G.length+s
  nots : negs H ≤ negs G+b

theorem empty_good (n : Nat) : Good n [] := by simp [Good, ReadsBack, Basis, FanInTwo]

theorem step_id {n : Nat} {G : List Gate} (h : Good n G) : Step n G G 0 0 := by
  exact ⟨h,List.prefix_refl _,by simp,by simp⟩

theorem step_more {n : Nat} {G H : List Gate} {s b s' b' : Nat}
    (h : Step n G H s b) (hs : s ≤ s') (hb : b ≤ b') : Step n G H s' b' :=
  ⟨h.valid,h.initialPart,h.size.trans (Nat.add_le_add_left hs _),h.nots.trans (Nat.add_le_add_left hb _)⟩

theorem step_cat {n : Nat} {G H J : List Gate} {s b r c : Nat}
    (h : Step n G H s b) (u : Step n H J r c) : Step n G J (s+r) (b+c) := by
  exact ⟨u.valid,h.initialPart.trans u.initialPart,
    by have h₁ := h.size; have h₂ := u.size; omega,
    by have h₁ := h.nots; have h₂ := u.nots; omega⟩

theorem run_cat (G H : List Gate) (x : List Bool) : run (G++H) x=run H (run G x) := by
  simp [run,List.foldl_append]

theorem run_len (G : List Gate) (x : List Bool) : (run G x).length=x.length+G.length := by
  induction G using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton G g ih =>
    rw [run_cat]
    change (feed (run G x) g).length=_
    simp [feed,ih,Nat.add_assoc]

theorem run_stable (G : List Gate) (x : List Bool) {j : Nat} (h : j<x.length) :
    (run G x).getD j false=x.getD j false := by
  induction G using List.reverseRecOn with
  | nil => rfl
  | append_singleton G g ih =>
    rw [run_cat]
    change (run G x++[_]).getD j false=_
    rw [List.getD_append _ _ _ _ (by rw [run_len]; omega),ih]

theorem keep {X : Type} {S : Source X} {G H : List Gate} {f : X→Bool}
    (h : G<+:H) (k : Has S G f) : Has S H f := by
  obtain ⟨j,hj,e⟩ := k
  obtain ⟨T,rfl⟩ := h
  refine ⟨j,by simp; omega,?_⟩
  intro x
  rw [run_cat,run_stable _ _ (by rw [run_len,S.len]; exact hj),e x]

theorem has_eq {X : Type} {S : Source X} {G : List Gate} {f g : X→Bool}
    (h : Has S G f) (e : ∀ x, f x=g x) : Has S G g := by
  obtain ⟨j,b,h⟩ := h
  exact ⟨j,b,fun x => (h x).trans (e x)⟩

theorem raw {X : Type} (S : Source X) (G : List Gate) (j : Nat) (h : j<S.width) :
    Has S G (fun x => (S.input x).getD j false) :=
  ⟨j,by omega,fun x => run_stable _ _ (by rwa [S.len])⟩

theorem reads_push {n : Nat} {G : List Gate} (h : ReadsBack n ⟨G,0⟩) (g : Gate)
    (hG : ∀ j∈g.inputs, j<n+G.length) : ReadsBack n ⟨G++[g],0⟩ := by
  intro j hj i hi
  change i∈((G++[g]).getD j ⟨.or,[]⟩).inputs at hi
  by_cases hJ : j<G.length
  · apply h j hJ i
    change i∈(G.getD j ⟨.or,[]⟩).inputs
    rwa [List.getD_append _ _ _ _ hJ] at hi
  · have hj' : j<G.length+1 := by simpa using hj
    have eq : j=G.length := by omega
    subst j
    rw [List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self] at hi
    exact hG _ hi

theorem neg_push (G : List Gate) (g : Gate) :
    negs (G++[g])=negs G+(if g.op=.not then 1 else 0) := by
  unfold negs PEqualNP.NotBracket.notCount
  by_cases h : g.op=.not <;> simp [h]

theorem emit {X : Type} (S : Source X) (G : List Gate) (h : Good S.width G) (g : Gate)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (ht : ∀ i∈g.inputs, i<S.width+G.length) :
    Step S.width G (G++[g]) 1 (if g.op=.not then 1 else 0) ∧
    Has S (G++[g]) (fun x => gateVal g (run G (S.input x))) := by
  refine ⟨⟨⟨reads_push h.1 g ht,?_⟩,⟨[g],rfl⟩,by simp,by rw [neg_push]⟩,?_⟩
  · intro r hr
    rcases List.mem_append.mp hr with hr|hr
    · exact h.2 r hr
    · simp only [List.mem_singleton] at hr
      subst r
      exact hg
  · refine ⟨S.width+G.length,by simp,fun x => ?_⟩
    rw [run_cat]
    have hh : (run G (S.input x)).length = S.width+G.length := by simp [run_len,S.len]
    rw [←hh]
    change (feed (run G (S.input x)) g).getD _ false=_
    rw [feed,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
    rfl

theorem constant {X : Type} {S : Source X} {G : List Gate} (h : Good S.width G)
    (b : Bool) : ∃ H, Step S.width G H 1 0 ∧ Has S H (fun _ => b) := by
  let g : Gate := ⟨if b then .and else .or,[]⟩
  have fit : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2 := by cases b <;> simp [g]
  obtain ⟨hG,hw⟩ := emit S G h g fit (by simp [g])
  refine ⟨G++[g],?_,has_eq hw (fun x => ?_)⟩
  · cases b <;> simpa [g] using hG
  · cases b <;> simp [g,gateVal,GateOp.eval]

def bop (b x y : Bool) := if b then x&&y else x||y

theorem binary {X : Type} {S : Source X} {G : List Gate} (h : Good S.width G) (b : Bool)
    {p q : X→Bool} (hp : Has S G p) (hq : Has S G q) :
    ∃ H, Step S.width G H 1 0 ∧ Has S H (fun x => bop b (p x) (q x)) := by
  obtain ⟨i,hi,he⟩ := hp
  obtain ⟨j,hj,hf⟩ := hq
  let g : Gate := ⟨if b then .and else .or,[i,j]⟩
  have fit : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2 := by cases b <;> simp [g]
  obtain ⟨hG,hw⟩ := emit S G h g fit (by
    intro z hz
    simp only [g,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl <;> assumption)
  refine ⟨_,?_,has_eq hw (fun x => ?_)⟩
  · cases b <;> simpa [g] using hG
  · cases b <;>
      simp only [g,gateVal,bop,Bool.false_eq_true,eq_self,if_true,if_false,GateOp.eval,
        List.map,List.any,List.all,id_eq,Bool.or_false,Bool.and_true,he x,hf x]

theorem unary {X : Type} {S : Source X} {G : List Gate} (h : Good S.width G) {p : X→Bool}
    (hp : Has S G p) : ∃ H, Step S.width G H 1 1 ∧ Has S H (fun x => !(p x)) := by
  obtain ⟨i,hi,hw⟩ := hp
  let g : Gate := ⟨.not,[i]⟩
  obtain ⟨hG,e⟩ := emit S G h g (by simp [g]) (by simp [g,hi])
  exact ⟨_,by simpa [g] using hG,has_eq e (fun x => by
    simp only [g,gateVal,GateOp.eval,List.map,List.headD,hw x])⟩

theorem combo {X : Type} {S : Source X} {G : List Gate} (h : Good S.width G)
    {a b c : X→Bool} (ha : Has S G a) (hb : Has S G b) (hc : Has S G c) :
    ∃ H, Step S.width G H 2 0 ∧ Has S H (fun x => (a x && b x) || c x) := by
  obtain ⟨F,f,hf⟩ := binary h true ha hb
  obtain ⟨H,j,hj⟩ := binary f.valid false hf (keep f.initialPart hc)
  exact ⟨H,step_cat f j,hj⟩

theorem many {X : Type} {S : Source X} {G : List Gate} (h : Good S.width G)
    (d s b : Nat) (F : Nat→X→Bool)
    (new : ∀ j<d, ∀ H, G<+:H → Good S.width H →
      ∃ T, Step S.width H T s b ∧ Has S T (F j)) :
    ∃ H, Step S.width G H (s*d) (b*d) ∧ ∀ j<d, Has S H (F j) := by
  induction d with
  | zero => exact ⟨G,by simpa using step_id h,fun j hj => by omega⟩
  | succ d ih =>
    obtain ⟨H,e,hh⟩ := ih (fun j hj => new j (Nat.lt_succ_of_lt hj))
    obtain ⟨T,ee,ht⟩ := new d (Nat.lt_succ_self _) H e.initialPart e.valid
    refine ⟨T,by simpa only [Nat.mul_succ] using step_cat e ee,?_⟩
    intro j hj
    by_cases hj' : j=d
    · subst j
      exact ht
    · exact keep ee.initialPart (hh j (by omega))

theorem big_or {X : Type} {S : Source X} {G : List Gate} (h : Good S.width G) (hf : Has S G (fun _ => false))
    (L : List (X→Bool)) (hb : ∀ f∈L, Has S G f) :
    ∃ H, Step S.width G H L.length 0 ∧ Has S H (fun x => L.any (fun f => f x)) := by
  induction L with
  | nil => exact ⟨G,step_id h,hf⟩
  | cons f L ih =>
    obtain ⟨T,e,ht⟩ := ih (fun f hf => hb f (List.mem_cons_of_mem _ hf))
    obtain ⟨H,b,hw⟩ := binary e.valid false (keep e.initialPart (hb f (by simp))) ht
    exact ⟨H,step_cat e b,hw⟩

theorem any_on {X I : Type} {S : Source X} {G : List Gate} (h : Good S.width G) (hf : Has S G (fun _ => false))
    (T : Finset I) (F : I→X→Bool) (hT : ∀ i∈T, Has S G (F i)) :
    ∃ H, Step S.width G H T.card 0 ∧ Has S H (fun x => decide (∃ i∈T,F i x=true)) := by
  obtain ⟨H,e,hr⟩ := big_or h hf (T.toList.map F) (by
    intro f hf
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
    exact hT i (by simpa using hi))
  refine ⟨H,by simpa using e,has_eq hr (fun x => ?_)⟩
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true]

def initial {k : Nat} (t : Nat) (x : Word k) := x.filter (fun i => i.val<t)

theorem initial_step {k : Nat} (s : Word k) (j : Fin k) :
    (initial (j.val+1) s).card = (initial j.val s).card+(decide (j∈s)).toNat := by
  have hn : j∉initial j.val s := by simp [initial]
  have he : initial (j.val+1) s = if j∈s then insert j (initial j.val s) else initial j.val s := by
    ext i
    by_cases hi : i=j
    · subst i; by_cases h : j∈s <;> simp [initial,h]
    · have he : i.val < j.val+1 ↔ i.val < j.val := by
        have h : i.val≠j.val := fun e => hi (Fin.ext e)
        omega
      have he' : i ≤ j ↔ i < j := ⟨fun h => lt_of_le_of_ne h hi,le_of_lt⟩
      by_cases h : j∈s <;> simp [initial,hi,he,he',h]
  rw [he]
  by_cases h : j∈s <;> simp [h,card_insert_of_notMem hn]

theorem level_step (a i : Nat) (b : Bool) :
    ((b && decide (i≤a)) || decide (i+1≤a)) = decide (i+1≤a+b.toNat) := by
  cases b
  · simp
  · have h : i+1≤a → i≤a := by omega
    simp only [Bool.true_and, Bool.toNat_true, Nat.add_le_add_iff_right]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    omega

theorem count {X : Type} {S : Source X} {G : List Gate} (h : Good S.width G)
    (hf : Has S G (fun _ => false)) (ht : Has S G (fun _ => true))
    {k : Nat} (Y : X→Word k) (ports : ∀ i : Fin k, Has S G (fun x => decide (i∈Y x))) :
    ∃ H, Step S.width G H (2*k*k) 0 ∧ ∀ i≤k, Has S H (fun x => decide (i≤(Y x).card)) := by
  have levels (t : Nat) (ht' : t≤k) :
      ∃ J, Step S.width G J (2*k*t) 0 ∧
        ∀ j≤k, Has S J (fun x => decide (j≤(initial t (Y x)).card)) := by
    induction t with
    | zero =>
      refine ⟨G,by simpa using step_id h,fun j hj => ?_⟩
      by_cases hz : j=0
      · exact has_eq ht (fun x => by simp [hz])
      · exact has_eq hf (fun x => by simp [initial,hz])
    | succ t ih =>
      obtain ⟨J,hJ,hP⟩ := ih (by omega)
      let i : Fin k := ⟨t,by omega⟩
      let F (j : Nat) (x : X) := decide (j+1≤(initial (t+1) (Y x)).card)
      obtain ⟨H,hH,hW⟩ := many hJ.valid k 2 0 F (fun j hj U hU hu => by
        obtain ⟨V,hV,hv⟩ := combo hu (keep (hJ.initialPart.trans hU) (ports i))
          (keep hU (hP j (by omega))) (keep hU (hP (j+1) (by omega)))
        refine ⟨V,hV,has_eq hv (fun x => ?_)⟩
        simpa only [F,←show i.val=t by rfl,initial_step] using
          (level_step (initial i.val (Y x)).card j (decide (i∈Y x))))
      refine ⟨H,by simpa [Nat.mul_succ] using step_cat hJ hH,fun j hj => ?_⟩
      by_cases hz : j=0
      · exact has_eq (keep (hJ.initialPart.trans hH.initialPart) ht) (fun _ => by simp [hz])
      · simpa only [F,show j-1+1=j by omega] using hW (j-1) (by omega)
  obtain ⟨H,Hs,Hx⟩ := levels k le_rfl
  refine ⟨H,Hs,fun j hj => has_eq (Hx j hj) (fun x => ?_)⟩
  have eq : initial k (Y x)=Y x := by ext i; simp [initial,i.isLt]
  rw [eq]

theorem all_level {X : Type} {S : Source X} {G : List Gate} (hf : Has S G (fun _ => false))
    {d : Nat} {Y : X→Word d} (levels : ∀ j≤d, Has S G (fun x => decide (j≤(Y x).card))) :
    ∀ j, Has S G (fun x => decide (j≤(Y x).card)) := by
  intro j
  by_cases h : j≤d
  · exact levels j h
  · exact has_eq hf (fun x => by
      have he : (Y x).card≤d := by simpa using card_le_univ (Y x)
      simp [show ¬j≤(Y x).card by omega])

def bitAt {X : Type} (q : X→Nat) (i : Nat) := fun x => decide (q x=i)
def upAt {X : Type} (q : X→Nat) (i : Nat) := fun x => decide (i≤q x)

theorem folded (m i a : Nat) :
    ((!(decide (m≤a)) && decide (i≤a)) || decide (m+i≤a)) =
      decide (i ≤ if m≤a then a-m else a) := by
  by_cases h : m≤a
  · simp only [h,if_true,decide_true,Bool.not_true,Bool.false_and,Bool.false_or]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  · have hn : ¬m+i≤a := by omega
    simp [h,hn]

theorem digitize {X : Type} {S : Source X} {G : List Gate} (h : Good S.width G)
    (b p : Nat) (q : X→Nat) (hB : p<2^b) (hq : ∀ x, q x≤p)
    (ht : Has S G (fun _ => true))
    (levels : ∀ i, 0 < i → i ≤ p → Has S G (upAt q i)) :
    ∃ H, Step S.width G H (8*(p+1)) b ∧ ∀ i≤p, Has S H (bitAt q i) := by
  induction b generalizing p G q with
  | zero =>
    have hp : p=0 := by simpa using hB
    refine ⟨G,step_more (step_id h) (by omega) le_rfl,fun i hi => has_eq ht (fun x => ?_)⟩
    have hx := hq x
    have : q x=i := by omega
    simp [bitAt,this]
  | succ b ih =>
    by_cases hp : p=0
    · refine ⟨G,step_more (step_id h) (by omega) (by omega),fun i hi => has_eq ht (fun x => ?_)⟩
      have hx := hq x
      have : q x=i := by omega
      simp [bitAt,this]
    let m := (p+1)/2
    let r := p-m
    have hm : 0 < m ∧ m≤p := by dsimp [m]; omega
    have half : m≤r+1 ∧ 2*r≤p := by dsimp [r,m]; omega
    have br : r<2^b := by rw [pow_succ] at hB; omega
    let q' (x : X) := if m≤q x then q x-m else q x
    have hq' (x : X) : q' x≤r := by
      have hx := hq x
      unfold q'
      split <;> dsimp [r,m] at * <;> omega
    have hc := levels m hm.1 hm.2
    obtain ⟨A,Ae,an⟩ := unary h hc
    obtain ⟨B,Be,hB'⟩ := many Ae.valid r 2 0 (fun i => upAt q' (i+1)) (fun i hi U he hg => by
      have il := levels (i+1) (by omega) (by dsimp [r] at hi; omega)
      have ir := levels (m+(i+1)) (by omega) (by dsimp [r] at hi; omega)
      obtain ⟨J,Je,hj⟩ := combo hg (keep he an)
        (keep (Ae.initialPart.trans he) il) (keep (Ae.initialPart.trans he) ir)
      exact ⟨J,Je,has_eq hj (fun x => folded m (i+1) (q x))⟩)
    have gB := step_cat Ae Be
    obtain ⟨C,Ce,Hc⟩ := ih Be.valid r q' br hq' (keep gB.initialPart ht) (fun i hi hri => by
      simpa only [show i-1+1=i by omega] using hB' (i-1) (by omega))
    obtain ⟨H,He,Hd⟩ := many Ce.valid (p+1) 1 0 (bitAt q) (fun j hj U hpref hg => by
      have later := Ce.initialPart.trans hpref
      by_cases hj' : j < m
      · obtain ⟨V,Ve,hv⟩ := binary hg true (keep (Be.initialPart.trans later) an) (keep hpref (Hc j (by omega)))
        refine ⟨V,Ve,has_eq hv (fun x => ?_)⟩
        have hx := hq x
        by_cases hs : m≤q x
        · have ne : q x≠j := by omega
          simp [bop,upAt,bitAt,q',hs,ne]
        · simp [bop,upAt,bitAt,q',hs]
      · obtain ⟨V,Ve,hv⟩ := binary hg true (keep (gB.initialPart.trans later) hc)
          (keep hpref (Hc (j-m) (by dsimp [r]; omega)))
        refine ⟨V,Ve,has_eq hv (fun x => ?_)⟩
        by_cases hs : m≤q x
        · simp only [bop,upAt,bitAt,q',hs,if_true,decide_true,Bool.true_and]
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          omega
        · have ne : q x≠j := by omega
          simp [bop,upAt,bitAt,q',hs,ne])
    refine ⟨H,step_more (step_cat (step_cat gB Ce) He) ?_ ?_,fun j hj => Hd j (by omega)⟩
    · omega
    · omega

end Build

section Encoding

def countBands (k b : Nat) := k/2^b+1
def offsetMax (k b : Nat) := min k (2^b-1)

theorem numBands_le (k b : Nat) : countBands k b ≤ k+1 :=
  Nat.succ_le_succ (Nat.div_le_self _ _)

theorem bands_fit {k e b : Nat} (h : k+1≤2^e*2^b) : countBands k b ≤ 2^e := by
  have h₀ : k<2^e*2^b := by omega
  exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (pow_pos (by decide) _)).mpr h₀)

def which {k : Nat} (b : Nat) (x : Word k) : Fin (countBands k b) :=
  ⟨x.card/2^b,Nat.lt_succ_of_le (Nat.div_le_div_right (by simpa using card_le_univ x))⟩

theorem word_le {k : Nat} (x : Word k) : x.card≤k := by simpa using card_le_univ x

structure Catalog (k l t b : Nat) where
  word : Fin (countBands k b) → Word l
  gap : ∀ i j, i<j → t<((word i)\(word j)).card

def train {k l t b : Nat} (J : Catalog k l t b) (y : Word k) : Word l := J.word (which b y)

theorem ordered_select {l d : Nat} (S : Finset (Word l)) (h : d≤S.card) :
    ∃ f : Fin d→Word l, Injective f ∧ (∀ j, f j∈S) ∧ ∀ i j, i<j → (f j).card≤(f i).card := by
  induction d generalizing S with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ d ih =>
    have hne : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨a,ha,he⟩ := exists_mem_eq_sup S hne card
    have hS : d≤(S.erase a).card := by rw [card_erase_of_mem ha]; omega
    obtain ⟨f,inj,mem,sort⟩ := ih (S.erase a) hS
    let g : Fin (d+1)→Word l := Fin.cons a f
    have dmem (j : Fin d) := (mem_erase.mp (mem j)).2
    have neq (j : Fin d) := (mem_erase.mp (mem j)).1
    refine ⟨g,?_,?_,?_⟩
    · intro i j eq
      cases i using Fin.cases <;> cases j using Fin.cases
      · rfl
      · exact (neq _ eq.symm).elim
      · exact (neq _ eq).elim
      · exact congrArg Fin.succ (inj eq)
    · intro j
      cases j using Fin.cases with
      | zero => exact ha
      | succ j => exact dmem j
    · intro i j order
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (lt_irrefl _ order).elim
      · exact he ▸ (le_sup (f := card) (dmem _))
      · exact (Fin.not_lt_zero _ order).elim
      · exact sort _ _ (Fin.succ_lt_succ_iff.mp order)

theorem swap_sdiff_le {l : Nat} {a b : Word l} (h : b.card≤a.card) :
    (b\a).card≤(a\b).card := by
  have ab : (a\(a∩b)).card=a.card-(a∩b).card := card_sdiff_of_subset inter_subset_left
  have ba : (b\(b∩a)).card=b.card-(b∩a).card := card_sdiff_of_subset inter_subset_left
  rw [sdiff_inter] at ab ba
  rw [inter_comm b a] at ba
  omega

theorem hasCatalog {k l t e b : Nat} (h : k+1≤2^e*2^b) (hc : Code l t e) :
    Nonempty (Catalog k l t b) := by
  obtain ⟨S,hs,good⟩ := hc
  obtain ⟨f,inj,mem,ord⟩ := ordered_select S ((bands_fit h).trans hs)
  refine ⟨⟨f,?_⟩⟩
  intro i j hij
  by_contra! hle
  have ha : receive t (f i) (f i∩f j) := can_clip _ _ hle
  have hb : receive t (f j) (f i∩f j) := by
    rw [inter_comm]
    exact can_clip _ _ ((swap_sdiff_le (ord _ _ hij)).trans hle)
  exact good (f i) (mem i) (f j) (mem j) (fun h => hij.ne (inj h)) _ ⟨ha,hb⟩

theorem book_test {k l t b : Nat} (J : Catalog k l t b) (y : Word k) (z : Word l)
    (hz : receive t (train J y) z) (j : Fin (countBands k b)) :
    (j.val*2^b≤y.card ∧ (J.word j).card-t≤(z∩J.word j).card) ↔ which b y=j := by
  have hh : 0<2^b := pow_pos (by decide) _
  have main : j.val*2^b≤y.card ↔ j≤which b y := by
    exact (Nat.le_div_iff_mul_le hh).symm
  constructor
  · rintro ⟨h₁,h₂⟩
    by_contra! e
    have hh := lt_of_le_of_ne (main.mp h₁) (Ne.symm e)
    have gap := J.gap _ _ hh
    have hz' : receive t (J.word j) (z∩J.word j) := by
      have hc : (z∩J.word j).card≤(J.word j).card := card_le_card inter_subset_right
      exact ⟨inter_subset_right,by omega⟩
    exact (not_le_of_gt gap) (receive_diff hz' (inter_subset_left.trans hz.1))
  · intro h
    refine ⟨main.mpr (h.symm ▸ le_rfl),?_⟩
    have hz' : z⊆J.word j ∧ (J.word j).card≤z.card+t := by simpa only [receive,train,h] using hz
    rw [inter_eq_left.mpr hz'.1]
    omega

def Ecost (k l : Nat) := 2+2*k*k+8*(k+1)+(k+1)*l

theorem input_port {k : Nat} (w : Fin k→Bool) (i : Fin k) :
    (List.ofFn w).getD i.val false=w i := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,i.isLt,dif_pos,Option.getD_some]

theorem encode {k l t e b : Nat} (J : Catalog k l t b) (h : k+1≤2^e*2^b) :
    ∃ (E : Circuit) (tap : Fin l→Nat),
      FanInTwo E ∧ ReadsBack k E ∧ PEqualNP.NotBracket.notCount E≤e ∧ E.size≤Ecost k l ∧
      (∀ i, tap i < k+E.size) ∧
      ∀ y i, hwire E (bits y) (tap i)=decide (i∈train J y) := by
  let S : Source (Word k) := ⟨k,bits,bits_len⟩
  obtain ⟨F,Fe,hF⟩ := constant (S := S) (empty_good k) false
  obtain ⟨T,Te,hT⟩ := constant (S := S) Fe.valid true
  have hT' := keep Te.initialPart hF
  have read (i : Fin k) : Has S T (fun y => decide (i∈y)) :=
    has_eq (raw S T i.val i.isLt) (fun y => input_port _ i)
  obtain ⟨A,Ae,hA⟩ := count Te.valid hT' hT id read
  have als := all_level (keep Ae.initialPart hT') hA
  let q (y : Word k) := y.card/2^b
  obtain ⟨B,Be,hB⟩ := digitize Ae.valid e (k/2^b) q
    (Nat.lt_of_succ_le (bands_fit h)) (fun y => Nat.div_le_div_right (word_le y))
    (keep Ae.initialPart hT) (fun j hj hq => has_eq (als (j*2^b)) (fun x => by
      apply Bool.eq_iff_iff.mpr
      simp only [upAt,q,decide_eq_true_eq]
      exact (Nat.le_div_iff_mul_le (pow_pos (by decide) _)).symm))
  have orig := step_cat (step_cat Fe Te) (step_cat Ae Be)
  obtain ⟨Y,Ye,hY⟩ := many Be.valid l (k+1) 0 (fun j y => decide (∃ i : Fin l, i.val=j ∧ i∈train J y))
    (fun j hj U hu uh => by
      let w : Fin l := ⟨j,hj⟩
      let choices := (univ : Finset (Fin (countBands k b))).filter (fun i => w∈J.word i)
      obtain ⟨H,He,hH⟩ := any_on uh (keep (Ae.initialPart.trans (Be.initialPart.trans hu)) hT') choices
        (fun i => bitAt q i.val)
        (fun i _ => keep hu (hB i.val (Nat.le_of_lt_succ i.isLt)))
      refine ⟨H,step_more He ((card_le_univ choices).trans (by simp only [Fintype.card_fin]; apply numBands_le)) le_rfl,
        has_eq hH (fun x => ?_)⟩
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,choices,mem_filter,mem_univ,true_and,bitAt]
      constructor
      · rintro ⟨i,hi,eq⟩
        have he : which b x=i := Fin.ext eq
        exact ⟨w,rfl,by simpa only [train,he] using hi⟩
      · rintro ⟨i,eq,hi⟩
        have he : i=w := Fin.ext eq
        subst i
        exact ⟨which b x,hi,rfl⟩)
  have ht (i : Fin l) : Has S Y (fun y => decide (i∈train J y)) :=
    has_eq (hY i.val i.isLt) (fun x => by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,Fin.val_inj]
      exact ⟨fun ⟨j,he,hj⟩ => he ▸ hj,fun h => ⟨i,rfl,h⟩⟩)
  choose tap tb te using ht
  have all := step_cat orig Ye
  have hsz := all.size
  have hneg := all.nots
  refine ⟨⟨Y,0⟩,tap,Ye.valid.2,Ye.valid.1,?_,?_,tb,fun y i => te i y⟩
  · simpa [negs,PEqualNP.NotBracket.notCount] using hneg
  · change Y.length≤Ecost k l
    have he := numBands_le k b
    change k/2^b+1≤k+1 at he
    simp only [List.length_nil,zero_add] at hsz
    unfold Ecost
    omega

end Encoding

section Decoding

variable {k l t b : Nat}

abbrev Run (J : Catalog k l t b) := {x : Word k × Word k × Word l // receive t (train J x.2.1) x.2.2}
abbrev row {J : Catalog k l t b} (x : Run J) := x.val.1
abbrev col {J : Catalog k l t b} (x : Run J) := x.val.2.1
abbrev got {J : Catalog k l t b} (x : Run J) := x.val.2.2
def coRow {J : Catalog k l t b} (x : Run J) := (univ : Word k)\row x
def decSource (J : Catalog k l t b) : Source (Run J) :=
  ⟨3*k+l,fun x => ins (row x) (col x) (got x),fun x => ins_len ..⟩

theorem segment {X : Type} (S : Source X) (G : List Gate) (a : Nat) {d : Nat}
    (ws : X→Fin d→Bool) (L R : X→List Bool)
    (le : ∀ x, (L x).length=a)
    (eq : ∀ x, S.input x=L x++(List.ofFn (ws x)++R x)) (hw : a+d≤S.width)
    (i : Fin d) : Has S G (fun x => ws x i) := by
  have hi := i.isLt
  apply has_eq (raw S G (a+i.val) (by omega))
  intro x
  rw [eq x,← le x,List.getD_append_right _ _ _ _ (by omega)]
  have e : (L x).length+i.val-(L x).length=i.val := by omega
  rw [e,List.getD_append _ _ _ _ (by simpa using hi)]
  exact input_port _ i

theorem row_in (J : Catalog k l t b) (G : List Gate) (i : Fin k) :
    Has (decSource J) G (fun x => decide (i∈row x)) :=
  segment (decSource J) G 0 (fun x j => decide (j∈row x)) (fun _ => [])
    (fun x => dual (row x)++bits (col x)++bits (got x)) (fun _ => rfl)
    (fun x => by simp only [decSource,ins,bits,List.nil_append,List.append_assoc]) (by dsimp [decSource]; omega) i

theorem corow_in (J : Catalog k l t b) (G : List Gate) (i : Fin k) :
    Has (decSource J) G (fun x => decide (i∈coRow x)) := by
  apply has_eq (segment (decSource J) G k (fun x j => decide (j∉row x)) (fun x => bits (row x))
    (fun x => bits (col x)++bits (got x)) (fun x => bits_len _)
    (fun x => by simp only [decSource,ins,dual,List.append_assoc]) (by dsimp [decSource]; omega) i)
  intro x
  simp [coRow]

theorem col_in (J : Catalog k l t b) (G : List Gate) (i : Fin k) :
    Has (decSource J) G (fun x => decide (i∈col x)) :=
  segment (decSource J) G (2*k) (fun x j => decide (j∈col x)) (fun x => bits (row x)++dual (row x))
    (fun x => bits (got x)) (fun x => by simp only [List.length_append,bits_len,dual_len]; omega)
    (fun x => by simp only [decSource,ins,bits,List.append_assoc]) (by dsimp [decSource]; omega) i

theorem got_in (J : Catalog k l t b) (G : List Gate) (i : Fin l) :
    Has (decSource J) G (fun x => decide (i∈got x)) :=
  segment (decSource J) G (3*k) (fun x j => decide (j∈got x))
    (fun x => bits (row x)++dual (row x)++bits (col x)) (fun _ => [])
    (fun x => by simp only [List.length_append,bits_len,dual_len]; omega)
    (fun x => by simp only [decSource,ins,bits,List.append_assoc,List.append_nil]) (by rfl) i

theorem manyFin {X : Type} {S : Source X} {G : List Gate} (h : Good S.width G)
    (d s b : Nat) (F : Fin d→X→Bool)
    (new : ∀ j, ∀ H, G<+:H → Good S.width H → ∃ T, Step S.width H T s b ∧ Has S T (F j)) :
    ∃ H, Step S.width G H (s*d) (b*d) ∧ ∀ j, Has S H (F j) := by
  let P (j : Nat) (x : X) := if hj : j<d then F ⟨j,hj⟩ x else false
  obtain ⟨H,e,hH⟩ := many h d s b P (fun j hj U he hu => by
    simpa only [P,dif_pos hj] using new ⟨j,hj⟩ U he hu)
  exact ⟨H,e,fun j => by simpa only [P,dif_pos j.isLt] using hH j.val j.isLt⟩

def address (J : Catalog k l t b) (i : Fin (countBands k b)) (x : Run J) :=
  decide (which b (col x)=i)

theorem address_all (J : Catalog k l t b) {G : List Gate} (h : Good (3*k+l) G)
    (hf : Has (decSource J) G (fun _ => false)) (ht : Has (decSource J) G (fun _ => true))
    (colLev : ∀ j : Nat, Has (decSource J) G (fun x => decide (j≤(col x).card))) :
    ∃ H, Step (3*k+l) G H ((2*l*l+1)*countBands k b) 0 ∧ ∀ j, Has (decSource J) H (address J j) := by
  suffices ∃ H, Step (decSource J).width G H ((2*l*l+1)*countBands k b) (0*countBands k b) ∧
      ∀ j, Has (decSource J) H (address J j) by
    simpa only [Nat.zero_mul,decSource] using this
  apply manyFin (S := decSource J) h _ (2*l*l+1) 0 (address J)
  intro j U extU uGood
  let W := J.word j
  have wg (i : Fin l) : Has (decSource J) U (fun x => decide (i∈got x∩W)) := by
    by_cases hi : i∈W
    · exact has_eq (got_in J U i) (fun x => by simp [mem_inter,hi])
    · exact has_eq (keep extU hf) (fun x => by simp [mem_inter,hi])
  obtain ⟨A,Ae,hA⟩ := count uGood (keep extU hf) (keep extU ht) (fun x => got x∩W) wg
  obtain ⟨B,Be,hB⟩ := binary Ae.valid true
    (keep (extU.trans Ae.initialPart) (colLev (j.val*2^b))) (hA (W.card-t) (by have h := word_le W; omega))
  exact ⟨B,step_cat Ae Be,has_eq hB (fun x => by
    apply Bool.eq_iff_iff.mpr
    simp only [bop,if_true,Bool.and_eq_true,decide_eq_true_eq,address]
    exact book_test J (col x) (got x) x.property j)⟩

def residue (J : Catalog k l t b) (x : Run J) := (col x).card % 2^b

theorem residue_le (J : Catalog k l t b) (x : Run J) : residue J x≤offsetMax k b := by
  apply le_min
  · exact (Nat.mod_le ..).trans (word_le (col x))
  · have h := Nat.mod_lt (col x).card (show 0 < (2 : Nat)^b from pow_pos (by decide) b)
    unfold residue
    omega

theorem residue_bound (k b : Nat) : offsetMax k b < 2^b := by
  have h : 0<2^b := pow_pos (by decide) b
  have le := min_le_right k (2^b-1)
  unfold offsetMax
  omega

theorem residue_levels (J : Catalog k l t b) {G : List Gate} (h : Good (3*k+l) G)
    (hf : Has (decSource J) G (fun _ => false))
    (addrs : ∀ j, Has (decSource J) G (address J j))
    (colLev : ∀ j : Nat, Has (decSource J) G (fun x => decide (j≤(col x).card))) :
    ∃ H, Step (3*k+l) G H (2*countBands k b*offsetMax k b) 0 ∧
      ∀ i, 0 < i → i ≤ offsetMax k b → Has (decSource J) H (upAt (residue J) i) := by
  obtain ⟨H,e,hH⟩ := many (S := decSource J) h (offsetMax k b) (2*countBands k b) 0
    (fun i => upAt (residue J) (i+1)) (fun i hi U eU good => by
      let part (j : Fin (countBands k b)) (x : Run J) :=
        address J j x && decide (j.val*2^b+(i+1)≤(col x).card)
      obtain ⟨A,Ae,hA⟩ := manyFin good _ 1 0 part (fun j V eV vGood => by
        have pf := eU.trans eV
        exact binary vGood true (keep pf (addrs j)) (keep pf (colLev (j.val*2^b+(i+1)))))
      obtain ⟨B,Be,hB⟩ := any_on Ae.valid (keep (eU.trans Ae.initialPart) hf) univ part (fun j _ => hA j)
      have zB : Step (decSource J).width A B (countBands k b) 0 := by
        simpa only [Finset.card_univ,Fintype.card_fin] using Be
      refine ⟨B,by simpa only [Nat.one_mul,Nat.zero_mul,Nat.zero_add,two_mul] using step_cat Ae zB,
        has_eq hB (fun x => ?_)⟩
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,upAt,part,address,Bool.and_eq_true,mem_univ,true_and]
      have h₀ : (col x).card % 2^b+2^b*((col x).card/2^b)=(col x).card := Nat.mod_add_div ..
      constructor
      · rintro ⟨j,eq,h⟩
        subst j
        change (col x).card/2^b*2^b+(i+1)≤(col x).card at h
        rw [Nat.mul_comm ((col x).card/2^b)] at h
        unfold residue
        omega
      · intro h
        refine ⟨which b (col x),rfl,?_⟩
        change (col x).card/2^b*2^b+(i+1)≤(col x).card
        rw [Nat.mul_comm ((col x).card/2^b)]
        unfold residue at h
        omega)
  exact ⟨H,by simpa only [Nat.zero_mul,decSource] using e,fun i hi hu => by
    simpa only [show i-1+1=i by omega] using hH (i-1) (by omega)⟩

theorem rank_wires (J : Catalog k l t b) {G : List Gate} (h : Good (3*k+l) G)
    (addr : ∀ j, Has (decSource J) G (address J j))
    (off : ∀ i≤offsetMax k b, Has (decSource J) G (bitAt (residue J) i)) :
    ∃ H, Step (3*k+l) G H (k+1) 0 ∧ ∀ d≤k, Has (decSource J) H (fun x => decide ((col x).card=d)) := by
  obtain ⟨H,He,hH⟩ := many (S := decSource J) h (k+1) 1 0
    (fun d x => decide ((col x).card=d)) (fun d hd U eU good => by
      let j : Fin (countBands k b) := ⟨d/2^b,Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))⟩
      have hb : d % 2^b≤offsetMax k b := by
        apply le_min ((Nat.mod_le ..).trans (by omega))
        have hu := Nat.mod_lt d (show 0 < (2 : Nat)^b from pow_pos (by decide) b)
        omega
      obtain ⟨V,Ve,hV⟩ := binary good true (keep eU (addr j)) (keep eU (off _ hb))
      refine ⟨V,Ve,has_eq hV (fun x => ?_)⟩
      apply Bool.eq_iff_iff.mpr
      simp only [bop,if_true,Bool.and_eq_true,decide_eq_true_eq,address,bitAt,residue]
      constructor
      · rintro ⟨h₁,h₂⟩
        have h₁ : (col x).card/2^b=d/2^b := congrArg Fin.val h₁
        have h₂ : (col x).card % 2^b=d % 2^b := of_decide_eq_true h₂
        calc
          (col x).card = (col x).card % 2^b+2^b*((col x).card/2^b) := (Nat.mod_add_div ..).symm
          _ = d := by rw [h₁,h₂,Nat.mod_add_div]
      · intro e
        exact ⟨Fin.ext (congrArg (·/2^b) e),decide_eq_true (congrArg (·%2^b) e)⟩)
  exact ⟨H,by simpa only [Nat.one_mul,Nat.zero_mul,decSource] using He,fun d hd => hH d (by omega)⟩

theorem inter_ports {X : Type} {S : Source X} {G : List Gate} (h : Good S.width G)
    {d : Nat} (L R : X→Word d)
    (hl : ∀ i : Fin d, Has S G (fun x => decide (i∈L x)))
    (hr : ∀ i : Fin d, Has S G (fun x => decide (i∈R x))) :
    ∃ H, Step S.width G H d 0 ∧ ∀ i : Fin d, Has S H (fun x => decide (i∈L x∩R x)) := by
  obtain ⟨H,Hs,Hf⟩ := manyFin h d 1 0 (fun i x => decide (i∈L x∩R x))
    (fun i U he hu => by
      obtain ⟨V,Ve,hV⟩ := binary hu true (keep he (hl i)) (keep he (hr i))
      exact ⟨V,Ve,has_eq hV (fun x => by
        apply Bool.eq_iff_iff.mpr
        simp only [bop,if_true,decide_eq_true_eq,Bool.and_eq_true,mem_inter])⟩)
  exact ⟨H,by simpa using Hs,Hf⟩

def pos {J : Catalog k l t b} (x : Run J) := row x ∩ col x
def neg {J : Catalog k l t b} (x : Run J) := coRow x ∩ col x

theorem card_split {J : Catalog k l t b} (x : Run J) :
    (pos x).card+(neg x).card = (col x).card := by
  have h : Disjoint (pos x) (neg x) := by
    rw [disjoint_left]
    intro a ha hb
    simp only [pos,neg,coRow,mem_inter,mem_sdiff,mem_univ,true_and] at ha hb
    exact hb.1 ha.1
  rw [←card_union_of_disjoint h]
  congr 1
  ext a
  simp only [pos,neg,coRow,mem_union,mem_inter,mem_sdiff,mem_univ,true_and]
  tauto

abbrev PairRank (k : Nat) := Fin (k+1) × Fin (k+1)

def fits_pair {J : Catalog k l t b} (p : PairRank k) (x : Run J) :=
  (col x).card=p.1.val ∧ p.2.val≤(pos x).card ∧ p.1.val-p.2.val≤(neg x).card

theorem fit_pair_iff {J : Catalog k l t b} (p : PairRank k) (x : Run J) :
    fits_pair p x ↔ (col x).card=p.1.val ∧ (pos x).card=p.2.val := by
  have hh := card_split x
  unfold fits_pair
  omega

theorem prepare_pairs (J : Catalog k l t b) {G : List Gate} (h : Good (3*k+l) G)
    (dEq : ∀ i≤k, Has (decSource J) G (fun x => decide ((col x).card=i)))
    (pLev : ∀ i, Has (decSource J) G (fun x => decide (i≤(pos x).card)))
    (nLev : ∀ i, Has (decSource J) G (fun x => decide (i≤(neg x).card))) :
    ∃ H, Step (3*k+l) G H (2*(k+1)*(k+1)) 0 ∧
      ∀ p : PairRank k, Has (decSource J) H (fun x => decide (fits_pair p x)) := by
  let E : PairRank k ≃ Fin ((k+1)*(k+1)) := finProdFinEquiv
  obtain ⟨H,He,hH⟩ := manyFin h ((k+1)*(k+1)) 2 0
    (fun i x => decide (fits_pair (E.symm i) x)) (fun i U eU hu => by
      let p := E.symm i
      obtain ⟨A,Ae,hA⟩ := binary hu true (keep eU (pLev p.2.val)) (keep eU (nLev (p.1.val-p.2.val)))
      obtain ⟨B,Be,hB⟩ := binary Ae.valid true
        (keep (eU.trans Ae.initialPart) (dEq p.1.val (by have h := p.1.isLt; omega))) hA
      exact ⟨B,step_cat Ae Be,has_eq hB (fun x => by
        apply Bool.eq_iff_iff.mpr
        simp only [bop,if_true,Bool.and_eq_true,decide_eq_true_eq,fits_pair,p]
        exact ⟨fun h => @decide_eq_true _ (Classical.propDecidable _) h,
          fun h => @of_decide_eq_true _ (Classical.propDecidable _) h⟩)⟩)
  exact ⟨H,by simpa only [Nat.mul_assoc,Nat.zero_mul,decSource] using He,fun p => by simpa only [E.symm_apply_apply] using hH (E p)⟩

theorem value_wire (J : Catalog k l t b) {G : List Gate} (h : Good (3*k+l) G)
    (hf : Has (decSource J) G (fun _ => false))
    (tests : ∀ p : PairRank k, Has (decSource J) G (fun x => decide (fits_pair p x))) (v : Bool) :
    ∃ H, Step (3*k+l) G H ((k+1)*(k+1)) 0 ∧
      Has (decSource J) H (fun x => decide (odd (pos x).card=v)) := by
  let group := (univ : Finset (PairRank k)).filter (fun p => odd p.2.val=v)
  obtain ⟨T,Te,hT⟩ := any_on h hf group (fun p x => decide (fits_pair p x)) (fun p _ => tests p)
  refine ⟨T,step_more Te ((card_le_univ group).trans (by simp)) le_rfl,has_eq hT (fun x => ?_)⟩
  apply Bool.eq_iff_iff.mpr
  simp only [group,decide_eq_true_eq,mem_filter,mem_univ,true_and,fit_pair_iff]
  constructor
  · rintro ⟨p,hp,_,eq⟩
    rw [eq]
    exact hp
  · intro hx
    let p : PairRank k := (⟨(col x).card,Nat.lt_succ_of_le (word_le _)⟩,⟨(pos x).card,Nat.lt_succ_of_le (word_le _)⟩)
    exact ⟨p,hx,rfl,rfl⟩

def Dcost (k l : Nat) :=
  2+2*k*k+(2*l*l+1)*(k+1)+2*(k+1)*(k+1)+8*(k+1)+(k+1)+2*k+4*k*k+4*(k+1)*(k+1)

theorem decode (J : Catalog k l t b) :
    ∃ (C : Circuit) (u v : Nat),
      FanInTwo C ∧ ReadsBack (3*k+l) C ∧ PEqualNP.NotBracket.notCount C≤b ∧ C.size≤Dcost k l ∧
      u<3*k+l+C.size ∧ v<3*k+l+C.size ∧
      ∀ x : Run J, hwire C (ins (row x) (col x) (got x)) u=odd (pos x).card ∧
        hwire C (ins (row x) (col x) (got x)) v= !(odd (pos x).card) := by
  let S := decSource J
  obtain ⟨F,Fe,hF⟩ := constant (S := S) (empty_good (3*k+l)) false
  obtain ⟨T,Te,hT⟩ := constant (S := S) Fe.valid true
  have F0 := keep Te.initialPart hF
  obtain ⟨A,Ae,hA⟩ := count Te.valid F0 hT col (col_in J T)
  have AY := all_level (keep Ae.initialPart F0) hA
  obtain ⟨B,Be,hB⟩ := address_all J Ae.valid (keep Ae.initialPart F0) (keep Ae.initialPart hT) AY
  have AB := step_cat Ae Be
  obtain ⟨D,De,hD⟩ := residue_levels J Be.valid (keep AB.initialPart F0) hB (fun i => keep Be.initialPart (AY i))
  have TD := step_cat AB De
  obtain ⟨E,Ee,hE⟩ := digitize De.valid b (offsetMax k b) (residue J) (residue_bound k b)
    (residue_le J) (keep TD.initialPart hT) hD
  have TE := step_cat TD Ee
  obtain ⟨G,Ge,hG⟩ := rank_wires J Ee.valid (fun j => keep (De.initialPart.trans Ee.initialPart) (hB j)) hE
  have TG := step_cat TE Ge
  obtain ⟨I,Ie,hI⟩ := inter_ports Ge.valid row col (row_in J G) (col_in J G)
  obtain ⟨U,Ue,hU⟩ := inter_ports Ie.valid coRow col (corow_in J I) (col_in J I)
  have TU := step_cat TG (step_cat Ie Ue)
  obtain ⟨V,Ve,hV⟩ := count Ue.valid (keep TU.initialPart F0) (keep TU.initialPart hT) pos
    (fun j => keep Ue.initialPart (hI j))
  obtain ⟨W,We,hW⟩ := count Ve.valid
    (keep (TU.initialPart.trans Ve.initialPart) F0) (keep (TU.initialPart.trans Ve.initialPart) hT) neg
    (fun j => keep Ve.initialPart (hU j))
  have TW := step_cat TU (step_cat Ve We)
  have GW := (step_cat (step_cat Ie Ue) (step_cat Ve We)).initialPart
  have falseW := keep TW.initialPart F0
  have posW := all_level falseW (fun i hi => keep We.initialPart (hV i hi))
  have negW := all_level falseW hW
  obtain ⟨Y,Ye,hY⟩ := prepare_pairs J We.valid (fun i hi => keep GW (hG i hi)) posW negW
  have falseY := keep Ye.initialPart falseW
  obtain ⟨Z,Ze,hZ⟩ := value_wire J Ye.valid falseY hY true
  obtain ⟨P,Pe,hP⟩ := value_wire J Ze.valid (keep Ze.initialPart falseY) (fun j => keep Ze.initialPart (hY j)) false
  have all := step_cat (step_cat Fe Te) (step_cat TW (step_cat Ye (step_cat Ze Pe)))
  obtain ⟨u,ub,hu⟩ := keep Pe.initialPart hZ
  obtain ⟨v,vb,hv⟩ := hP
  refine ⟨⟨P,u⟩,u,v,Pe.valid.2,Pe.valid.1,?_,?_,ub,vb,fun x => ?_⟩
  · simpa [negs,PEqualNP.NotBracket.notCount] using all.nots
  · have sz := all.size
    simp only [List.length_nil,zero_add] at sz
    have h₁ := Nat.mul_le_mul_left (2*l*l+1) (numBands_le k b)
    have pk : offsetMax k b≤k := min_le_left _ _
    have h₂ : 2*countBands k b*offsetMax k b ≤ 2*(k+1)*(k+1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 (numBands_le k b)) (pk.trans (Nat.le_succ _))
    have h₃ := Nat.mul_le_mul_left 8 (Nat.succ_le_succ pk)
    have h₄ : 4*k*k=2*k*k+2*k*k := by ring
    have h₅ : 4*(k+1)*(k+1)=2*(k+1)*(k+1)+(k+1)*(k+1)+(k+1)*(k+1) := by ring
    change P.length≤Dcost k l
    unfold Dcost
    omega
  · constructor
    · exact (hu x).trans (by cases hr : odd (pos x).card <;> simp [hr])
    · exact (hv x).trans (by cases hr : odd (pos x).card <;> simp [hr])

theorem costs (k l : Nat) :
    Ecost k l+Dcost k l ≤ 64*((k+1)^3+(k+1)*(l+1)^2) := by
  unfold Ecost Dcost
  nlinarith [Nat.zero_le (k*k),Nat.zero_le (k*k*k),Nat.zero_le (k*l),
    Nat.zero_le (l*l),Nat.zero_le (k*l*l)]

theorem sufficient {k l t e b : Nat} (h : k+1≤2^e*2^b) (c : Code l t e) :
    Nonempty (Fit k l t e b (64*((k+1)^3+(k+1)*(l+1)^2))) := by
  obtain ⟨J⟩ := hasCatalog h c
  obtain ⟨E,taps,ef,er,en,es,et,ee⟩ := encode J h
  obtain ⟨C,u,v,cf,cr,cn,cs,cu,cv,cc⟩ := decode J
  refine ⟨⟨E,C,train J,taps,u,v,ef,er,en,et,ee,cf,cr,cn,cu,cv,(Nat.add_le_add es cs).trans (costs k l),?_⟩⟩
  intro x y r h
  exact cc (⟨(x,y,r),h⟩ : Run J)

end Decoding

theorem main (k l t e b : Nat) :
    ((∃ cap, Nonempty (Fit k l t e b cap)) → k+1≤2^e*2^b) ∧
    (k+1≤2^e*2^b → Code l t e → Nonempty (Fit k l t e b (64*((k+1)^3+(k+1)*(l+1)^2)))) ∧
    ((2^e-1)*2^b<k+1 → (∃ cap, Nonempty (Fit k l t e b cap)) → Code l t e) := by
  exact ⟨by rintro ⟨_,⟨D⟩⟩; exact necessary D,sufficient,by rintro h ⟨_,⟨D⟩⟩; exact terminal_code D h⟩

end

theorem decide_same (p : Prop) (d₁ d₂ : Decidable p) : @decide p d₁=@decide p d₂ := by
  rw [Subsingleton.elim d₁ d₂]

theorem bits_same {k : Nat} (x : Word k) (D : DecidablePred (fun i => i∈x)) :
    (List.ofFn (fun i => @decide (i∈x) (D i)))=bits x := by
  unfold bits
  congr 1
  funext i
  exact decide_same _ _ _

theorem ins_same {k l : Nat} (x y : Word k) (r : Word l)
    (A : DecidablePred (fun i => i∉x)) (B : DecidablePred (fun j => j∈r)) :
    bits x ++ (List.ofFn (fun i => @decide (i∉x) (A i))) ++ bits y ++
      (List.ofFn (fun j => @decide (j∈r) (B j))) = ins x y r := by
  have h : (List.ofFn (fun i => @decide (i∉x) (A i)))=dual x := by
    unfold dual
    congr 1
    funext i
    exact decide_same _ _ _
  rw [h,bits_same]
  rfl

theorem wire_change (C : Circuit) {A B : List Bool} (u v : Nat) (q : Bool) (h : A=B) :
    (hwire C A u=q ∧ hwire C A v= !q) ↔ (hwire C B u=q ∧ hwire C B v= !q) := by rw [h]

theorem inter_same {k : Nat} (x y : Word k) (D₁ D₂ : DecidableEq (Fin k)) :
    @min (Word k) (@Finset.instMin _ D₁) x y = @min (Word k) (@Finset.instMin _ D₂) x y := by
  rw [Subsingleton.elim D₁ D₂]

end PEqualNP.Outside.L_lib_2240_aux

theorem PEqualNP.Outside.L_lib_2240 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k l t e b : Nat,
  let V := Finset (Fin k)
  let W := Finset (Fin l)
  let bits := fun y : V => List.ofFn (fun i : Fin k => decide (i ∈ y))
  let recv := fun a r : W => r ⊆ a ∧ a.card ≤ r.card+t
  let code := ∃ S : Finset W, 2^e ≤ S.card ∧ ∀ a ∈ S, ∀ c ∈ S,
    a ≠ c → ∀ r : W, ¬(recv a r ∧ recv c r)
  let fit := fun cap : Nat =>
    ∃ (E C : PEqualNP.CircuitLowerBounds.Circuit) (h : V → W) (tap : Fin l → Nat) (u v : Nat),
      PEqualNP.MetaComplexity.FanInTwo E ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack k E ∧
      PEqualNP.NotBracket.notCount E ≤ e ∧ (∀ i, tap i < k+E.size) ∧
      (∀ y i, (E.wires (bits y)).getD (tap i) false = decide (i ∈ h y)) ∧
      PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (3*k+l) C ∧
      PEqualNP.NotBracket.notCount C ≤ b ∧ u < 3*k+l+C.size ∧ v < 3*k+l+C.size ∧
      E.size+C.size ≤ cap ∧ ∀ (x y : V) (r : W), recv (h y) r →
        let ws := C.wires (bits x ++ (List.ofFn fun i : Fin k => decide (i ∉ x)) ++ bits y ++
          (List.ofFn fun j : Fin l => decide (j ∈ r)))
        let f := decide ((x ∩ y).card % 2 = 1)
        ws.getD u false = f ∧ ws.getD v false = !f
  let limit := 2^e * 2^b
  let size := 64*((k+1)^3+(k+1)*(l+1)^2)
  ((∃ cap, fit cap) → k+1 ≤ limit) ∧
  (k+1 ≤ limit → code → fit size) ∧
  ((2^e-1)*2^b < k+1 → (∃ cap, fit cap) → code) := by
  intro k l t e b V W bits recv code fit limit size
  have cb (x : V) : bits x=PEqualNP.Outside.L_lib_2240_aux.bits x :=
    PEqualNP.Outside.L_lib_2240_aux.bits_same x _
  have oddEq (d : Nat) (D : Decidable (d % 2=1)) :
      @decide (d % 2=1) D=PEqualNP.Outside.L_lib_2240_aux.odd d :=
    PEqualNP.Outside.L_lib_2240_aux.decide_same _ _ _
  have interEq (x y : V) :
      @min V (@Finset.instMin _ (fun a b => Classical.propDecidable (a=b))) x y=x∩y :=
    PEqualNP.Outside.L_lib_2240_aux.inter_same x y _ _
  have fitEq (cap : Nat) : fit cap ↔ Nonempty (PEqualNP.Outside.L_lib_2240_aux.Fit k l t e b cap) := by
    unfold fit
    dsimp only
    simp only [cb,PEqualNP.Outside.L_lib_2240_aux.ins_same,interEq,oddEq]
    constructor
    · rintro ⟨E,C,h,tap,u,v,ef,er,en,et,ee,cf,cr,cn,cu,cv,cs,cc⟩
      refine ⟨⟨E,C,h,tap,u,v,ef,er,en,et,?_,cf,cr,cn,cu,cv,cs,?_⟩⟩
      · intro y i
        exact (ee y i).trans (PEqualNP.Outside.L_lib_2240_aux.decide_same _ _ _)
      · intro x y r hr
        exact (PEqualNP.Outside.L_lib_2240_aux.wire_change C u v _
          (PEqualNP.Outside.L_lib_2240_aux.ins_same x y r _ _)).mp (cc x y r hr)
    · rintro ⟨D⟩
      refine ⟨D.E,D.C,D.h,D.tap,D.u,D.v,D.eBasis,D.eBack,D.eNeg,D.taps,?_,D.cBasis,D.cBack,
        D.cNeg,D.uBound,D.vBound,D.size,?_⟩
      · intro y i
        exact (D.encodes y i).trans (PEqualNP.Outside.L_lib_2240_aux.decide_same _ _ _)
      · intro x y r hr
        exact (PEqualNP.Outside.L_lib_2240_aux.wire_change D.C D.u D.v _
          (PEqualNP.Outside.L_lib_2240_aux.ins_same x y r _ _)).mpr (D.decodes x y r hr)
  simp only [fitEq]
  exact PEqualNP.Outside.L_lib_2240_aux.main k l t e b
