import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2318_aux

open Finset
open scoped BigOperators

abbrev Site (m n : ℕ) := Fin m × Fin n × Fin n
abbrev Filling (m n : ℕ) := Finset (Site m n)
abbrev History := List (List Bool)
abbrev Policy (m n : ℕ) := History → List (Site m n)

def ideal (I : Filling m n) : Prop :=
  ∀ a : Fin m, ∀ x y u v : Fin n, u  ≤  x → v  ≤  y → (a,x,y)∈I → (a,u,v)∈I

def history (y : ℕ → List Bool) (i : ℕ) : History := List.ofFn (fun j : Fin i => y j.val)

noncomputable def reply (q : List (Site m n)) (I : Filling m n) : List Bool :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  q.map (fun x => decide (x∈I))

def fits (R : ℕ) (P : Policy m n) (I : Filling m n) (y : ℕ → List Bool) : Prop :=
  ∀ i : Fin R, y i.val=reply (P (history y i.val)) I

def works (m n R : ℕ) (A : Fin R → ℕ) : Prop :=
  ∃ P : Policy m n,
    (∀ I y, ideal I → fits R P I y → ∀ i : Fin R, (P (history y i.val)).length  ≤  A i) ∧
    ∀ I K y, ideal I → ideal K → fits R P I y → fits R P K y → I=K

def test (m n R : ℕ) (A : Fin R → ℕ) : Prop :=
  ∃ (k : ℕ) (s : Fin k → Fin R), 0 < k ∧ StrictMono s ∧
    m^(2^k-1)*n^(2^k)  ≤  ∏ j : Fin k, (A (s j))^(2^j.val)

def sameOn (Q : List (Site m n)) (I K : Filling m n) : Prop :=
  ∀ x ∈ Q, x∈I ↔ x∈K

lemma reply_sameOn {Q : List (Site m n)} {I K : Filling m n} (h : reply Q I=reply Q K) :
    sameOn Q I K := by
  classical
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  induction Q with
  | nil => simp [sameOn]
  | cons a L ih =>
    have e : (decide (a∈I) : Bool)=decide (a∈K) ∧ reply L I=reply L K := by
      simpa only [reply,List.map_cons,List.cons.injEq] using h
    intro x hx
    rcases List.mem_cons.mp hx with eq|hm
    · subst x
      exact Iff.of_eq (by simpa only [decide_eq_true_eq] using congrArg (fun b : Bool => b=true) e.1)
    · exact ih e.2 _ hm

lemma history_length (y : ℕ → List Bool) (i : ℕ) : (history y i).length=i := by simp [history]

lemma history_ext {y z : ℕ → List Bool} {i : ℕ} (h : ∀ j < i, y j=z j) : history y i=history z i := by
  unfold history
  congr 1
  funext j
  exact h j.val j.isLt

lemma history_at {y z : ℕ → List Bool} {i j : ℕ} (hj : j < i) (h : history y i=history z i) :
    y j=z j := by
  have e := congrArg (fun l : History => l[j]?) h
  simpa [history,hj] using e

lemma rule_from_queries (Q : ℕ → Filling m n → List (Site m n)) (A : Fin R → ℕ)
    (bound : ∀ i : Fin R, ∀ I, ideal I → (Q i.val I).length  ≤  A i)
    (consistent : ∀ i  ≤  R, ∀ I K, ideal I → ideal K →
      (∀ j < i, sameOn (Q j I) I K) → Q i I=Q i K)
    (unique : ∀ I K, ideal I → ideal K → (∀ j < R, sameOn (Q j I) I K) → I=K) :
    works m n R A := by
  classical
  let good (L : History) (I : Filling m n) :=
    ideal I ∧ L=history (fun j => reply (Q j I) I) L.length
  let pick (L : History) : Filling m n :=
    if h : ∃ I, good L I then Classical.choose h else ∅
  let P : Policy m n := fun L => Q L.length (pick L)
  have good_pick {L : History} (h : ∃ I, good L I) : good L (pick L) := by
    unfold pick
    rw [dif_pos h]
    exact Classical.choose_spec h
  have cohere {I K : Filling m n} (hI : ideal I) (hK : ideal K) (i : ℕ) (hi : i ≤ R)
      (h : ∀ j < i, reply (Q j I) I=reply (Q j K) K) :
      Q i I=Q i K ∧ ∀ j < i, sameOn (Q j I) I K := by
    have eq (a : ℕ) : a  ≤  i → Q a I=Q a K := by
      induction a using Nat.strong_induction_on with
      | ind a ih =>
        intro ha
        apply consistent a (ha.trans hi) I K hI hK
        intro j hj
        have e := h j (hj.trans_le ha)
        rw [← ih j hj (hj.le.trans ha)] at e
        exact reply_sameOn e
    refine ⟨eq i (le_refl _),fun j hj => ?_⟩
    have e := h j hj
    rw [← eq j hj.le] at e
    exact reply_sameOn e
  have honest (I : Filling m n) (y : ℕ → List Bool) (hI : ideal I) (hY : fits R P I y) (i : ℕ) :
      i < R → P (history y i)=Q i I ∧ y i=reply (Q i I) I := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      have histI : history y i=history (fun j => reply (Q j I) I) i :=
        history_ext (fun j hj => (ih j hj (hj.trans hi)).2)
      have hG : good (history y i) I := by
        dsimp [good]
        rw [history_length]
        exact ⟨hI,histI⟩
      let K := pick (history y i)
      obtain ⟨hK,histK⟩ := good_pick ⟨I,hG⟩
      rw [history_length] at histK
      have h := (cohere hI hK i hi.le (fun j hj => history_at hj (histI.symm.trans histK))).1
      have H : P (history y i)=Q i I := by
        change Q (history y i).length K=_
        rw [history_length,← h]
      exact ⟨H,(hY ⟨i,hi⟩).trans (congrArg (fun Q => reply Q I) H)⟩
  refine ⟨P,?_ ,?_⟩
  · intro I y hI hy i
    rw [(honest I y hI hy i i.isLt).1]
    exact bound i I hI
  · intro I K y hi hk hY hY'
    have h (j : ℕ) (hj : j < R) : reply (Q j I) I = reply (Q j K) K :=
      ((honest I y hi hY j hj).2).symm.trans ((honest K y hk hY' j hj).2)
    exact unique I K hi hk (cohere hi hk R le_rfl h).2

lemma weight_equality (m E j : ℕ) :
    m^(2^(j+1)-1)*E^(2^(j+1)) = m^(2^j-1)*(m*E^2)^(2^j) := by
  rw [mul_pow,← pow_mul,← mul_assoc,← pow_add]
  have hp : 0 < (2:ℕ)^j := by positivity
  have he : (2:ℕ)^j-1+2^j=2^(j+1)-1 := by rw [pow_succ]; omega
  rw [he,show 2*2^j=2^(j+1) by rw [pow_succ,mul_comm]]

lemma weighted_recurrence {m : ℕ} (D A : ℕ → ℕ) (hD : Monotone D) (h₀ : D 0=1)
    (hA : ∀ i, A i*D i  ≤  m*(D (i+1))^2)
    (s : Fin k → ℕ) (hs : StrictMono s) (t : ℕ) (ht : ∀ j, s j < t) :
    (∏ j : Fin k, (A (s j))^(2^j.val))  ≤  m^(2^k-1)*(D t)^(2^k) := by
  induction k generalizing t with
  | zero =>
    simp only [Finset.univ_eq_empty,prod_empty,pow_zero,Nat.reduceSub,one_mul,pow_one]
    exact h₀ ▸ hD (Nat.zero_le t)
  | succ k ih =>
    let r := s (Fin.last k)
    have hlast : r < t := ht _
    have hpre (i : Fin k) : s i.castSucc < r := hs (Fin.castSucc_lt_last i)
    have e := ih (fun i => s i.castSucc) (hs.comp Fin.strictMono_castSucc) r hpre
    rw [Fin.prod_univ_castSucc]
    calc
      _  ≤  (m^(2^k-1)*(D r)^(2^k))*(A r)^(2^k) := Nat.mul_le_mul_right _ e
      _ = m^(2^k-1)*(A r*D r)^(2^k) := by rw [mul_pow]; ring
      _  ≤  m^(2^k-1)*(m*(D (r+1))^2)^(2^k) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hA r) _)
      _ = m^(2^(k+1)-1)*(D (r+1))^(2^(k+1)) := (weight_equality m _ k).symm
      _  ≤  _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hD hlast) _)

lemma all_small {A : Fin R → ℕ} (hm : 0 < m) (hn : 0 < n)
    (hT : test m n R A) : ∃ i : Fin R, m  ≤  A i := by
  classical
  obtain ⟨k,s,hk,_,h⟩ := hT
  by_contra! hh
  by_cases hz : ∃ j : Fin k, A (s j)=0
  · obtain ⟨j,hz⟩ := hz
    have hp : (∏ i : Fin k, (A (s i))^(2^i.val))=0 :=
      prod_eq_zero (mem_univ j) (by rw [hz,zero_pow (by positivity)])
    rw [hp] at h
    have : 0 < m^(2^k-1)*n^(2^k) := by positivity
    omega
  have hlt : (∏ j : Fin k, (A (s j))^(2^j.val)) < ∏ j : Fin k, m^(2^j.val) := by
    apply prod_lt_prod_of_nonempty₀
    · exact fun j _ => Nat.pow_pos (Nat.pos_of_ne_zero (fun h => hz ⟨j,h⟩))
    · intro j _
      exact Nat.pow_lt_pow_left (hh _) (by positivity)
    · exact ⟨⟨0,hk⟩,mem_univ _⟩
  have powers (k : ℕ) : (∑ j : Fin k, (2:ℕ)^j.val)=2^k-1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc,ih,Fin.val_last,pow_succ]
      have h := Nat.one_le_pow k 2 (by decide)
      omega
  rw [prod_pow_eq_pow_sum,powers] at hlt
  have pos : 1  ≤  n^(2^k) := Nat.one_le_pow _ _ hn
  exact (not_le_of_gt hlt) ((Nat.le_mul_of_pos_right _ pos).trans h)


def point (hn : 0 < n) (a : Fin m) (x y : ℕ) : Site m n :=
  (a,if h : x < n then ⟨x,h⟩ else ⟨0,hn⟩,if h : y < n then ⟨y,h⟩ else ⟨0,hn⟩)

def virtual (hn : 0 < n) (I : Filling m n) (a : Fin m) (x y : ℕ) : Prop :=
  x < n ∧ y < n ∧ point hn a x y ∈ I

lemma virtual_down (hn : 0 < n) {I : Filling m n} (hI : ideal I) {a : Fin m}
    {x y u v : ℕ} (hu : u  ≤  x) (hv : v  ≤  y) (h : virtual hn I a x y) :
    virtual hn I a u v := by
  obtain ⟨hx,hy,hp⟩ := h
  have hU := hu.trans_lt hx
  have hV := hv.trans_lt hy
  refine ⟨hU,hV,?_⟩
  simp only [point,dif_pos hx,dif_pos hy] at hp
  simp only [point,dif_pos hU,dif_pos hV]
  exact hI a ⟨x,hx⟩ ⟨y,hy⟩ ⟨u,hU⟩ ⟨v,hV⟩ hu hv hp

lemma virtual_test (hn : 0 < n) (I K : Filling m n) (a : Fin m) (x y : ℕ)
    (h : point hn a x y∈I ↔ point hn a x y∈K) :
    virtual hn I a x y ↔ virtual hn K a x y := by simp only [virtual,h]

def upper (w j : ℕ) : ℕ := (j+1)*w-1

lemma upper_mono (w : ℕ) : Monotone (upper w) := by
  intro a b h
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right h _)) _

def unknown (hn : 0 < n) (I : Filling m n) (w : ℕ) (a : Fin m) (i j : ℕ) :=
  ¬ virtual hn I a (upper w i) (upper w j) ∧
    (i=0 ∨ j=0 ∨ virtual hn I a (upper w (i-1)) (upper w (j-1)))

abbrev Chart (m d : ℕ) := Fin m × Fin d × Fin d

noncomputable def uncertain (hn : 0 < n) (I : Filling m n) (d w : ℕ) : Finset (Chart m d) := by
  classical
  exact univ.filter (fun p : Chart m d => unknown hn I w p.1 p.2.1.val p.2.2.val)

lemma uncertain_mem (hn : 0 < n) (I : Filling m n) (d w : ℕ) (p : Chart m d) :
    p∈uncertain hn I d w ↔ unknown hn I w p.1 p.2.1.val p.2.2.val := by
  simp only [uncertain,mem_filter,mem_univ,true_and]

lemma diagonal_unique (hn : 0 < n) {I : Filling m n} (hI : ideal I) (w : ℕ) (a : Fin m)
    {i j i' j' : ℕ} {d : ℕ} (hj : j < d) (hj' : j' < d)
    (h₁ : unknown hn I w a i j) (h₂ : unknown hn I w a i' j')
    (h : i+(d-1-j)=i'+(d-1-j')) : i=i' ∧ j=j' := by
  have cannot {i j i' j' : ℕ}
      (hi : i < i') (hj : j < j')
      (h₁ : unknown hn I w a i j) (h₂ : unknown hn I w a i' j') : False := by
    have hp : virtual hn I a (upper w (i'-1)) (upper w (j'-1)) :=
      (h₂.2.resolve_left (by omega)).resolve_left (by omega)
    exact h₁.1 (virtual_down hn hI (upper_mono w (by omega)) (upper_mono w (by omega)) hp)
  rcases lt_trichotomy i i' with he|he|he
  · exact (cannot he (by omega) h₁ h₂).elim
  · exact ⟨he,by omega⟩
  · exact (cannot he (by omega) h₂ h₁).elim

lemma uncertain_card (hn : 0 < n) {I : Filling m n} (hI : ideal I) (d w : ℕ) :
    (uncertain hn I d w).card  ≤  2*m*d := by
  classical
  let q (p : Chart m d) : Fin m × Fin (2*d) :=
    (p.1,⟨p.2.1.val+(d-1-p.2.2.val),by have := p.2.1.isLt; omega⟩)
  have inj : Set.InjOn q (↑(uncertain hn I d w) : Set (Chart m d)) := by
    intro x hx y hy eq
    have he₁ : x.1=y.1 := congrArg (fun t : Fin m × Fin (2*d) => t.1) eq
    have he₂ := congrArg (fun z : Fin m × Fin (2*d) => z.2.val) eq
    change x.2.1.val+(d-1-x.2.2.val)=y.2.1.val+(d-1-y.2.2.val) at he₂
    have hx := (uncertain_mem hn I d w x).mp hx
    have hy := (uncertain_mem hn I d w y).mp hy
    obtain ⟨hi,hj⟩ := diagonal_unique hn hI w x.1 x.2.2.isLt y.2.2.isLt hx (he₁.symm ▸ hy) he₂
    exact Prod.ext he₁ (Prod.ext (Fin.ext hi) (Fin.ext hj))
  have h := card_le_card_of_injOn q (t := (univ : Finset (Fin m × Fin (2*d))))
    (fun _ _ => mem_univ _) inj
  simpa only [card_univ,Fintype.card_prod,Fintype.card_fin,Nat.mul_comm 2 m,Nat.mul_assoc] using h

def gridAgree (hn : 0 < n) (I K : Filling m n) (d w : ℕ) :=
  ∀ (a : Fin m) (i j : Fin d),
    virtual hn I a (upper w i.val) (upper w j.val) ↔ virtual hn K a (upper w i.val) (upper w j.val)

lemma unknown_congr (hn : 0 < n) {I K : Filling m n} {d w : ℕ} (h : gridAgree hn I K d w)
    (a : Fin m) (i j : Fin d) :
    unknown hn I w a i.val j.val ↔ unknown hn K w a i.val j.val := by
  have prev := h a ⟨i.val-1,(Nat.sub_le _ _).trans_lt i.isLt⟩
    ⟨j.val-1,(Nat.sub_le _ _).trans_lt j.isLt⟩
  simp only [unknown,h a i j,show
    virtual hn I a (upper w (i.val-1)) (upper w (j.val-1)) ↔
    virtual hn K a (upper w (i.val-1)) (upper w (j.val-1)) from prev]

noncomputable def allRequests (hn : 0 < n) (m d w : ℕ) : List (Site m n) :=
  ((univ : Finset (Chart m d)).toList).map
    (fun e => point hn e.1 (upper w e.2.1.val) (upper w e.2.2.val))

noncomputable def refineRequests (hn : 0 < n) (I : Filling m n) (d f w : ℕ) :
    List (Site m n) :=
  (((uncertain hn I d (f*w)) ×ˢ (univ : Finset (Fin f × Fin f))).toList).map
    (fun e => point hn e.1.1 (upper w (e.1.2.1.val*f+e.2.1.val)) (upper w (e.1.2.2.val*f+e.2.2.val)))

lemma all_length (hn : 0 < n) (m d w : ℕ) :
    (allRequests hn m d w).length=m*d^2 := by
  simp [allRequests,Fintype.card_prod,pow_two,mul_assoc]

lemma refine_length (hn : 0 < n) {I : Filling m n} (hI : ideal I) (d f w : ℕ) :
    (refineRequests hn I d f w).length  ≤  (2*m*d)*f^2 := by
  simpa only [refineRequests,List.length_map,length_toList,card_product,card_univ,
    Fintype.card_prod,Fintype.card_fin,pow_two] using
    Nat.mul_le_mul_right (f*f) (uncertain_card hn hI d (f*w))

lemma refine_congr (hn : 0 < n) {I K : Filling m n} {d f w : ℕ}
    (h : gridAgree hn I K d (f*w)) : refineRequests hn I d f w=refineRequests hn K d f w := by
  unfold refineRequests
  have he : uncertain hn I d (f*w)=uncertain hn K d (f*w) := by
    ext p
    simp only [uncertain_mem]
    exact unknown_congr hn h p.1 p.2.1 p.2.2
  rw [he]

lemma all_learn (hn : 0 < n) {I K : Filling m n} {d w : ℕ} (h : sameOn (allRequests hn m d w) I K) :
    gridAgree hn I K d w := by
  intro a i j
  apply virtual_test
  apply h
  apply List.mem_map.mpr
  exact ⟨(a,i,j),by simp,rfl⟩

lemma child_within (w f i u : ℕ) (hw : 0 < w) (hu : u < f) :
    i*(f*w)  ≤  upper w (i*f+u) ∧ upper w (i*f+u)  ≤  upper (f*w) i := by
  unfold upper
  constructor
  · have hh := Nat.mul_lt_mul_of_pos_right (show i*f < i*f+u+1 by omega) hw
    rw [Nat.mul_assoc] at hh
    omega
  · have hh := Nat.mul_le_mul_right w (show i*f+u+1  ≤  (i+1)*f by rw [Nat.add_mul,one_mul]; omega)
    rw [Nat.mul_assoc] at hh
    omega

lemma lower_before {i w : ℕ} (hi : i ≠ 0) : upper w (i-1)  ≤  i*w := by
  unfold upper
  rw [Nat.sub_add_cancel (show 1  ≤  i by omega)]
  exact Nat.sub_le _ _

lemma refine_learn (hn : 0 < n) {I K : Filling m n} {d f w : ℕ} (hw : 0 < w)
    (hI : ideal I) (hK : ideal K) (hg : gridAgree hn I K d (f*w))
    (h : sameOn (refineRequests hn I d f w) I K) : gridAgree hn I K (d*f) w := by
  intro a c e
  have parts (x : Fin (d*f)) : ∃ i : Fin d, ∃ j : Fin f, x.val=i.val*f+j.val := by
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective x
    refine ⟨i,j,?_⟩
    change j.val+f*i.val=i.val*f+j.val
    ring
  obtain ⟨i,u,hi⟩ := parts c
  obtain ⟨j,v,hj⟩ := parts e
  rw [hi,hj]
  by_cases hUn : unknown hn I (f*w) a i.val j.val
  · apply virtual_test hn I K a _ _
    apply h
    apply List.mem_map.mpr
    refine ⟨((a,i,j),(u,v)),?_ ,rfl⟩
    simpa only [refineRequests,mem_toList,mem_product,mem_univ,and_true,uncertain_mem] using hUn
  · have wi := child_within w f i.val u.val hw u.isLt
    have wj := child_within w f j.val v.val hw v.isLt
    by_cases ht : virtual hn I a (upper (f*w) i.val) (upper (f*w) j.val)
    · exact iff_of_true (virtual_down hn hI wi.2 wj.2 ht) (virtual_down hn hK wi.2 wj.2 ((hg a i j).mp ht))
    · have hprev : ¬ (i.val=0 ∨ j.val=0 ∨ virtual hn I a
          (upper (f*w) (i.val-1)) (upper (f*w) (j.val-1))) := fun t => hUn ⟨ht,t⟩
      push_neg at hprev
      obtain ⟨hi₀,hj₀,hP⟩ := hprev
      have ha := (lower_before (w := f*w) hi₀).trans wi.1
      have hb := (lower_before (w := f*w) hj₀).trans wj.1
      have prevEq := hg a ⟨i.val-1,(Nat.sub_le _ _).trans_lt i.isLt⟩
        ⟨j.val-1,(Nat.sub_le _ _).trans_lt j.isLt⟩
      exact iff_of_false (fun ht => hP (virtual_down hn hI ha hb ht))
        (fun ht => hP (prevEq.mpr (virtual_down hn hK ha hb ht)))

lemma grid_finishes (hn : 0 < n) {I K : Filling m n} {d : ℕ} (h : n  ≤  d)
    (hg : gridAgree hn I K d 1) : I=K := by
  ext ⟨a,x,y⟩
  have hh := hg a ⟨x.val,x.isLt.trans_le h⟩ ⟨y.val,y.isLt.trans_le h⟩
  simpa [virtual,upper,point,x.isLt,y.isLt] using hh

lemma enough_power (b : ℕ) : ∃ e, b  ≤  (2:ℕ)^e :=
  ⟨b,(Nat.lt_two_pow_self : b < 2^b).le⟩

noncomputable def cap (n : ℕ) : ℕ := Nat.find (enough_power n)

lemma cap_spec (n : ℕ) : n  ≤  (2:ℕ)^(cap n) := Nat.find_spec (enough_power n)

lemma cap_min {n e : ℕ} (h : n  ≤  (2:ℕ)^e) : cap n  ≤  e := Nat.find_min' (enough_power n) h

lemma exp_feasible {m : ℕ} (hm : 0 < m) (A d : ℕ) : ∃ e, d  ≤  e ∧ A*2^d  ≤  m*(2^e)^2 := by
  obtain ⟨b,hb⟩ := enough_power (A*2^d)
  let e := max d b
  have hp : A*2^d  ≤  2^e := hb.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have h : 2^e  ≤  m*((2:ℕ)^e)^2 := by
    have le := Nat.mul_le_mul (show 1  ≤  m*(2:ℕ)^e from Nat.mul_pos hm (by positivity)) (le_refl ((2:ℕ)^e))
    simpa only [one_mul,pow_two,mul_assoc] using le
  exact ⟨e,le_max_left _ _,hp.trans h⟩

noncomputable def rise {m : ℕ} (hm : 0 < m) (A d : ℕ) : ℕ := Nat.find (exp_feasible hm A d)

lemma rise_spec {m : ℕ} (hm : 0 < m) (A d : ℕ) :
    d  ≤  rise hm A d ∧ A*(2:ℕ)^d  ≤  m*((2:ℕ)^(rise hm A d))^2 :=
  Nat.find_spec (exp_feasible hm A d)

lemma rise_small {m A d : ℕ} (hm : 0 < m) (h : A  ≤  m*(2:ℕ)^d) :
    rise hm A d=d := by
  refine le_antisymm (Nat.find_min' (exp_feasible hm A d) ⟨le_rfl,?_⟩) (rise_spec hm A d).1
  simpa only [pow_two,mul_assoc] using Nat.mul_le_mul_right ((2:ℕ)^d) h

lemma rise_bound {m A d : ℕ} (hm : 0 < m) (h : d < rise hm A d) :
    m*((2:ℕ)^(rise hm A d))^2  ≤  4*A*(2:ℕ)^d := by
  let e := rise hm A d
  have hgt : m*((2:ℕ)^(e-1))^2 < A*(2:ℕ)^d := by
    by_contra! hh
    exact Nat.find_min (exp_feasible hm A d) (show e-1 < e by omega) ⟨by omega,hh⟩
  have eq : (2:ℕ)^e=2*2^(e-1) := by
    conv_lhs => rw [show e=e-1+1 by omega,pow_succ,mul_comm]
  rw [eq]
  calc
    _ = 4*(m*((2:ℕ)^(e-1))^2) := by ring
    _  ≤  4*(A*(2:ℕ)^d) := Nat.mul_le_mul_left _ hgt.le
    _ = _ := by ring

noncomputable def exponent {m : ℕ} (hm : 0 < m) (A : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => rise hm (A i) (exponent hm A i)

lemma exponent_mono {m : ℕ} (hm : 0 < m) (A : ℕ → ℕ) : Monotone (exponent hm A) :=
  monotone_nat_of_le_succ (fun i => (rise_spec hm (A i) _).1)

def ready (m : ℕ) (A : ℕ → ℕ) (i : ℕ) : Prop := ∃ j < i, m  ≤  A j

lemma no_ready_exp {m : ℕ} (hm : 0 < m) (A : ℕ → ℕ) (i : ℕ)
    (h : ¬ready m A i) : exponent hm A i=0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hp : exponent hm A i=0 := ih (fun ⟨j,hj,ha⟩ => h ⟨j,by omega,ha⟩)
    have ha : A i  ≤  m := by by_contra! hh; exact h ⟨i,by omega,hh.le⟩
    rw [exponent,hp,rise_small hm (by simpa using ha)]

noncomputable def eclip {m : ℕ} (hm : 0 < m) (n : ℕ) (A : ℕ → ℕ) (i : ℕ) :=
  min (cap n) (exponent hm A i)

noncomputable def dim {m : ℕ} (hm : 0 < m) (n : ℕ) (A : ℕ → ℕ) (i : ℕ) :=
  (2:ℕ)^(eclip hm n A i)

noncomputable def side {m : ℕ} (hm : 0 < m) (n : ℕ) (A : ℕ → ℕ) (i : ℕ) :=
  (2:ℕ)^(cap n-eclip hm n A i)

noncomputable def factor {m : ℕ} (hm : 0 < m) (n : ℕ) (A : ℕ → ℕ) (i : ℕ) :=
  (2:ℕ)^(eclip hm n A (i+1)-eclip hm n A i)

lemma eclip_incr {m : ℕ} (hm : 0 < m) (n : ℕ) (A : ℕ → ℕ) (i : ℕ) :
    eclip hm n A i  ≤  eclip hm n A (i+1) :=
  min_le_min_left _ ((exponent_mono hm A) (Nat.le_succ i))

lemma dim_factor {m : ℕ} (hm : 0 < m) (n : ℕ) (A : ℕ → ℕ) (i : ℕ) :
    dim hm n A (i+1)=dim hm n A i*factor hm n A i := by
  unfold dim factor
  rw [← pow_add,Nat.add_sub_of_le (eclip_incr hm n A i)]

lemma side_factor {m : ℕ} (hm : 0 < m) (n : ℕ) (A : ℕ → ℕ) (i : ℕ) :
    side hm n A i=factor hm n A i*side hm n A (i+1) := by
  unfold side factor
  rw [← pow_add]
  congr 1
  have hb : eclip hm n A (i+1)  ≤  cap n := min_le_left _ _
  have he := eclip_incr hm n A i
  omega

lemma growth_cost {m : ℕ} (hm : 0 < m) (n : ℕ) (A : ℕ → ℕ) (i : ℕ)
    (h : eclip hm n A i < eclip hm n A (i+1)) :
    m*(dim hm n A (i+1))^2  ≤  4*A i*dim hm n A i := by
  have hcap : eclip hm n A (i+1)  ≤  cap n := min_le_left _ _
  have h' : exponent hm A i < cap n := by
    by_contra! h'
    have hh : eclip hm n A i=cap n := min_eq_left h'
    omega
  have hEq : eclip hm n A i=exponent hm A i := min_eq_right h'.le
  have hLe : eclip hm n A (i+1)  ≤  exponent hm A (i+1) := min_le_right _ _
  have hGrow : exponent hm A i < rise hm (A i) (exponent hm A i) := by
    have h' := h.trans_le hLe
    rw [hEq] at h'
    exact h'
  have hb := rise_bound hm hGrow
  unfold dim
  rw [hEq]
  exact (Nat.mul_le_mul_left m (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hLe) 2)).trans hb

noncomputable def scheduleQueries {m : ℕ} (hm : 0 < m) (hn : 0 < n) (A : ℕ → ℕ)
    (i : ℕ) (I : Filling m n) : List (Site m n) := by
  classical
  exact if ready m A i then
    if eclip hm n A i < eclip hm n A (i+1) then
      refineRequests hn I (dim hm n A i) (factor hm n A i) (side hm n A (i+1))
    else []
  else if m  ≤  A i then allRequests hn m (dim hm n A (i+1)) (side hm n A (i+1)) else []

lemma schedule_cost {m : ℕ} (hm : 0 < m) (hn : 0 < n) (A : ℕ → ℕ) (i : ℕ)
    {I : Filling m n} (hI : ideal I) :
    (scheduleQueries hm hn A i I).length  ≤  8*A i := by
  classical
  let D := dim hm n A i
  let E := dim hm n A (i+1)
  let F := factor hm n A i
  let L := side hm n A (i+1)
  have hD : 0 < D := Nat.pow_pos (by decide)
  by_cases hRead : ready m A i
  · by_cases hGrow : eclip hm n A i < eclip hm n A (i+1)
    · have ht : (scheduleQueries hm hn A i I).length  ≤  (2*m*D)*F^2 := by
        unfold scheduleQueries
        rw [if_pos hRead,if_pos hGrow]
        exact refine_length hn hI D F L
      refine ht.trans (Nat.le_of_mul_le_mul_left (c := D) ?_ hD)
      calc
        D*((2*m*D)*F^2) = 2*(m*E^2) := by rw [show E=D*F from dim_factor hm n A i]; ring
        _  ≤  2*(4*A i*D) := Nat.mul_le_mul_left _ (growth_cost hm n A i hGrow)
        _ = _ := by ring
    · simp [scheduleQueries,hRead,hGrow]
  · by_cases hA : m  ≤  A i
    · have hClip : eclip hm n A i=0 := by simp [eclip,no_ready_exp hm A i hRead]
      have hDone : (scheduleQueries hm hn A i I).length=m*E^2 := by
        unfold scheduleQueries
        rw [if_neg hRead,if_pos hA]
        exact all_length hn m E L
      rw [hDone]
      by_cases hGrow : eclip hm n A i < eclip hm n A (i+1)
      · have hcost := growth_cost hm n A i hGrow
        have eh : dim hm n A i=1 := by simp [dim,hClip]
        rw [eh,mul_one] at hcost
        change m*E^2  ≤  4*A i at hcost
        omega
      · have hp : eclip hm n A (i+1)=0 := by omega
        have e : E=1 := by simp [E,dim,hp]
        rw [e]
        simpa using hA.trans (show A i  ≤  8*A i by omega)
    · simp [scheduleQueries,hRead,hA]

lemma maintain_grid {m : ℕ} (hm : 0 < m) (hn : 0 < n) (A : ℕ → ℕ)
    {I K : Filling m n} (hI : ideal I) (hK : ideal K) (i : ℕ) :
    (∀ j < i, sameOn (scheduleQueries hm hn A j I) I K) → ready m A i →
    gridAgree hn I K (dim hm n A i) (side hm n A i) := by
  classical
  induction i with
  | zero =>
    exact fun _ ⟨j,hj,_⟩ => (Nat.not_lt_zero _ hj).elim
  | succ i ih =>
    intro ht hr
    have h := ht i (by omega)
    by_cases hRead : ready m A i
    · have ho := ih (fun j hj => ht j (by omega)) hRead
      by_cases hGrow : eclip hm n A i < eclip hm n A (i+1)
      · rw [scheduleQueries,if_pos hRead,if_pos hGrow] at h
        rw [side_factor hm n A i] at ho
        rw [dim_factor hm n A i]
        exact refine_learn hn (Nat.pow_pos (by decide)) hI hK ho h
      · have eq := le_antisymm (eclip_incr hm n A i) (by omega : eclip hm n A (i+1)  ≤  eclip hm n A i)
        simpa only [dim,side,← eq] using ho
    · have hA : m  ≤  A i := by
        obtain ⟨j,hj,ha⟩ := hr
        by_cases e : j=i
        · simpa [e] using ha
        · exact (hRead ⟨j,by omega,ha⟩).elim
      rw [scheduleQueries,if_neg hRead,if_pos hA] at h
      exact all_learn hn h

lemma schedule_consistent {m : ℕ} (hm : 0 < m) (hn : 0 < n) (A : ℕ → ℕ)
    {I K : Filling m n} (hI : ideal I) (hK : ideal K) (i : ℕ)
    (ht : ∀ j < i, sameOn (scheduleQueries hm hn A j I) I K) :
    scheduleQueries hm hn A i I=scheduleQueries hm hn A i K := by
  classical
  by_cases hr : ready m A i
  · by_cases hg : eclip hm n A i < eclip hm n A (i+1)
    · simp only [scheduleQueries,if_pos hr,if_pos hg]
      apply refine_congr hn
      rw [← side_factor hm n A i]
      exact maintain_grid hm hn A hI hK i ht hr
    · simp [scheduleQueries,hr,hg]
  · simp [scheduleQueries,hr]

lemma test_enough {m n R : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Fin R → ℕ) (H : test m n R A) :
    works m n R (fun i => 8*A i) := by
  classical
  let C (i : ℕ) := if hi : i < R then A ⟨i,hi⟩ else 0
  have C_val (i : Fin R) : C i.val=A i := by simp [C,i.isLt]
  let D (i : ℕ) := (2:ℕ)^(exponent hm C i)
  have hmD : Monotone D := fun _ _ h => Nat.pow_le_pow_right (by decide) ((exponent_mono hm C) h)
  have hD₀ : D 0=1 := rfl
  obtain ⟨k,s,hk,hs,hTest⟩ := H
  have Hprod := weighted_recurrence D C hmD hD₀ (fun i => (rise_spec hm (C i) _).2)
    (fun j => (s j).val) (fun _ _ h => hs h) R (fun j => (s j).isLt)
  simp only [C_val] at Hprod
  have hp : n^(2^k)  ≤  (D R)^(2^k) := Nat.le_of_mul_le_mul_left (hTest.trans Hprod) (Nat.pow_pos hm)
  have hf : n  ≤  D R := by
    by_contra! hh
    exact (not_le_of_gt (Nat.pow_lt_pow_left hh (by positivity))) hp
  have eq : eclip hm n C R=cap n := min_eq_left (cap_min hf)
  have hr : ready m C R := by
    obtain ⟨i,hi⟩ := all_small hm hn (show test m n R A from ⟨k,s,hk,hs,hTest⟩)
    exact ⟨i.val,i.isLt,(C_val i).symm ▸ hi⟩
  apply rule_from_queries (scheduleQueries hm hn C)
  · intro i I hI
    exact (schedule_cost hm hn C i.val hI).trans_eq (by rw [C_val])
  · exact fun i _ I K hI hK ht => schedule_consistent hm hn C hI hK i ht
  · intro I K hI hK hh
    have h := maintain_grid hm hn C hI hK R hh hr
    rw [show side hm n C R=1 by simp [side,eq]] at h
    exact grid_finishes hn (show n  ≤  dim hm n C R by simp only [dim,eq]; exact cap_spec _) h


def pre (p q : Site m n) : Prop := p.1=q.1 ∧ p.2.1 ≤ q.2.1 ∧ p.2.2 ≤ q.2.2

lemma pre_refl (p : Site m n) : pre p p := ⟨rfl,le_rfl,le_rfl⟩

lemma pre_trans {a b c : Site m n} (h₁ : pre a b) (h₂ : pre b c) : pre a c :=
  ⟨h₁.1.trans h₂.1,h₁.2.1.trans h₂.2.1,h₁.2.2.trans h₂.2.2⟩

lemma ideal_down {I : Filling m n} (hI : ideal I) {p q : Site m n} (h : pre p q) (hq : q∈I) :
    p∈I := by
  obtain ⟨a,x,y⟩ := p
  obtain ⟨b,u,v⟩ := q
  obtain ⟨(e : a=b),hu,hv⟩ := h
  subst b
  exact hI a u v x y hu hv hq

lemma down_ideal {I : Filling m n} (h : ∀ p q, pre p q → q∈I → p∈I) : ideal I :=
  fun a x y u v hu hv hs => h (a,u,v) (a,x,y) ⟨rfl,hu,hv⟩ hs

def inBox (L : ℕ) (b p : Site m n) : Prop :=
  p.1=b.1 ∧ b.2.1.val ≤ p.2.1.val ∧ p.2.1.val < b.2.1.val+L ∧
    b.2.2.val ≤ p.2.2.val ∧ p.2.2.val < b.2.2.val+L

lemma inBox_center (L : ℕ) (b : Site m n) (h : 0 < L) : inBox L b b := by
  unfold inBox
  exact ⟨rfl,le_rfl,by omega,le_rfl,by omega⟩

lemma box_convex {L : ℕ} {b u v w : Site m n} (hu : inBox L b u) (hw : inBox L b w)
    (hl : pre u v) (hr : pre v w) : inBox L b v := by
  exact ⟨hl.1.symm.trans hu.1,hu.2.1.trans hl.2.1,lt_of_le_of_lt hr.2.1 hw.2.2.1,
    hu.2.2.2.1.trans hl.2.2,lt_of_le_of_lt hr.2.2 hw.2.2.2.2⟩

structure Boxes (m n L : ℕ) where
  nodes : Finset (Site m n)
  bounded : ∀ b ∈ nodes, b.2.1.val+L ≤ n ∧ b.2.2.val+L ≤ n
  apart : ∀ b ∈ nodes, ∀ c ∈ nodes, b ≠ c →
    ∀ p q, inBox L b p → inBox L c q → ¬ pre p q

namespace Boxes

noncomputable def cells (B : Boxes m n L) : Filling m n := by
  classical
  exact univ.filter (fun p => ∃ b ∈ B.nodes, inBox L b p)

lemma cell_mem (B : Boxes m n L) (p : Site m n) :
    p∈B.cells ↔ ∃ b ∈ B.nodes, inBox L b p := by
  simp only [cells,mem_filter,mem_univ,true_and]

lemma no_double (B : Boxes m n L) {b c p : Site m n} (hb : b∈B.nodes) (hc : c∈B.nodes)
    (hp : inBox L b p) (hq : inBox L c p) : b=c := by
  by_contra h
  exact B.apart b hb c hc h p p hp hq (pre_refl p)

def restrict (B : Boxes m n L) (S : Finset (Site m n)) (hS : S⊆B.nodes) : Boxes m n L where
  nodes := S
  bounded := fun b hb => B.bounded b (hS hb)
  apart := fun b hb c hc h p q hp hq => B.apart b (hS hb) c (hS hc) h p q hp hq

lemma restrict_inside (B : Boxes m n L) (S : Finset (Site m n)) (h : S⊆B.nodes) :
    (B.restrict S h).cells⊆B.cells := by
  intro p hp
  obtain ⟨b,hb,hp'⟩ := ((B.restrict S h).cell_mem p).mp hp
  exact (B.cell_mem p).mpr ⟨b,h hb,hp'⟩

end Boxes

noncomputable def belowSet (U : Filling m n) : Filling m n := by
  classical
  exact univ.filter (fun p => ∃ q ∈ U, pre p q)

lemma below_mem (U : Filling m n) (p : Site m n) : p∈belowSet U ↔ ∃ q∈U, pre p q := by
  simp only [belowSet,mem_filter,mem_univ,true_and]

lemma downset_ideal (U : Filling m n) : ideal (belowSet U) := by
  apply down_ideal
  intro p q hp hq
  obtain ⟨r,hr,h⟩ := (below_mem U q).1 hq
  exact (below_mem U p).2 ⟨r,hr,pre_trans hp h⟩

lemma union_ideal {U V : Filling m n} (hU : ideal U) (hV : ideal V) : ideal (U∪V) := by
  apply down_ideal
  intro p q hp hq
  exact mem_union.mp hq |>.elim
    (fun h => mem_union_left _ (ideal_down hU hp h)) (fun h => mem_union_right _ (ideal_down hV hp h))

lemma narrow {L : ℕ} (B : Boxes m n L) (U V : Filling m n) (hU : ideal U) (hV : ideal V)
    (hUV : U⊆V) (hb : B.cells⊆V\U) :
    ∃ U' V' : Filling m n, ideal U' ∧ ideal V' ∧ U⊆U' ∧ U'⊆V' ∧ V'⊆V ∧ V'\U'=B.cells := by
  classical
  let V' := U∪belowSet B.cells
  let U' := V'\B.cells
  have h'V : ideal V' := union_ideal hU (downset_ideal _)
  have hIn : B.cells⊆V' :=
    fun p hp => mem_union_right _ ((below_mem B.cells p).2 ⟨p,hp,pre_refl p⟩)
  have hInU : U⊆U' := fun p hp => mem_sdiff.2 ⟨mem_union_left _ hp,fun hm => (mem_sdiff.mp (hb hm)).2 hp⟩
  have h' : V'⊆V := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · exact hUV h
    · obtain ⟨q,hq,h⟩ := (below_mem _ _).mp h
      exact ideal_down hV h (mem_sdiff.mp (hb hq)).1
  refine ⟨U',V',down_ideal ?_,h'V,hInU,sdiff_subset,h',?_⟩
  · intro p q h hq
    have hQ := mem_sdiff.mp hq
    apply mem_sdiff.mpr
    refine ⟨ideal_down h'V h hQ.1,?_⟩
    intro hp
    rcases mem_union.mp hQ.1 with hZ|hZ
    · exact (mem_sdiff.mp (hb hp)).2 (ideal_down hU h hZ)
    · obtain ⟨u,hu,he⟩ := (below_mem _ _).mp hZ
      obtain ⟨x,hx,hp'⟩ := (B.cell_mem p).mp hp
      obtain ⟨y,hy,hu'⟩ := (B.cell_mem u).mp hu
      have eq : x=y := by
        by_contra hn
        exact B.apart x hx y hy hn p u hp' hu' (pre_trans h he)
      subst y
      exact hQ.2 ((B.cell_mem q).mpr ⟨x,hx,box_convex hp' hu' h he⟩)
  · ext p
    simp only [U',mem_sdiff]
    constructor
    · rintro ⟨h',hn⟩
      by_contra hh
      exact hn ⟨h',hh⟩
    · exact fun hp => ⟨hIn hp,fun hn => hn.2 hp⟩

def hit (Q : List (Site m n)) (L : ℕ) (b : Site m n) : Prop :=
  ∃ p ∈ Q, inBox L b p

lemma dirty_bound {α : Type} (J : Finset α) (loc : α → Site m n) (Q : List (Site m n))
    (L : ℕ)
    (h : ∀ a∈J, ∀ b∈J, ∀ p, inBox L (loc a) p → inBox L (loc b) p → a=b) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (J.filter (fun b => hit Q L (loc b))).card  ≤  Q.length := by
  classical
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let B := J.filter (fun b => hit Q L (loc b))
  have hex (b : B) : ∃ p : ↥Q.toFinset, inBox L (loc b.val) p.val := by
    obtain ⟨p,hp,hm⟩ := (mem_filter.mp b.property).2
    exact ⟨⟨p,List.mem_toFinset.mpr hp⟩,hm⟩
  choose f hf using hex
  have i : Function.Injective f := by
    intro a b eq
    exact Subtype.ext (h _ (mem_filter.mp a.property).1 _ (mem_filter.mp b.property).1 _
      (hf a) (eq.symm ▸ hf b))
  have hc := Fintype.card_le_of_injective f i
  rw [Fintype.card_coe,Fintype.card_coe] at hc
  exact hc.trans Q.toFinset_card_le

lemma skip_queries (B : Boxes m n L) (Q : List (Site m n)) :
    ∃ C : Boxes m n L, C.cells⊆B.cells ∧ (∀ p ∈ Q, p∉C.cells) ∧
      B.nodes.card  ≤  C.nodes.card+Q.length := by
  classical
  let C := B.nodes.filter (fun b => ¬ hit Q L b)
  have sub : C⊆B.nodes := filter_subset _ _
  let D := B.restrict C sub
  refine ⟨D,B.restrict_inside _ _,?_ ,?_⟩
  · intro p hp hm
    obtain ⟨b,hb,hpb⟩ := (D.cell_mem p).mp hm
    exact (mem_filter.mp hb).2 ⟨p,hp,hpb⟩
  · have h := dirty_bound B.nodes id Q L (fun a ha b hb p hp hq => B.no_double ha hb hp hq)
    change (B.nodes.filter (fun b => hit Q L b)).card  ≤  Q.length at h
    have hh := Finset.card_filter_add_card_filter_not (s := B.nodes) (p := fun b => hit Q L b)
    change (B.nodes.filter (fun b => hit Q L b)).card + C.card=B.nodes.card at hh
    change B.nodes.card  ≤  C.card+Q.length
    omega

def offset (f a u : ℕ) := f-1+a-u

lemma offset_bound {f a u : ℕ} (ha : a < f) (hu : u < f) :
    offset f a u < 2*f := by unfold offset; omega

lemma offset_cancel {f a u : ℕ} (hu : u < f) :
    offset f a u + u = f-1+a := by unfold offset; omega

lemma subcell_bounds {b l f t : ℕ} (ht : t < 2*f) :
    b+(t*l)+l  ≤  b+(2*f)*l := by
  have h := Nat.mul_le_mul_right l (Nat.succ_le_of_lt ht)
  rw [Nat.succ_mul] at h
  omega

def child {L : ℕ} (B : Boxes m n L) {f l : ℕ} (hL : L=2*f*l) (hl : 0 < l)
    (a : Fin f) (b : ↥B.nodes) (u : Fin f) : Site m n :=
  let loc := b.val
  let x := loc.2.1.val+u.val*l
  let y := loc.2.2.val+(offset f a.val u.val)*l
  (loc.1,⟨x,by
    have hB : loc.2.1.val+2*f*l  ≤  n := by
      calc
        _ = loc.2.1.val+L := congrArg (fun t => loc.2.1.val+t) hL.symm
        _  ≤  _ := (B.bounded b.val b.property).1
    have ht : u.val < 2*f := by have := u.isLt; omega
    have hh := subcell_bounds (b := loc.2.1.val) (l := l) ht
    dsimp only [x,loc] at hh ⊢
    dsimp only [loc] at hB
    omega⟩,⟨y,by
    have hB : loc.2.2.val+2*f*l  ≤  n := by
      calc
        _ = loc.2.2.val+L := congrArg (fun t => loc.2.2.val+t) hL.symm
        _  ≤  _ := (B.bounded b.val b.property).2
    have hh := subcell_bounds (b := loc.2.2.val) (l := l) (offset_bound a.isLt u.isLt)
    dsimp only [y,loc] at hh ⊢
    dsimp only [loc] at hB
    omega⟩)

lemma child_fit {L : ℕ} (B : Boxes m n L) {f l : ℕ} (hL : L=2*f*l) (hl : 0 < l)
    (a : Fin f) (b : ↥B.nodes) (u : Fin f) :
    (child B hL hl a b u).2.1.val+l ≤ b.val.2.1.val+L ∧
      (child B hL hl a b u).2.2.val+l ≤ b.val.2.2.val+L := by
  have hu : u.val < 2*f := by have := u.isLt; omega
  exact ⟨(subcell_bounds (b := b.val.2.1.val) hu).trans_eq
      (congrArg (fun t => b.val.2.1.val+t) hL.symm),
    (subcell_bounds (b := b.val.2.2.val) (offset_bound a.isLt u.isLt)).trans_eq
      (congrArg (fun t => b.val.2.2.val+t) hL.symm)⟩

lemma child_inside {L : ℕ} (B : Boxes m n L) {f l : ℕ} (hL : L=2*f*l) (hl : 0 < l)
    (a : Fin f) (b : ↥B.nodes) (u : Fin f) (p : Site m n) :
    inBox l (child B hL hl a b u) p → inBox L b.val p := by
  intro h
  obtain ⟨hX,hY⟩ := child_fit B hL hl a b u
  have eX : b.val.2.1.val ≤ (child B hL hl a b u).2.1.val := Nat.le_add_right _ _
  have eY : b.val.2.2.val ≤ (child B hL hl a b u).2.2.val := Nat.le_add_right _ _
  exact ⟨h.1,eX.trans h.2.1,h.2.2.1.trans_le hX,eY.trans h.2.2.2.1,h.2.2.2.2.trans_le hY⟩

lemma chunk_lt {b l a a' x y : ℕ} (h : a < a')
    (hx : x < b+a*l+l) (hy : b+a'*l ≤ y) : x < y := by
  have hh := Nat.mul_le_mul_right l (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at hh
  omega

lemma child_disjoint {L : ℕ} (B : Boxes m n L) {f l : ℕ} (hL : L=2*f*l) (hl : 0 < l)
    {a a' : Fin f} {b b' : ↥B.nodes} {u u' : Fin f} {p : Site m n}
    (h : inBox l (child B hL hl a b u) p) (h' : inBox l (child B hL hl a' b' u') p) :
    (a,b,u)=(a',b',u') := by
  have heB := B.no_double b.property b'.property (child_inside B hL hl a b u p h)
    (child_inside B hL hl a' b' u' p h')
  have he : b=b' := Subtype.ext heB
  subst b'
  have hu : u=u' := by
    apply Fin.ext
    rcases lt_trichotomy u.val u'.val with lt|eq|gt
    · exact (lt_irrefl _ (chunk_lt lt h.2.2.1 h'.2.1)).elim
    · exact eq
    · exact (lt_irrefl _ (chunk_lt gt h'.2.2.1 h.2.1)).elim
  subst u'
  have e : offset f a.val u.val=offset f a'.val u.val := by
    rcases lt_trichotomy (offset f a.val u.val) (offset f a'.val u.val) with lt|eq|gt
    · exact (lt_irrefl _ (chunk_lt lt h.2.2.2.2 h'.2.2.2.1)).elim
    · exact eq
    · exact (lt_irrefl _ (chunk_lt gt h'.2.2.2.2 h.2.2.2.1)).elim
  have ha : a=a' := by
    apply Fin.ext
    have h := offset_cancel (a := a.val) u.isLt
    have h' := offset_cancel (a := a'.val) u.isLt
    omega
  subst a'
  rfl

lemma child_incomparable {L : ℕ} (B : Boxes m n L) {f l : ℕ} (hL : L=2*f*l) (hl : 0 < l)
    (a : Fin f) {b b' : ↥B.nodes} {u u' : Fin f} (h : (b,u) ≠ (b',u'))
    {p q : Site m n} (hp : inBox l (child B hL hl a b u) p)
    (hq : inBox l (child B hL hl a b' u') q) :
    ¬ pre p q := by
  by_cases he : b=b'
  · subst b'
    have hu : u ≠ u' := fun h' => h (Prod.ext rfl h')
    intro H
    rcases lt_or_gt_of_ne (fun e => hu (Fin.ext e)) with lt|gt
    · have h1 := offset_cancel (a := a.val) u.isLt
      have h2 := offset_cancel (a := a.val) u'.isLt
      have ho : offset f a.val u'.val < offset f a.val u.val := by omega
      exact (not_lt_of_ge H.2.2) (chunk_lt ho hq.2.2.2.2 hp.2.2.2.1)
    · exact (not_lt_of_ge H.2.1) (chunk_lt gt hq.2.2.1 hp.2.1)
  · exact B.apart b.val b.property b'.val b'.property (fun e => he (Subtype.ext e)) p q
      (child_inside B hL hl a b u p hp) (child_inside B hL hl a b' u' q hq)

lemma refine_queries {L : ℕ} (B : Boxes m n L) (Q : List (Site m n)) {f l : ℕ}
    (hf : 0 < f) (hl : 0 < l) (hL : L=2*f*l) (hQ : 2*Q.length  ≤  B.nodes.card*f^2) :
    ∃ C : Boxes m n l, C.cells⊆B.cells ∧ (∀ p ∈ Q, p∉C.cells) ∧ B.nodes.card*f  ≤  2*C.nodes.card := by
  classical
  let K := ↥B.nodes × Fin f
  let loc (a : Fin f) (p : K) := child B hL hl a p.1 p.2
  let R : Finset (Fin f × K) := univ.filter (fun p => hit Q l (loc p.1 p.2))
  let dirty (a : Fin f) : Finset K := univ.filter (fun p => hit Q l (loc a p))
  have hd : R.card  ≤  Q.length := dirty_bound univ (fun p => loc p.1 p.2) Q l (fun a _ b _ _ h h' =>
    child_disjoint B hL hl h h')
  have sum_dirty : R.card=∑ a : Fin f, (dirty a).card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := (univ : Finset (Fin f))) (fun _ _ => mem_univ _)]
    apply sum_congr rfl
    intro a _
    let e : K ↪ Fin f×K := ⟨fun p => (a,p),fun u v h => congrArg Prod.snd h⟩
    have hEq : R.filter (fun b => b.1=a)=(dirty a).map e := by
      ext ⟨j,b⟩
      simp only [R,dirty,mem_filter,mem_univ,true_and,mem_map]
      constructor
      · rintro ⟨h,rfl⟩
        exact ⟨b,h,rfl⟩
      · rintro ⟨u,hu,he⟩
        obtain ⟨hj,hb⟩ := Prod.mk.inj he
        subst j b
        exact ⟨hu,rfl⟩
    rw [hEq,card_map]
  obtain ⟨a,ha⟩ : ∃ a : Fin f, 2*(dirty a).card  ≤  B.nodes.card*f := by
    by_contra! h
    have h' : f*(B.nodes.card*f) < 2*R.card := by
      calc
        _ = ∑ _j : Fin f, (B.nodes.card*f) := by simp [nsmul_eq_mul]
        _ < ∑ j : Fin f, 2*(dirty j).card := sum_lt_sum (fun a _ => (h a).le)
          ⟨⟨0,hf⟩,mem_univ _,h _⟩
        _ = _ := by rw [← mul_sum,← sum_dirty]
    have b : 2*R.card  ≤  B.nodes.card*f^2 := (Nat.mul_le_mul_left 2 hd).trans hQ
    have he : f*(B.nodes.card*f)=B.nodes.card*f^2 := by ring
    omega
  let safe : Finset K := univ.filter (fun p => ¬ hit Q l (loc a p))
  have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset K)) (p := fun p => hit Q l (loc a p))
  change (dirty a).card+safe.card=(univ : Finset K).card at hsum
  rw [card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] at hsum
  have hc : B.nodes.card*f  ≤  2*safe.card := by omega
  let C : Boxes m n l := {
    nodes := safe.image (loc a)
    bounded := by
      intro b hb
      obtain ⟨⟨p,u⟩,_,rfl⟩ := mem_image.mp hb
      have hh := child_fit B hL hl a p u
      exact ⟨hh.1.trans (B.bounded _ p.property).1,hh.2.trans (B.bounded _ p.property).2⟩
    apart := by
      intro b hb c hc hne p q hp hq
      obtain ⟨⟨s,t⟩,_,rfl⟩ := mem_image.mp hb
      obtain ⟨⟨u,v⟩,_,rfl⟩ := mem_image.mp hc
      exact child_incomparable B hL hl a (fun he => hne (congrArg (loc a) he)) hp hq }
  have eq : C.nodes.card=safe.card := by
    change (safe.image (loc a)).card=safe.card
    apply card_image_of_injOn
    rintro ⟨p,u⟩ _ ⟨q,v⟩ _ he
    let b := loc a (p,u)
    have hB : inBox l (loc a (p,u)) b := inBox_center _ _ hl
    have hC : inBox l (loc a (q,v)) b := he ▸ hB
    exact congrArg (fun o : Fin f×K => o.2) (child_disjoint B hL hl hB hC)
  refine ⟨C,?_ ,?_ ,eq.symm ▸ hc⟩
  · intro p hp
    obtain ⟨b,hb,hp'⟩ := (C.cell_mem p).mp hp
    obtain ⟨⟨q,u⟩,_,rfl⟩ := mem_image.mp hb
    exact (B.cell_mem p).mpr ⟨q.val,q.property,child_inside B hL hl a q u p hp'⟩
  · intro p hp hm
    obtain ⟨b,hb,hm'⟩ := (C.cell_mem p).mp hm
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    exact (mem_filter.mp hq).2 ⟨p,hp,hm'⟩

def corner (hn : 0 < n) (r : Fin m) : Site m n := (r,⟨0,hn⟩,⟨0,hn⟩)

def initial (hn : 0 < n) (L : ℕ) (hL : L  ≤  n) : Boxes m n L where
  nodes := (univ : Finset (Fin m)).image (corner hn)
  bounded := by
    intro p hp
    obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    exact ⟨by simpa [corner] using hL,by simpa [corner] using hL⟩
  apart := by
    intro p hp q hq h u v hu hv he
    obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    obtain ⟨b,_,rfl⟩ := mem_image.mp hq
    have eq : a=b := hu.1.symm.trans (he.1.trans hv.1)
    exact h (congrArg (corner hn) eq)

lemma initial_count (hn : 0 < n) (L : ℕ) (hL : L  ≤  n) : (initial (m := m) hn L hL).nodes.card=m := by
  change ((univ : Finset (Fin m)).image (corner hn)).card=m
  rw [card_image_of_injective _ (fun _ _ h => congrArg (fun p : Site m n => p.1) h),card_univ,Fintype.card_fin]

lemma reply_of_sameOn {Q : List (Site m n)} {I K : Filling m n} (hs : sameOn Q I K) :
    reply Q I=reply Q K := by
  classical
  unfold reply
  apply List.map_congr_left
  intro x hx
  have h := hs x hx
  by_cases hI : x∈I
  · simp [hI,h.mp hI]
  · have hK : x∉K := fun hK => hI (h.mpr hK)
    simp [hI,hK]

noncomputable def track (P : Policy m n) (I : Filling m n) : ℕ → History
  | 0 => []
  | i+1 => track P I i ++ [reply (P (track P I i)) I]

noncomputable def receipt (P : Policy m n) (I : Filling m n) (i : ℕ) :=
  reply (P (track P I i)) I

lemma history_succ (y : ℕ → List Bool) (i : ℕ) :
    history y (i+1)=history y i ++ [y i] := by
  simpa [history,List.concat_eq_append] using List.ofFn_succ' (fun x : Fin (i+1) => y x.val)

lemma track_eq (P : Policy m n) (I : Filling m n) (i : ℕ) :
    history (receipt P I) i=track P I i := by
  induction i with
  | zero => simp [history,track]
  | succ j ih => rw [history_succ,track,ih]; rfl

lemma track_length (P : Policy m n) (I : Filling m n) (i : ℕ) :
    (track P I i).length=i := (congrArg List.length (track_eq P I i)).symm.trans (history_length _ _)

lemma receipts_fit (R : ℕ) (P : Policy m n) (I : Filling m n) :
    fits R P I (receipt P I) := by
  intro i
  rw [track_eq]
  rfl

lemma track_sandwich (P : Policy m n) {U V W : Filling m n} (h₀ : U⊆W) (h₁ : W⊆V)
    {i : ℕ} (ht : track P U i=track P V i) : track P U i=track P W i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [track,track] at ht
    have eqs := List.append_inj ht ((track_length P U i).trans (track_length P V i).symm)
    have ht : track P U i=track P W i := ih eqs.1
    have same : reply (P (track P U i)) U=reply (P (track P U i)) V := by
      have h := List.cons.inj eqs.2 |>.1
      rwa [← eqs.1] at h
    have pointwise : sameOn (P (track P U i)) U W := by
      intro x hx
      exact ⟨fun hu => h₀ hu,fun hw => (reply_sameOn same x hx).2 (h₁ hw)⟩
    rw [track,track,← ht,reply_of_sameOn pointwise]

lemma preserve_transcript (P : Policy m n) {U V U' V' : Filling m n} {i : ℕ}
    (h₀ : U⊆U') (hm : U'⊆V') (h₁ : V'⊆V) (ht : track P U i=track P V i)
    (hU : ∀ x ∈ P (track P U i), x∉V'\U') :
    track P U' (i+1)=track P V' (i+1) := by
  have hU' := track_sandwich P h₀ (hm.trans h₁) ht
  have hV' := track_sandwich P (h₀.trans hm) h₁ ht
  have hs : sameOn (P (track P U i)) U' V' := by
    intro x hx
    exact ⟨fun hp => hm hp,fun hp => by_contra fun hn => hU x hx (mem_sdiff.mpr ⟨hp,hn⟩)⟩
  rw [track,track,← hU',← hV',reply_of_sameOn hs]

lemma identical_track {R : ℕ} (P : Policy m n)
    (hh : ∀ I K y, ideal I → ideal K → fits R P I y → fits R P K y → I=K)
    {U V : Filling m n} (hU : ideal U) (hV : ideal V) (h : track P U R=track P V R) : U=V := by
  have h' : history (receipt P U) R=history (receipt P V) R := by rw [track_eq,track_eq,h]
  have e (i : ℕ) (hi : i < R) : receipt P U i=receipt P V i := history_at hi h'
  have hFit : fits R P V (receipt P U) := by
    intro i
    rw [e i i.isLt,history_ext (fun j hj => e j (hj.trans i.isLt)),track_eq]
    rfl
  exact hh U V (receipt P U) hU hV (receipts_fit R P U) hFit

lemma floor_power (hn : 0 < n) : ∃ e : ℕ, (2:ℕ)^e  ≤  n ∧ n  ≤  2^(e+1) := by
  let e := cap n
  have he : n  ≤  (2:ℕ)^e := cap_spec n
  by_cases h : (2:ℕ)^e  ≤  n
  · exact ⟨e,h,he.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  · have hpos : 0 < e := by
      by_contra! hh
      have eq : e=0 := by omega
      rw [eq,pow_zero] at h
      exact h hn
    have hl : (2:ℕ)^(e-1)  ≤  n := by
      by_contra! hn'
      have hh : e  ≤  e-1 := cap_min hn'.le
      omega
    exact ⟨e-1,hl,by rwa [show e-1+1=e by omega]⟩

lemma split_factor {B A : ℕ} (hB : 0 < B) (hA : B  ≤  2*A) :
    ∃ e, 2*A  ≤  B*((2:ℕ)^e)^2 ∧ B*((2:ℕ)^e)^2  ≤  8*A := by
  let e := rise hB (2*A) 0
  have hlo := (rise_spec hB (2*A) 0).2
  simp only [pow_zero,mul_one] at hlo
  refine ⟨e,hlo,?_⟩
  by_cases he : e=0
  · simpa [he] using hA.trans (show 2*A  ≤  8*A by omega)
  · have h := rise_bound hB (A := 2*A) (d := 0) (show 0 < e by omega)
    simp only [pow_zero,mul_one] at h
    exact h.trans (le_of_eq (by ring))

lemma scaled_step {m D M f A R i : ℕ} (hi : i < R) (hM : m*D  ≤  4^i*M)
    (hF : M*f^2  ≤  8*A) :
    m*(2*f*D)^2  ≤  (32^R*A)*D := by
  have hR : 32*4^i  ≤  (32:ℕ)^R := calc
    _  ≤  32*32^i := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = 32^(i+1) := by rw [pow_succ,mul_comm]
    _  ≤  _ := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ = (4*D)*((m*D)*f^2) := by ring
    _  ≤  (4*D)*((4^i*M)*f^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hM)
    _ = (4*D)*(4^i*(M*f^2)) := by ring
    _  ≤  (4*D)*(4^i*(8*A)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hF)
    _ = ((32*4^i)*A)*D := by ring
    _  ≤  _ := Nat.mul_le_mul_right D (Nat.mul_le_mul_right A hR)

def Cert (m : ℕ) (A : Fin R → ℕ) (i d : ℕ) : Prop :=
  ∃ (k : ℕ) (s : Fin k → Fin R), StrictMono s ∧ (∀ j, (s j).val < i) ∧
    m^(2^k-1)*((2:ℕ)^d)^(2^k)  ≤  ∏ j : Fin k, (A (s j))^(2^j.val)

lemma extend_cert {m R d d' : ℕ} {A : Fin R → ℕ} (i : Fin R) (h : Cert m A i.val d)
    (hStep : m*((2:ℕ)^d')^2  ≤  A i*(2:ℕ)^d) :
    ∃ (k : ℕ) (s : Fin k → Fin R), 0 < k ∧ StrictMono s ∧ (∀ j, (s j).val < i.val+1) ∧
      m^(2^k-1)*((2:ℕ)^d')^(2^k)  ≤  ∏ j : Fin k, (A (s j))^(2^j.val) := by
  obtain ⟨k,s,hs,hi,h⟩ := h
  let t : Fin (k+1) → Fin R := Fin.snoc s i
  have before (j : Fin k) : t j.castSucc=s j := by simp [t]
  have atEnd : t (Fin.last k)=i := Fin.snoc_last ..
  have good : StrictMono t := by
    intro a b hab
    have ha : a.val < k := by have := b.isLt; change a.val < b.val at hab; omega
    let a' : Fin k := ⟨a.val,ha⟩
    have eA : a=a'.castSucc := Fin.ext rfl
    rw [eA,before]
    by_cases hb : b.val < k
    · let b' : Fin k := ⟨b.val,hb⟩
      have eB : b=b'.castSucc := Fin.ext rfl
      rw [eB,before]
      exact hs hab
    · have he : b=Fin.last k := Fin.ext (by
        change b.val=k
        have := b.isLt
        omega)
      rw [he,atEnd]
      exact hi _
  refine ⟨k+1,t,by omega,good,?_,?_⟩
  · intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [atEnd]; omega
    · rw [before]; exact (hi _).trans (by omega)
  · rw [Fin.prod_univ_castSucc,atEnd,weight_equality]
    simp only [Fin.val_castSucc,Fin.val_last,before]
    calc
      _  ≤  m^(2^k-1)*(A i*(2:ℕ)^d)^(2^k) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hStep _)
      _ = (m^(2^k-1)*((2:ℕ)^d)^(2^k))*(A i)^(2^k) := by rw [mul_pow]; ring
      _  ≤  _ := Nat.mul_le_mul_right _ h

structure Frame (m n R L : ℕ) (A : Fin R → ℕ) (P : Policy m n) (i : ℕ) where
  d : ℕ
  s : ℕ
  scale : d+s=L
  boxes : Boxes m n ((2:ℕ)^s)
  low : Filling m n
  high : Filling m n
  low_ideal : ideal low
  high_ideal : ideal high
  inclusion : low⊆high
  difference : high\low=boxes.cells
  traceEq : track P low i=track P high i
  mass : m*(2:ℕ)^L  ≤  4^i*boxes.nodes.card*(2:ℕ)^s
  cert : Cert m A i d

lemma frame_refine {m n R L i : ℕ} {A : Fin R → ℕ} {P : Policy m n}
    (F : Frame m n R L A P i) (d' s' : ℕ) (hscale : d'+s'=L)
    (B : Boxes m n ((2:ℕ)^s')) (sub : B.cells⊆F.boxes.cells)
    (clean : ∀ p ∈ P (track P F.low i), p∉B.cells)
    (hm : F.boxes.nodes.card*(2:ℕ)^F.s  ≤  4*B.nodes.card*(2:ℕ)^s')
    (hcert : Cert m A (i+1) d') : Nonempty (Frame m n R L A P (i+1)) := by
  obtain ⟨U,V,hI,hJ,hU,hV,hW,he⟩ :=
    narrow B F.low F.high F.low_ideal F.high_ideal F.inclusion (F.difference ▸ sub)
  have hp : track P U (i+1)=track P V (i+1) :=
    preserve_transcript P hU hV hW F.traceEq (fun p hp => he.symm ▸ clean p hp)
  have hMass : m*(2:ℕ)^L  ≤  4^(i+1)*B.nodes.card*(2:ℕ)^s' := calc
    _  ≤  4^i*F.boxes.nodes.card*(2:ℕ)^F.s := F.mass
    _ = 4^i*(F.boxes.nodes.card*(2:ℕ)^F.s) := by ring
    _  ≤  4^i*(4*B.nodes.card*(2:ℕ)^s') := Nat.mul_le_mul_left _ hm
    _ = _ := by rw [pow_succ]; ring
  exact ⟨⟨d',s',hscale,B,U,V,hI,hJ,hV,he,hp,hMass,hcert⟩⟩

lemma begin_frame {m n R L : ℕ} (hn : 0 < n) (hL : (2:ℕ)^L  ≤  n)
    (A : Fin R → ℕ) (P : Policy m n) : Nonempty (Frame m n R L A P 0) := by
  classical
  let B := initial (m := m) hn ((2:ℕ)^L) hL
  have hs : B.cells⊆((univ : Filling m n)\∅) := by simp
  obtain ⟨U,V,hI,hJ,_,hU,_,he⟩ := narrow B ∅ univ (by intro a x y u v h₁ h₂ h; simp at h)
    (by intro; simp) (empty_subset _) hs
  have hmass : m*(2:ℕ)^L  ≤  4^0*B.nodes.card*(2:ℕ)^L := by
    have hh : B.nodes.card=m := initial_count hn _ hL
    simp [hh]
  have hc : Cert m A 0 0 := ⟨0,Fin.elim0,fun a => a.elim0,fun a => a.elim0,by simp⟩
  exact ⟨⟨0,L,by omega,B,U,V,hI,hJ,hU,he,rfl,hmass,hc⟩⟩

lemma test_necessary {m n R : ℕ} (hm : 0 < m) (hn : 0 < n) (A : Fin R → ℕ)
    (hW : works m n R A) : test m n R (fun i => 32^R*A i) := by
  classical
  obtain ⟨P,budget,unique⟩ := hW
  obtain ⟨L,hL,hMax⟩ := floor_power hn
  let A' (i : Fin R) := 32^R*A i
  have stepRun (i : ℕ) : i  ≤  R → test m n R A' ∨ Nonempty (Frame m n R L A' P i) := by
    induction i with
    | zero => exact fun _ => Or.inr (begin_frame hn hL A' P)
    | succ i ih =>
      intro hR
      rcases ih (by omega) with ht|hF
      · exact Or.inl ht
      obtain ⟨F⟩ := hF
      let idx : Fin R := ⟨i,by omega⟩
      let Q := P (track P F.low i)
      have hQ : Q.length  ≤  A idx := by
        have h := budget F.low (receipt P F.low) F.low_ideal (receipts_fit R P F.low) idx
        rwa [track_eq] at h
      let M := F.boxes.nodes.card
      have hM : 0 < M := by
        by_contra! h
        have eq : F.boxes.nodes.card=0 := by change M=0; omega
        have hpos : 0 < m*(2:ℕ)^L := by positivity
        have hh := F.mass
        rw [eq,mul_zero,zero_mul] at hh
        omega
      by_cases ha : 2*A idx < M
      · obtain ⟨C,sub,clean,hc⟩ := skip_queries F.boxes Q
        have hCount : M  ≤  4*C.nodes.card := by change M  ≤  C.nodes.card+Q.length at hc; omega
        have cert : Cert m A' (i+1) F.d := by
          obtain ⟨k,s,hs,hi,h⟩ := F.cert
          exact ⟨k,s,hs,fun j => (hi j).trans (by omega),h⟩
        have hMass : F.boxes.nodes.card*(2:ℕ)^F.s  ≤  4*C.nodes.card*(2:ℕ)^F.s :=
          Nat.mul_le_mul_right _ hCount
        exact Or.inr (frame_refine F F.d F.s F.scale C sub clean hMass cert)
      · obtain ⟨e,hlow,hhigh⟩ := split_factor hM (Nat.le_of_not_gt ha)
        let f := (2:ℕ)^e
        let d' := F.d+e+1
        have hM' : m*(2:ℕ)^F.d  ≤  4^i*M := by
          have h : (m*(2:ℕ)^F.d)*(2:ℕ)^F.s=m*(2:ℕ)^L := by
            rw [mul_assoc,← pow_add,F.scale]
          exact Nat.le_of_mul_le_mul_right (h.trans_le F.mass) (by positivity)
        have newDim : (2:ℕ)^d'=2*f*(2:ℕ)^F.d := by dsimp [d',f]; rw [pow_succ,pow_add]; ring
        have hStep : m*((2:ℕ)^d')^2  ≤  A' idx*(2:ℕ)^F.d := by
          rw [newDim]
          exact scaled_step idx.isLt hM' hhigh
        obtain ⟨k,s,hk,hMono,hidx,hIneq⟩ := extend_cert idx F.cert hStep
        by_cases hr : e < F.s
        · let l' := F.s-e-1
          have hscale : d'+l'=L := by
            have := F.scale
            dsimp [d',l']
            omega
          have hWidth : (2:ℕ)^F.s=2*f*(2:ℕ)^l' := by
            have he : F.s=e+1+l' := by dsimp [l']; omega
            conv_lhs => rw [he,pow_add,pow_succ]
            dsimp [f]
            ring
          obtain ⟨C,sub,clean,hC⟩ :=
            refine_queries F.boxes Q (show 0 < f by positivity) (Nat.pow_pos (by decide)) hWidth
              ((Nat.mul_le_mul_left 2 hQ).trans hlow)
          have hMass : F.boxes.nodes.card*(2:ℕ)^F.s  ≤  4*C.nodes.card*(2:ℕ)^l' := by
            calc
              _ = F.boxes.nodes.card*(2*f*(2:ℕ)^l') :=
                congrArg (fun s => F.boxes.nodes.card*s) hWidth
              _ = 2*(F.boxes.nodes.card*f)*(2:ℕ)^l' := by ring
              _  ≤  2*(2*C.nodes.card)*(2:ℕ)^l' := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hC)
              _ = _ := by ring
          exact Or.inr (frame_refine F d' l' hscale C sub clean hMass ⟨k,s,hMono,hidx,hIneq⟩)
        · have h : L+1  ≤  d' := by have := F.scale; dsimp [d']; omega
          have le : n  ≤  (2:ℕ)^d' := hMax.trans (Nat.pow_le_pow_right (by decide) h)
          exact Or.inl ⟨k,s,hk,hMono,(Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)).trans hIneq⟩
  rcases stepRun R le_rfl with ht|hF
  · exact ht
  · obtain ⟨F⟩ := hF
    have hU := identical_track P unique F.low_ideal F.high_ideal F.traceEq
    have hM : 0 < F.boxes.nodes.card := by
      by_contra! h
      have eq : F.boxes.nodes.card=0 := by omega
      have hp : 0 < m*(2:ℕ)^L := by positivity
      have ht := F.mass
      rw [eq,mul_zero,zero_mul] at ht
      omega
    obtain ⟨x,hx⟩ := card_pos.mp hM
    have hc : x∈F.boxes.cells := (F.boxes.cell_mem x).mpr ⟨x,hx,inBox_center _ _ (by positivity)⟩
    have hb := mem_sdiff.mp (F.difference.symm ▸ hc)
    exact (hb.2 (hU.symm ▸ hb.1)).elim

end PEqualNP.Outside.L_lib_2318_aux

theorem PEqualNP.Outside.L_lib_2318 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m n R : Nat, 0 < m → 0 < n → 0 < R →
  let X := Fin m × Fin n × Fin n
  let U := Finset X
  let ideal := fun (I : U) => ∀ a : Fin m, ∀ x y u v : Fin n,
    u  ≤  x → v  ≤  y → (a,x,y) ∈ I → (a,u,v) ∈ I
  let hist := fun (y : Nat → List Bool) (i : Nat) => List.ofFn (fun j : Fin i => y j.val)
  let fits := fun (P : List (List Bool) → List X) (I : U) (y : Nat → List Bool) =>
    ∀ i : Fin R, y i.val = (P (hist y i.val)).map (fun x => decide (x ∈ I))
  let works := fun (A : Fin R → Nat) => ∃ P : List (List Bool) → List X,
    (∀ (I : U) (y : Nat → List Bool), ideal I → fits P I y →
      ∀ i : Fin R, (P (hist y i.val)).length  ≤  A i) ∧
    ∀ (I K : U) (y : Nat → List Bool), ideal I → ideal K → fits P I y → fits P K y → I = K
  let test := fun (A : Fin R → Nat) => ∃ (k : Nat) (s : Fin k → Fin R),
    0 < k ∧ StrictMono s ∧
    m^(2^k-1) * n^(2^k)  ≤  ∏ j : Fin k, (A (s j))^(2^j.val)
  ∀ A : Fin R → Nat,
    (test A → works (fun i => 8*A i)) ∧
    (works A → test (fun i => 32^R*A i)) := by
  intro m n R hm hn _
  dsimp only
  intro A
  exact ⟨L_lib_2318_aux.test_enough hm hn A,L_lib_2318_aux.test_necessary hm hn A⟩
