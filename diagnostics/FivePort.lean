import Mathlib
import PEqualNP.Defs

namespace CrownBank17394
abbrev H := Fin 5
variable {A : Type} [DecidableEq A]
def Source (w : H → Finset A) (i : H) (x : Finset A) : Prop :=
  x.card ≤ 1 ∨ ∃ j : H, j < i ∧ x = w j
def Bank (w : H → Finset A) : Prop :=
  ∀ i, ∃ x y, Source w i x ∧ Source w i y ∧ w i = x ∪ y
def Anti {I : Type} (w : I → Finset A) (J : Finset I) : Prop :=
  ∀ i ∈ J, ∀ j ∈ J, w i ⊆ w j → i = j

theorem direct {w : H → Finset A} (bank : Bank w) (i : H)
    (none : ∀ j : H, j < i → w j ⊆ w i → False) : (w i).card ≤ 2 := by
  obtain ⟨x,y,hx,hy,eq⟩ := bank i
  have sm (z : Finset A) (src : Source w i z) (sub : z ⊆ w i) : z.card ≤ 1 := by
    rcases src with h | ⟨j,lt,rfl⟩
    · exact h
    · exact (none j lt sub).elim
  have a := sm x hx (eq ▸ Finset.subset_union_left)
  have b := sm y hy (eq ▸ Finset.subset_union_right)
  have c := Finset.card_union_le x y
  rw [eq]
  omega

theorem five {w : H → Finset A} (bank : Bank w) (J : Finset H) (a : Anti w J)
    (h : J.card = 5) : ∀ i, (w i).card ≤ 2 := by
  have all : J = Finset.univ := Finset.eq_univ_of_card J (by simpa using h)
  subst J
  intro i
  apply direct bank
  intro j lt sub
  exact (ne_of_lt lt) (a j (Finset.mem_univ _) i (Finset.mem_univ _) sub)

theorem four {w : H → Finset A} (bank : Bank w) (J : Finset H) (a : Anti w J)
    (h : J.card = 4) :
    (∀ i ∈ J, (w i).card ≤ 3) ∧
    ((∀ i ∈ J, 3 ≤ (w i).card) → ∃ t : A, ∀ i ∈ J, t ∈ w i ∧ (w i).card = 3) := by
  classical
  have hm : (Finset.univ \ J).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),h]
    decide
  obtain ⟨m,om⟩ := Finset.card_eq_one.mp hm
  have prev (i : H) (hi : i ∈ J) (j : H) (lt : j < i) (sub : w j ⊆ w i) : j = m := by
    by_cases hj : j ∈ J
    · exact ((ne_of_lt lt) (a j hj i hi sub)).elim
    · have mem : j ∈ Finset.univ \ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩
      simpa only [om,Finset.mem_singleton] using mem
  have info (i : H) (hi : i ∈ J) : (w i).card ≤ 2 ∨
      ((w m).card = 2 ∧ w m ⊆ w i ∧ (w i).card = 3) := by
    obtain ⟨x,y,hx,hy,e⟩ := bank i
    have test (z : Finset A) (hz : Source w i z) (sub : z ⊆ w i) :
        z.card ≤ 1 ∨ (z = w m ∧ z.card ≤ 2) := by
      rcases hz with sz | ⟨j,lt,rfl⟩
      · exact Or.inl sz
      · have jm := prev i hi j lt sub
        refine Or.inr ⟨congrArg w jm,direct bank j ?_⟩
        intro k kj sk
        have km := prev i hi k (lt_trans kj lt) (sk.trans sub)
        exact (ne_of_lt kj) (km.trans jm.symm)
    have sx : x ⊆ w i := e ▸ Finset.subset_union_left
    have sy : y ⊆ w i := e ▸ Finset.subset_union_right
    have sz : (w i).card ≤ x.card + y.card := e ▸ Finset.card_union_le x y
    rcases test x hx sx with xx | ⟨ex,xx⟩ <;> rcases test y hy sy with yy | ⟨ey,yy⟩
    · left; omega
    · by_cases low : (w i).card ≤ 2
      · exact Or.inl low
      · right
        rw [ey] at yy sy sz
        exact ⟨by omega,sy,by omega⟩
    · by_cases low : (w i).card ≤ 2
      · exact Or.inl low
      · right
        rw [ex] at xx sx sz
        exact ⟨by omega,sx,by omega⟩
    · left
      rw [ex,ey,Finset.union_idempotent] at e
      simpa only [e,ex] using xx
  constructor
  · intro i hi
    rcases info i hi with h | ⟨_,_,h⟩ <;> omega
  · intro big
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
    have shared (j : H) (hj : j ∈ J) : (w m).card = 2 ∧ w m ⊆ w j ∧ (w j).card = 3 := by
      rcases info j hj with low | d
      · have n := big j hj
        omega
      · exact d
    have e := (shared i hi).1
    obtain ⟨t,ht⟩ := Finset.card_pos.mp (by omega : 0 < (w m).card)
    exact ⟨t,fun j hj => ⟨(shared j hj).2.1 ht,(shared j hj).2.2⟩⟩

theorem roots {I : Type} [DecidableEq I] {w : H → Finset A} (v : I → Finset A)
    (J : Finset I) (a : Anti v J) (idx : I → H) (eq : ∀ i ∈ J, v i = w (idx i)) :
    (J.image idx).card = J.card ∧ Anti w (J.image idx) := by
  constructor
  · apply Finset.card_image_of_injOn
    intro i hi j hj same
    apply a i hi j hj
    rw [eq i hi,eq j hj,same]
  · intro h hh k hk sub
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    rw [←eq i hi,←eq j hj] at sub
    exact congrArg idx (a i hi j hj sub)
end CrownBank17394


namespace CrownPair17394
abbrev V := Fin 8
def edge (i j : V) : Bool := decide (i.val / 4 = j.val / 4 ∧ i.val % 4 ≠ j.val % 4)
def safe (R : Finset V) : Finset V := Finset.univ.filter (fun j => ∀ i ∈ R, edge i j = false)
def nbr (R : Finset V) (j : V) : Finset V := R.filter (fun i => edge i j = true)
def three (R : Finset V) : Finset V := Finset.univ.filter (fun j => (nbr R j).card = 3)

theorem another : ∀ i j : V, edge i j = true → ∃ k : V, k ≠ j ∧ edge i k = true := by decide +kernel
def misses (R : Finset V) (i : V) := (three R).filter (fun j => edge i j = false)
def fails (R : Finset V) := R.filter (fun i => (misses R i).card = 0)
def test (R : Finset V) := decide (R.card < 3 ∨ (safe R).card < 3 ∨
  (R.card = 3 ∧ 0 < (three R).card) ∨ (R.card = 4 ∧ (three R).card = 4 ∧ (fails R).card = 0))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem finiteShape : (((Finset.univ : Finset V).powerset).filter (fun R => test R = false)).card = 0 := by decide +kernel

theorem shape (R : Finset V) (a : 3 ≤ R.card) (b : 3 ≤ (safe R).card) :
    (R.card = 3 ∧ ∃ j : V, (nbr R j).card = 3) ∨
    (R.card = 4 ∧ (three R).card = 4 ∧ ∀ i ∈ R, ∃ j ∈ three R, edge i j = false) := by
  have good : test R = true := by
    cases e : test R with
    | true => rfl
    | false =>
      have h : R ∈ ((Finset.univ : Finset V).powerset).filter (fun T => test T = false) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),e⟩
      rw [Finset.card_eq_zero.mp finiteShape] at h
      contradiction
  rcases of_decide_eq_true good with small | small | ⟨n,yes⟩ | ⟨n,c,f⟩
  · omega
  · omega
  · obtain ⟨j,hj⟩ := Finset.card_pos.mp yes
    exact Or.inl ⟨n,j,(Finset.mem_filter.mp hj).2⟩
  · right
    refine ⟨n,c,?_⟩
    intro i hi
    have hit : 0 < (misses R i).card := by
      by_contra! no
      have mem : i ∈ fails R := Finset.mem_filter.mpr ⟨hi,by omega⟩
      rw [Finset.card_eq_zero.mp f] at mem
      contradiction
    obtain ⟨j,hj⟩ := Finset.card_pos.mp hit
    exact ⟨j,(Finset.mem_filter.mp hj).1,(Finset.mem_filter.mp hj).2⟩

theorem coldImpossible {A : Type} [DecidableEq A] (dual : A → A) (hinj : Function.Injective dual)
    (row col : V → Finset A)
    (rowAnti : ∀ i j, row i ⊆ row j → i = j) (colAnti : ∀ i j, col i ⊆ col j → i = j)
    (R S : Finset V) (a b : V → A)
    (rr : ∀ i ∈ R, row i = {a i}) (ss : ∀ j ∈ S, col j = {b j})
    (rs : 3 ≤ R.card) (cs : 3 ≤ S.card)
    (first : ∀ i j, edge i j = true → ∃ x ∈ row i, dual x ∈ col j)
    (small : R.card = 3 → ∀ j, (col j).card ≤ 2)
    (large : ∀ J : Finset V, J.card = 4 → (∀ j ∈ J, 3 ≤ (col j).card) →
      ∃ t : A, ∀ j ∈ J, t ∈ col j ∧ (col j).card = 3) : False := by
  classical
  have forced (i j : V) (hi : i ∈ R) (e : edge i j = true) : dual (a i) ∈ col j := by
    obtain ⟨x,hx,h⟩ := first i j e
    rw [rr i hi, Finset.mem_singleton] at hx
    simpa only [hx] using h
  have free : S ⊆ safe R := by
    intro j hj
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro i hi
    cases e : edge i j with
    | false => rfl
    | true =>
      obtain ⟨k,kj,ek⟩ := another i j e
      have h := forced i j hi e
      rw [ss j hj,Finset.mem_singleton] at h
      have s : col j ⊆ col k := by
        rw [ss j hj,Finset.singleton_subset_iff,←h]
        exact forced i k hi ek
      exact (kj (colAnti j k s).symm).elim
  let marks (j : V) := (nbr R j).image (fun i => dual (a i))
  have inside (j : V) : marks j ⊆ col j := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact forced i j (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
  have card (j : V) : (marks j).card = (nbr R j).card := by
    apply Finset.card_image_of_injOn
    intro i hi k hk eq
    apply rowAnti i k
    rw [rr i (Finset.mem_filter.mp hi).1,rr k (Finset.mem_filter.mp hk).1,hinj eq]
  rcases shape R rs (le_trans cs (Finset.card_le_card free)) with ⟨n,j,hj⟩ | ⟨_,ct,miss⟩
  · have m := Finset.card_le_card (inside j)
    rw [card j,hj] at m
    have u := small n j
    omega
  · have low (j : V) (hj : j ∈ three R) : 3 ≤ (col j).card := by
      have h := Finset.card_le_card (inside j)
      rwa [card j,(Finset.mem_filter.mp hj).2] at h
    obtain ⟨t,ht⟩ := large _ ct low
    have eq (j : V) (hj : j ∈ three R) : marks j = col j := by
      apply Finset.eq_of_subset_of_card_le (inside j)
      rw [card j,(Finset.mem_filter.mp hj).2,(ht j hj).2]
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (by omega : 0 < (three R).card)
    have h := (ht j hj).1
    rw [←eq j hj] at h
    obtain ⟨i,hi,hit⟩ := Finset.mem_image.mp h
    obtain ⟨k,hk,absent⟩ := miss i (Finset.mem_filter.mp hi).1
    have h := (ht k hk).1
    rw [←eq k hk] at h
    obtain ⟨l,hl,same⟩ := Finset.mem_image.mp h
    have il : i = l := by
      apply rowAnti i l
      rw [rr i (Finset.mem_filter.mp hi).1,rr l (Finset.mem_filter.mp hl).1,hinj (hit.trans same.symm)]
    have ep := (Finset.mem_filter.mp hl).2
    rw [←il,absent] at ep
    contradiction
end CrownPair17394

namespace CrownPair17394
open CrownBank17394

theorem noColdFive {A : Type} [DecidableEq A] (dual : A → A) (di : Function.Injective dual)
    (w : H → Finset A) (bank : Bank w) (row col : V → Finset A)
    (rA : ∀ i j, row i ⊆ row j → i = j) (cA : ∀ i j, col i ⊆ col j → i = j)
    (R S : Finset V) (a b : V → A)
    (rr : ∀ i ∈ R, row i = {a i}) (ss : ∀ j ∈ S, col j = {b j})
    (ri ci : V → H) (rG : ∀ i, i ∉ R → row i = w (ri i)) (cG : ∀ i, i ∉ S → col i = w (ci i))
    (pos : ∀ i j, edge i j = true → ∃ x ∈ row i, dual x ∈ col j) : False := by
  classical
  let Q := Finset.univ \ R
  let T := Finset.univ \ S
  have gr : ∀ i ∈ Q, row i = w (ri i) := fun i hi => rG i (Finset.mem_sdiff.mp hi).2
  have gc : ∀ i ∈ T, col i = w (ci i) := fun i hi => cG i (Finset.mem_sdiff.mp hi).2
  obtain ⟨rnum,ra⟩ := roots row Q (fun i _ j _ => rA i j) ri gr
  obtain ⟨cnum,ca⟩ := roots col T (fun i _ j _ => cA i j) ci gc
  have rcap := Finset.card_le_univ (Q.image ri)
  have ccap := Finset.card_le_univ (T.image ci)
  have rq : Q.card = 8 - R.card := by simp [Q,Finset.card_sdiff_of_subset (Finset.subset_univ R)]
  have ct : T.card = 8 - S.card := by simp [T,Finset.card_sdiff_of_subset (Finset.subset_univ S)]
  simp only [Fintype.card_fin,rnum,cnum] at rcap ccap
  apply coldImpossible dual di row col rA cA R S a b rr ss (by omega) (by omega) pos
  · intro n j
    have eq : (Q.image ri).card = 5 := by omega
    have two := five bank _ ra eq
    by_cases hj : j ∈ S
    · simp [ss j hj]
    · rw [cG j hj]; exact two _
  · intro J cardJ big
    have ok (j : V) (hj : j ∈ J) : j ∉ S := by
      intro s
      have n := big j hj
      simp [ss j s] at n
    have eq : ∀ j ∈ J, col j = w (ci j) := fun j hj => cG j (ok j hj)
    obtain ⟨count,anti⟩ := roots col J (fun i _ j _ => cA i j) ci eq
    have low (h : H) (hh : h ∈ J.image ci) : 3 ≤ (w h).card := by
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hh
      simpa only [←eq j hj] using big j hj
    obtain ⟨t,ht⟩ := (four bank _ anti (count.trans cardJ)).2 low
    exact ⟨t,fun j hj => by simpa only [eq j hj] using ht (ci j) (Finset.mem_image_of_mem ci hj)⟩
end CrownPair17394


namespace CrownFirst17394
def applyGate {A : Type} [DecidableEq A] (left right : A) (deposit state : Finset A) :=
  if left ∈ state ∧ right ∈ state then state ∪ deposit else state

structure Gate (A : Type) where
  left : A
  right : A
  deposit : Finset A

def run {A : Type} [DecidableEq A] (gs : List (Gate A)) (s : Finset A) :=
  gs.foldl (fun state g => applyGate g.left g.right g.deposit state) s

theorem still {A : Type} [DecidableEq A] (gs : List (Gate A)) (s : Finset A)
    (cold : ∀ g ∈ gs, ¬(g.left ∈ s ∧ g.right ∈ s)) : run gs s = s := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have off := cold g (by simp)
    change run gs (applyGate g.left g.right g.deposit s) = s
    rw [applyGate,if_neg off]
    exact ih (fun h hh => cold h (by simp [hh]))

theorem first {A : Type} [DecidableEq A] (gs : List (Gate A)) (s : Finset A) (out : A)
    (absent : out ∉ s) (yes : out ∈ run gs s) : ∃ g ∈ gs, g.left ∈ s ∧ g.right ∈ s := by
  by_contra! h
  rw [still gs s (by
    intro g hg b
    exact h g hg b.1 b.2)] at yes
  exact absent yes

theorem cross {A : Type} [DecidableEq A] (gs : List (Gate A)) (r c : Finset A) (out : A) (dual : A → A)
    (sides : ∀ g ∈ gs, dual g.left = g.right ∧ dual g.right = g.left)
    (rc : ∀ g ∈ gs, ¬(g.left ∈ r ∧ g.right ∈ r))
    (cc : ∀ g ∈ gs, ¬(g.left ∈ c ∧ g.right ∈ c))
    (no : out ∉ r ∪ c) (yes : out ∈ run gs (r ∪ c)) :
    ∃ x ∈ r, dual x ∈ c := by
  obtain ⟨g,hg,l,h⟩ := first gs _ out no yes
  obtain ⟨lr,rl⟩ := sides g hg
  rcases Finset.mem_union.mp l with a|a <;> rcases Finset.mem_union.mp h with b|b
  · exact (rc g hg ⟨a,b⟩).elim
  · exact ⟨g.left,a,lr ▸ b⟩
  · exact ⟨g.right,b,rl ▸ a⟩
  · exact (cc g hg ⟨a,b⟩).elim

theorem allocate {I : Type} [Fintype I] (count : I → ℕ) (live : ∀ i, 1 ≤ count i)
    (m f : ℕ) (nodes : Fintype.card I = m + f + 16)
    (occurrences : ∑ i, count i = 2*m + 2*f + 1) (cap : m + f ≤ 20) :
    ∑ i, (count i - 1) ≤ 5 := by
  have each (i : I) : count i - 1 + 1 = count i := by have := live i; omega
  have eq : (∑ i, (count i - 1)) + Fintype.card I = ∑ i, count i := by
    simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one]
      using (Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => each i))
  omega
end CrownFirst17394

namespace CrownPair17394
open CrownBank17394 CrownFirst17394
theorem incomparable : ∀ i j : V, i ≠ j → ∃ k : V, edge i k = true ∧ edge j k = false := by decide +kernel
theorem flipEdge : ∀ i j : V, edge i j = edge j i := by decide +kernel

theorem monoFire {A : Type} [DecidableEq A] (x y : A) (u s t : Finset A) (h : s ⊆ t) :
    applyGate x y u s ⊆ applyGate x y u t := by
  by_cases b : x ∈ s ∧ y ∈ s
  · have c := And.intro (h b.1) (h b.2)
    simp only [applyGate,if_pos b,if_pos c]
    exact Finset.union_subset_union h (fun _ h => h)
  · by_cases c : x ∈ t ∧ y ∈ t
    · simp only [applyGate,if_neg b,if_pos c]
      exact h.trans Finset.subset_union_left
    · simpa only [applyGate,if_neg b,if_neg c] using h

theorem monoRun {A : Type} [DecidableEq A] (ops : List (Gate A)) (s t : Finset A) (h : s ⊆ t) :
    run ops s ⊆ run ops t := by
  induction ops generalizing s t with
  | nil => exact h
  | cons x ops ih => exact ih _ _ (monoFire x.left x.right x.deposit s t h)

theorem noFivePort {A : Type} [DecidableEq A] (dual : A → A) (di : Function.Injective dual)
    (gs : List (Gate A)) (out : A) (w : H → Finset A) (bank : Bank w) (row col : V → Finset A)
    (sides : ∀ g ∈ gs, dual g.left = g.right ∧ dual g.right = g.left)
    (rCold : ∀ i g, g ∈ gs → ¬(g.left ∈ row i ∧ g.right ∈ row i))
    (cCold : ∀ j g, g ∈ gs → ¬(g.left ∈ col j ∧ g.right ∈ col j))
    (root : ∀ i j, out ∉ row i ∪ col j)
    (R S : Finset V) (a b : V → A)
    (rr : ∀ i ∈ R, row i = {a i}) (ss : ∀ j ∈ S, col j = {b j})
    (ri ci : V → H) (rG : ∀ i, i ∉ R → row i = w (ri i)) (cG : ∀ i, i ∉ S → col i = w (ci i))
    (rep : ∀ i j, out ∈ run gs (row i ∪ col j) ↔ edge i j = true) : False := by
  refine noColdFive dual di w bank row col ?_ ?_ R S a b rr ss ri ci rG cG ?_
  · intro i j sub
    by_contra ne
    obtain ⟨k,h,n⟩ := incomparable i j ne
    have m := monoRun gs _ _ (Finset.union_subset_union sub (show col k ⊆ col k from fun _ h => h))
    have yes := (rep j k).mp (m ((rep i k).mpr h))
    rw [n] at yes
    contradiction
  · intro i j sub
    by_contra ne
    obtain ⟨k,h,n⟩ := incomparable i j ne
    have m := monoRun gs _ _ (Finset.union_subset_union (show row k ⊆ row k from fun _ h => h) sub)
    have yes := (rep k j).mp (m ((rep k i).mpr ((flipEdge k i).trans h)))
    rw [flipEdge k j,n] at yes
    contradiction
  · intro i j h
    exact cross gs (row i) (col j) out dual sides (rCold i) (cCold j) (root i j) ((rep i j).mpr h)
end CrownPair17394
