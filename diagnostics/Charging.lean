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

namespace CrownPrice19222
open CrownBank17394 CrownPair17394
abbrev G := Fin 4
def slot (i : V) : G := ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
def cross {A : Type} [DecidableEq A] (d : A → A) (s t : Finset A) := ∃ x ∈ s, d x ∈ t

theorem noCover {A : Type} [DecidableEq A] (d : A → A) (di : Function.Injective d)
    (w : H → Finset A) (bank : Bank w) (r c : V → Finset A)
    (aR : ∀ i, (∃ x, r i = {x}) ∨ ∃ k, r i = w k)
    (aC : ∀ i, (∃ x, c i = {x}) ∨ ∃ k, c i = w k)
    (exactly : ∀ i j, cross d (r i) (c j) ↔ edge i j = true) : False := by
  classical
  have inc : ∀ i j : V, i ≠ j → ∃ k : V, edge i k = true ∧ edge j k = false := by decide +kernel
  have sym : ∀ i j : V, edge i j = edge j i := by decide +kernel
  have row : ∀ i j, r i ⊆ r j → i = j := by
    intro i j h
    by_contra ne
    obtain ⟨k,a,b⟩ := inc i j ne
    obtain ⟨v,hv,dv⟩ := (exactly i k).mpr a
    have e := (exactly j k).mp ⟨v,h hv,dv⟩
    simp [b] at e
  have col : ∀ i j, c i ⊆ c j → i = j := by
    intro i j h
    by_contra ne
    obtain ⟨k,a,b⟩ := inc i j ne
    obtain ⟨v,hv,dv⟩ := (exactly k i).mpr ((sym k i).trans a)
    have e := (sym j k).trans ((exactly k j).mp ⟨v,hv,h dv⟩)
    simp [b] at e
  let R := Finset.univ.filter (fun i => ∃ x, r i = {x})
  let S := Finset.univ.filter (fun i => ∃ x, c i = {x})
  have split {v : V → Finset A} (av : ∀ i, (∃ x, v i = {x}) ∨ ∃ k, v i = w k)
      (x0 : A) : ∃ (a : V → A) (ix : V → H),
      (∀ i ∈ Finset.univ.filter (fun j => ∃ x, v j = {x}), v i = {a i}) ∧
      (∀ i, i ∉ Finset.univ.filter (fun j => ∃ x, v j = {x}) → v i = w (ix i)) := by
    let a (i : V) := if h : ∃ x, v i = {x} then h.choose else x0
    let ix (i : V) := if h : ∃ k, v i = w k then h.choose else (0 : H)
    refine ⟨a,ix,?_,?_⟩
    · intro i hi
      have h := (Finset.mem_filter.mp hi).2
      simpa [a,h] using h.choose_spec
    · intro i hi
      have no : ¬ ∃ x, v i = {x} := fun e => hi (by simp [e])
      have h := (av i).resolve_left no
      simpa [ix,h] using h.choose_spec
  have e01 : edge 0 1 = true := by decide
  obtain ⟨a0,_,_⟩ := (exactly 0 1).mpr e01
  obtain ⟨a,ri,ra,rg⟩ := split aR a0
  obtain ⟨b,ci,sa,cg⟩ := split aC a0
  exact noColdFive d di w bank r c row col R S a b ra sa ri ci rg cg (fun i j h => (exactly i j).mpr h)

/-- Two separately tagged families for a single four-crown cannot share a bank of five
binary unions.  Fold the same families into the two opposite orientations on eight vertices. -/
theorem localSix {A : Type} [DecidableEq A] (d : A → A) (di : Function.Injective d)
    (w : H → Finset A) (bank : Bank w) (r c : G → Finset A)
    (rA : ∀ i, (∃ x, r i = {x}) ∨ ∃ k, r i = w k)
    (cA : ∀ i, (∃ x, c i = {x}) ∨ ∃ k, c i = w k)
    (rr : ∀ i j, ¬ cross d (r i) (r j)) (cc : ∀ i j, ¬ cross d (c i) (c j))
    (rc : ∀ i j, cross d (r i) (c j) ↔ i ≠ j)
    (cr : ∀ i j, cross d (c i) (r j) ↔ i ≠ j) : False := by
  let R (i : V) := if i.val < 4 then r (slot i) else c (slot i)
  let C (i : V) := if i.val < 4 then c (slot i) else r (slot i)
  apply noCover d di w bank R C
  · intro i
    by_cases h : i.val < 4 <;> simp [R,h,rA,cA]
  · intro i
    by_cases h : i.val < 4 <;> simp [C,h,rA,cA]
  · have calcEdge : ∀ i j : V, edge i j = true ↔
        ((i.val < 4 ↔ j.val < 4) ∧ slot i ≠ slot j) := by decide +kernel
    intro i j
    rw [calcEdge]
    by_cases h : i.val < 4 <;> by_cases g : j.val < 4 <;>
      simp [R,C,h,g,rc,cr,rr,cc]
end CrownPrice19222
namespace CrownPrograms19222
variable {A B : Type} [DecidableEq A] [DecidableEq B]
def Free (L : List (Finset A)) (u : Finset A) := u.card ≤ 1 ∨ u ∈ L
inductive Program : List (Finset A) → Prop where
  | nil : Program []
  | add {L a b} : Program L → Free L a → Free L b → Program (L ++ [a ∪ b])

theorem Free.appendLeft {L K : List (Finset A)} {x} (h : Free L x) : Free (L ++ K) x :=
  h.imp_right List.mem_append_left
theorem Free.appendRight {L K : List (Finset A)} {x} (h : Free K x) : Free (L ++ K) x :=
  h.imp_right List.mem_append_right
theorem append {L K : List (Finset A)} (h : Program L) (k : Program K) : Program (L ++ K) := by
  induction k with
  | nil => simpa using h
  | add _ aa bb ih =>
    simpa only [List.append_assoc] using Program.add ih aa.appendRight bb.appendRight

structure View (A B : Type) [DecidableEq A] [DecidableEq B] where
  project : Finset A → Finset B
  join : ∀ a b, project (a ∪ b) = project a ∪ project b
  small : ∀ u, u.card ≤ 1 → (project u).card ≤ 1
  needed : Finset A → Prop
  down : ∀ u v, u ⊆ v → needed v → needed u
noncomputable def View.pay (v : View A B) (u : Finset A) : Bool := by
  classical
  exact decide (v.needed u ∧ 1 < (v.project u).card)
noncomputable def View.trace (v : View A B) (L : List (Finset A)) :=
  (L.filter v.pay).map v.project

theorem View.repr (v : View A B) {L : List (Finset A)} {u} (use : Free L u)
    (need : v.needed u) : Free (v.trace L) (v.project u) := by
  classical
  by_cases tiny : (v.project u).card ≤ 1
  · exact Or.inl tiny
  · obtain h|h := use
    · exact (tiny (v.small u h)).elim
    · exact Or.inr (List.mem_map_of_mem (List.mem_filter.mpr ⟨h,by simp [View.pay,need,Nat.lt_of_not_ge tiny]⟩))

theorem View.program (v : View A B) {L : List (Finset A)} (good : Program L) : Program (v.trace L) := by
  classical
  induction good with
  | nil => simpa [View.trace] using (@Program.nil B _)
  | @add L a b old aa bb ih =>
    by_cases h : v.pay (a ∪ b) = true
    · have take : v.needed (a∪b) := ((of_decide_eq_true h) : v.needed (a∪b) ∧ _).1
      have u := v.repr aa (v.down a (a∪b) Finset.subset_union_left take)
      have z := v.repr bb (v.down b (a∪b) Finset.subset_union_right take)
      have ok := Program.add ih u z
      simpa [View.trace,List.filter_append,h,v.join] using ok
    · simpa [View.trace,List.filter_append,h] using ih

theorem View.length (v : View A B) (L : List (Finset A)) : (v.trace L).length = L.countP v.pay := by
  classical
  simp [View.trace,List.length_filter]

theorem total (vs : Fin 4 → View A B) (L : List (Finset A))
    (unique : ∀ u ∈ L, ∀ i j, (vs i).pay u = true → (vs j).pay u = true → i = j) :
    ∑ i, ((vs i).trace L).length ≤ L.length := by
  classical
  simp only [View.length]
  induction L with
  | nil => simp
  | cons a L ih =>
    have rec := ih (fun u hu => unique u (List.mem_cons_of_mem _ hu))
    have head : ((Finset.univ : Finset (Fin 4)).filter (fun i => (vs i).pay a = true)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      exact unique a List.mem_cons_self i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    have cost : (∑ i : Fin 4, if (vs i).pay a then 1 else 0) ≤ 1 := by
      simpa only [Finset.sum_boole] using head
    simp only [List.countP_cons,List.length_cons,Finset.sum_add_distrib]
    omega
end CrownPrograms19222

namespace CrownPrograms19222
open CrownBank17394 CrownPrice19222
variable {A B : Type} [DecidableEq A] [DecidableEq B]

theorem atIndex {L : List (Finset A)} (ok : Program L) {j : Nat} {u : Finset A}
    (atJ : L[j]? = some u) : ∃ a b, u = a∪b ∧ Free (L.take j) a ∧ Free (L.take j) b := by
  induction ok with
  | nil => simp at atJ
  | @add L a b old ha hb ih =>
    by_cases h : j < L.length
    · rw [List.getElem?_append_left h] at atJ
      obtain ⟨x,y,eq,xa,ya⟩ := ih atJ
      have cut : (L++[a∪b]).take j = L.take j := by simp [List.take_append, Nat.sub_eq_zero_of_le (Nat.le_of_lt h)]
      exact ⟨x,y,eq,cut ▸ xa,cut ▸ ya⟩
    · have le : j < (L ++ [a∪b]).length := (List.getElem?_eq_some_iff.mp atJ).1
      have je : j = L.length := by simp at le; omega
      subst j
      have eq : a∪b = u := by simpa using atJ
      exact ⟨a,b,eq.symm,by simpa using ha,by simpa using hb⟩

def wordAt (L : List (Finset A)) (j : H) : Finset A := L.getD j.val ∅
theorem smallBank {L : List (Finset A)} (ok : Program L) : Bank (wordAt L) := by
  intro j
  by_cases h : j.val < L.length
  · have ax : L[j.val]? = some L[j.val] := List.getElem?_eq_getElem h
    obtain ⟨a,b,eq,ha,hb⟩ := atIndex ok ax
    have get (v) (m : Free (L.take j.val) v) : Source (wordAt L) j v := by
      rcases m with tiny|mem
      · exact Or.inl tiny
      · obtain ⟨i,hi,iv⟩ := List.mem_iff_getElem.mp mem
        have lt : i < j.val := by simpa [List.length_take,Nat.min_eq_left h.le] using hi
        let k : H := ⟨i,lt.trans j.isLt⟩
        refine Or.inr ⟨k,lt,?_⟩
        change v = L.getD i ∅
        rw [List.getD_eq_getElem _ _ ((lt.trans h))]
        simpa using iv.symm
    refine ⟨a,b,get a ha,get b hb,?_⟩
    simpa [wordAt,List.getD_eq_getElem _ _ h] using eq
  · have z : wordAt L j = ∅ := List.getD_eq_default _ _ (Nat.le_of_not_lt h)
    exact ⟨∅,∅,Or.inl (by simp),Or.inl (by simp),by simpa using z⟩

theorem encode {L : List (Finset A)} (len : L.length ≤ 5) {v : Finset A}
    (mem : Free L v) (nonempty : v.Nonempty) :
    (∃ x, v = {x}) ∨ ∃ k : H, v = wordAt L k := by
  rcases mem with small|inL
  · exact Or.inl (Finset.card_eq_one.mp (by have := Finset.card_pos.mpr nonempty; omega))
  · obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp inL
    exact Or.inr ⟨⟨i,by omega⟩,by simpa [wordAt,List.getD_eq_getElem _ _ hi] using eq.symm⟩

theorem price {L : List (Finset A)} (ok : Program L) (d : B → B) (di : Function.Injective d)
    (rs cs : Fin 4 → View A B) (r c : Fin 4 → G → Finset A)
    (rAvail : ∀ i j, Free L (r i j)) (cAvail : ∀ i j, Free L (c i j))
    (rNeed : ∀ i j, (rs i).needed (r i j)) (cNeed : ∀ i j, (cs i).needed (c i j))
    (rUniq : ∀ u ∈ L, ∀ i j, (rs i).pay u = true → (rs j).pay u = true → i = j)
    (cUniq : ∀ u ∈ L, ∀ i j, (cs i).pay u = true → (cs j).pay u = true → i = j)
    (rr : ∀ i j k, ¬ cross d ((rs i).project (r i j)) ((rs i).project (r i k)))
    (cc : ∀ i j k, ¬ cross d ((cs i).project (c i j)) ((cs i).project (c i k)))
    (rc : ∀ i j k, cross d ((rs i).project (r i j)) ((cs i).project (c i k)) ↔ j ≠ k)
    (cr : ∀ i j k, cross d ((cs i).project (c i j)) ((rs i).project (r i k)) ↔ j ≠ k) :
    12 ≤ L.length := by
  classical
  have localCost (i : Fin 4) : 6 ≤ ((rs i).trace L).length + ((cs i).trace L).length := by
    let T := (rs i).trace L ++ (cs i).trace L
    by_contra! low
    have len : T.length ≤ 5 := by simp [T]; omega
    have prog : Program T := append ((rs i).program ok) ((cs i).program ok)
    have other (j : G) : ∃ k : G, j ≠ k := by exact (by decide : ∀ j : G, ∃ k : G, j ≠ k) j
    apply localSix d di (wordAt T) (smallBank prog) _ _ _ _ (rr i) (cc i) (rc i) (cr i)
    · intro j
      obtain ⟨k,ne⟩ := other j
      obtain ⟨v,hv,_⟩ := (rc i j k).mpr ne
      exact encode len (Free.appendLeft ((rs i).repr (rAvail i j) (rNeed i j))) ⟨v,hv⟩
    · intro j
      obtain ⟨k,ne⟩ := other j
      obtain ⟨v,hv,_⟩ := (cr i j k).mpr ne
      exact encode len (Free.appendRight ((cs i).repr (cAvail i j) (cNeed i j))) ⟨v,hv⟩
  have allCost := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => localCost i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at allCost
  have A := total rs L rUniq
  have B := total cs L cUniq
  omega
end CrownPrograms19222
