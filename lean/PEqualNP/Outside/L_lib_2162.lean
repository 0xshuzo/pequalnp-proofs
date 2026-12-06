import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2162_aux

def rank {m : Nat} (S : Finset (Fin m)) : Nat :=
  S.sum (fun i => Nat.choose i.val ((S.filter (fun y => y ≤ i)).card))

def raise {m : Nat} (S : Finset (Fin m)) : Finset (Fin (m+1)) :=
  S.map Fin.castSuccEmb

theorem card_raise {m : Nat} (S : Finset (Fin m)) : (raise S).card=S.card := Finset.card_map _

theorem rank_raise {m : Nat} (S : Finset (Fin m)) : rank (raise S)=rank S := by
  unfold rank raise
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i hi
  have h : (S.map Fin.castSuccEmb).filter (fun y => y ≤ Fin.castSuccEmb i) =
      (S.filter (fun y => y ≤ i)).map Fin.castSuccEmb := by
    ext y
    simp only [Finset.mem_filter,Finset.mem_map]
    constructor
    · rintro ⟨⟨a,ha,rfl⟩,hb⟩
      exact ⟨a,⟨ha,hb⟩,rfl⟩
    · rintro ⟨a,⟨ha,hb⟩,rfl⟩
      exact ⟨⟨a,ha,rfl⟩,hb⟩
  rw [h,Finset.card_map]
  rfl

theorem not_last_raise {m : Nat} (S : Finset (Fin m)) : Fin.last m ∉ raise S := by
  intro h
  obtain ⟨a,_,he⟩ := Finset.mem_map.mp h
  have hh : a.val=m := congrArg Fin.val he
  exact (Nat.ne_of_lt a.isLt) hh

theorem rank_push {m : Nat} (S : Finset (Fin m)) :
    rank (insert (Fin.last m) (raise S)) = Nat.choose m (S.card+1)+rank S := by
  unfold rank
  rw [Finset.sum_insert (not_last_raise S)]
  have ht : ((insert (Fin.last m) (raise S)).filter (fun y => y ≤ Fin.last m)) =
      insert (Fin.last m) (raise S) := by simp [Fin.le_last]
  rw [ht,Finset.card_insert_of_notMem (not_last_raise S),card_raise]
  change Nat.choose m (S.card+1) + _ = _
  congr 1
  change _ = rank S
  rw [← rank_raise S]
  apply Finset.sum_congr rfl
  intro i hi
  have hl : ¬ Fin.last m ≤ i := fun h => not_last_raise S ((le_antisymm (Fin.le_last i) h) ▸ hi)
  rw [Finset.filter_insert,if_neg hl]

theorem raise_onto {m : Nat} (S : Finset (Fin (m+1))) (h : Fin.last m ∉ S) :
    ∃ T : Finset (Fin m), raise T=S := by
  let T := Finset.univ.filter (fun i : Fin m => i.castSucc∈S)
  refine ⟨T,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    exact (Finset.mem_filter.mp hi).2
  · intro hx
    have hh : x.val < m := by
      have he : x.val ≠ m := fun he => h ((Fin.ext he : x=Fin.last m) ▸ hx)
      have hb := x.isLt
      omega
    exact Finset.mem_map.mpr ⟨⟨x.val,hh⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,Fin.ext rfl⟩

theorem lower_onto {m : Nat} (S : Finset (Fin (m+1))) (h : Fin.last m ∈ S) :
    ∃ T : Finset (Fin m), insert (Fin.last m) (raise T)=S := by
  obtain ⟨T,hT⟩ := raise_onto (S.erase (Fin.last m)) (by simp)
  exact ⟨T,by rw [hT,Finset.insert_erase h]⟩

theorem rank_bound {m : Nat} (S : Finset (Fin m)) : rank S < Nat.choose m S.card := by
  induction m with
  | zero =>
    have he : S=∅ := Finset.eq_empty_of_isEmpty S
    simp [he,rank]
  | succ m ih =>
    by_cases h : Fin.last m∈S
    · obtain ⟨T,rfl⟩ := lower_onto S h
      rw [rank_push,Finset.card_insert_of_notMem (not_last_raise T),card_raise]
      change Nat.choose m (T.card+1)+rank T < Nat.choose (m+1) (T.card+1)
      rw [Nat.choose_succ_succ']
      have hC := ih T
      omega
    · obtain ⟨T,rfl⟩ := raise_onto S h
      rw [rank_raise,card_raise]
      exact (ih T).trans_le (Nat.choose_le_choose T.card (Nat.le_succ m))

theorem rank_exists (m r a : Nat) (ha : a < Nat.choose m r) :
    ∃ S : Finset (Fin m), S.card=r ∧ rank S=a := by
  induction m generalizing r a with
  | zero =>
    cases r with
    | zero =>
      have he : a=0 := by simpa using ha
      exact ⟨∅,by simp,by simp [rank,he]⟩
    | succ r => simp at ha
  | succ m ih =>
    cases r with
    | zero =>
      have he : a=0 := by simpa using ha
      exact ⟨∅,by simp,by simp [rank,he]⟩
    | succ r =>
      by_cases hh : a < Nat.choose m (r+1)
      · obtain ⟨S,hS,hr⟩ := ih (r+1) a hh
        exact ⟨raise S,by simpa [raise] using hS,by rwa [rank_raise]⟩
      · rw [Nat.choose_succ_succ'] at ha
        have ha' : a - Nat.choose m (r+1) < Nat.choose m r := by omega
        obtain ⟨S,hS,hr⟩ := ih r _ ha'
        refine ⟨insert (Fin.last m) (raise S),?_,?_⟩
        · simp [Finset.card_insert_of_notMem (not_last_raise S),raise,hS]
        · rw [rank_push,hS,hr]
          omega

theorem rank_injective (m r : Nat) :
    Function.Injective (fun S : {S : Finset (Fin m) // S.card=r} => rank S.val) := by
  induction m generalizing r with
  | zero =>
    intro x y _
    exact Subtype.ext ((Finset.eq_empty_of_isEmpty x.val).trans (Finset.eq_empty_of_isEmpty y.val).symm)
  | succ m ih =>
    rintro ⟨S,hS⟩ ⟨T,hT⟩ he
    apply Subtype.ext
    by_cases hs : Fin.last m∈S <;> by_cases ht : Fin.last m∈T
    · obtain ⟨A,rfl⟩ := lower_onto S hs
      obtain ⟨B,rfl⟩ := lower_onto T ht
      change rank (insert _ (raise A))=rank (insert _ (raise B)) at he
      rw [rank_push,rank_push] at he
      have hEq : A.card=B.card := by
        rw [Finset.card_insert_of_notMem (not_last_raise A),card_raise] at hS
        rw [Finset.card_insert_of_notMem (not_last_raise B),card_raise] at hT
        omega
      rw [← hEq] at he
      have hAB : (⟨A,rfl⟩ : {S : Finset (Fin m) // S.card=A.card})=⟨B,hEq.symm⟩ :=
        ih A.card (show rank A=rank B by omega)
      have he' : A=B := congrArg Subtype.val hAB
      exact congrArg (fun U => insert (Fin.last m) (raise U)) he'
    · obtain ⟨A,rfl⟩ := lower_onto S hs
      obtain ⟨B,rfl⟩ := raise_onto T ht
      change rank (insert _ (raise A))=rank (raise B) at he
      rw [rank_push,rank_raise] at he
      rw [Finset.card_insert_of_notMem (not_last_raise A),card_raise] at hS
      rw [card_raise] at hT
      rw [hS] at he
      have hb := rank_bound B
      rw [hT] at hb
      omega
    · obtain ⟨A,rfl⟩ := raise_onto S hs
      obtain ⟨B,rfl⟩ := lower_onto T ht
      change rank (raise A)=rank (insert _ (raise B)) at he
      rw [rank_raise,rank_push] at he
      rw [Finset.card_insert_of_notMem (not_last_raise B),card_raise] at hT
      rw [card_raise] at hS
      rw [hT] at he
      have ha := rank_bound A
      rw [hS] at ha
      omega
    · obtain ⟨A,rfl⟩ := raise_onto S hs
      obtain ⟨B,rfl⟩ := raise_onto T ht
      change rank (raise A)=rank (raise B) at he
      rw [rank_raise,rank_raise] at he
      rw [card_raise] at hS hT
      have hAB : (⟨A,hS⟩ : {S : Finset (Fin m) // S.card=r})=⟨B,hT⟩ := ih r he
      have e : A=B := congrArg Subtype.val hAB
      exact congrArg raise e

theorem greedy (m r a : Nat) (ha : a < Nat.choose m (r+1)) :
    ∃ i < m, r ≤ i ∧ Nat.choose i (r+1) ≤ a ∧ a - Nat.choose i (r+1) < Nat.choose i r := by
  have hr : r < m := by
    by_contra! h
    have hz := Nat.choose_eq_zero_of_lt (show m < r+1 by omega)
    omega
  let S := (Finset.range m).filter (fun i => Nat.choose i (r+1) ≤ a)
  have hR : r∈S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr,
    by rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self r)]; exact Nat.zero_le _⟩
  let i := S.max' ⟨r,hR⟩
  have hi : i∈S := S.max'_mem _
  obtain ⟨hM,hA⟩ := Finset.mem_filter.mp hi
  have hIm := Finset.mem_range.mp hM
  refine ⟨i,hIm,S.le_max' _ hR,hA,?_⟩
  have hNext : a < Nat.choose (i+1) (r+1) := by
    by_cases h : i+1=m
    · rwa [h]
    · by_contra! hn
      have hI : i+1∈S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hn⟩
      have hc := S.le_max' _ hI
      omega
  rw [Nat.choose_succ_succ'] at hNext
  omega

def largest (P : Nat → Bool) (n a : Nat) : Nat :=
  match n with
  | 0 => a
  | n+1 =>
    let h := 2^n
    if P (a+h) then largest P n (a+h) else largest P n a

theorem largest_spec (P : Nat → Bool) (hP : ∀ a b, a≤b → P b=true → P a=true)
    (n a : Nat) (ha : P a=true) :
    let v := largest P n a
    a ≤ v ∧ v < a+2^n ∧ P v=true ∧ ∀ i : Nat, a ≤ i → i < a+2^n → P i=true → i ≤ v := by
  induction n generalizing a with
  | zero => simp [largest,ha]; exact fun _ _ h _ => h
  | succ n ih =>
    dsimp only [largest]
    have hp : 2^(n+1)=2^n+2^n := by rw [pow_succ]; omega
    rw [hp]
    by_cases h : P (a+2^n)=true
    · rw [if_pos h]
      obtain ⟨hl,hr,hb,hs⟩ := ih (a+2^n) h
      refine ⟨by omega,by omega,hb,fun i hi' hi'' hh => ?_⟩
      by_cases hq : i<a+2^n
      · omega
      · exact hs i (by omega) (by omega) hh
    · rw [if_neg h]
      obtain ⟨hl,hr,hb,hs⟩ := ih a ha
      refine ⟨hl,by omega,hb,fun i hi' _ hh => ?_⟩
      have he : i<a+2^n := by
        by_contra! hn
        exact h (hP _ _ hn hh)
      exact hs i hi' he hh

theorem colex_search (k r a : Nat) (ha : a < Nat.choose (2^k) (r+1)) :
    let i := largest (fun j => decide (Nat.choose j (r+1)≤a)) k 0
    i < 2^k ∧ r ≤ i ∧ Nat.choose i (r+1)≤a ∧ a-Nat.choose i (r+1)<Nat.choose i r := by
  let P (j : Nat) : Bool := decide (Nat.choose j (r+1)≤a)
  have hp (u v : Nat) (h : u≤v) (hv : P v=true) : P u=true :=
    decide_eq_true ((Nat.choose_le_choose (r+1) h).trans (of_decide_eq_true hv))
  have h0 : P 0=true := by simp [P]
  let i := largest P k 0
  obtain ⟨_,hI,hPi,hMax⟩ := largest_spec P hp k 0 h0
  have hi : i<2^k := by simpa [i] using hI
  have hr : r<2^k := by
    by_contra! h
    have hz := Nat.choose_eq_zero_of_lt (show 2^k<r+1 by omega)
    omega
  have hPr : P r=true := decide_eq_true (by rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self r)]; omega)
  have hr' : r ≤ i := hMax r (Nat.zero_le _) (by simpa using hr) hPr
  have hNext : a < Nat.choose (i+1) (r+1) := by
    by_cases h : i+1=2^k
    · rwa [h]
    · by_contra! h'
      have hm := hMax (i+1) (Nat.zero_le _) (by simp; omega) (decide_eq_true h')
      omega
  have he : Nat.choose i (r+1)≤a := of_decide_eq_true hPi
  change i<2^k ∧ r ≤ i ∧ Nat.choose i (r+1)≤a ∧ a-Nat.choose i (r+1)<Nat.choose i r
  refine ⟨hi,hr',he,?_⟩
  rw [Nat.choose_succ_succ'] at hNext
  omega

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

structure Source (X : Type) where
  width : Nat
  input : X → List Bool
  length_eq : ∀ x, (input x).length=width

def feed (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]

def exec (G : List Gate) (w : List Bool) : List Bool := (Circuit.mk G 0).wires w

theorem exec_cons (g : Gate) (G : List Gate) (w : List Bool) :
    exec (g::G) w = exec G (feed w g) := rfl

theorem exec_app (G H : List Gate) (w : List Bool) : exec (G++H) w=exec H (exec G w) := by
  simp [exec,Circuit.wires,List.foldl_append]

theorem exec_len (G : List Gate) (w : List Bool) : (exec G w).length=w.length+G.length := by
  induction G generalizing w with
  | nil => simp [exec,Circuit.wires]
  | cons a G ih => rw [exec_cons,ih]; simp [feed]; omega

theorem exec_keep (G : List Gate) (w : List Bool) (i : Nat) (hi : i<w.length) :
    (exec G w).getD i false=w.getD i false := by
  induction G generalizing w with
  | nil => rfl
  | cons a G ih =>
    rw [exec_cons,ih _ (by simp [feed]; omega)]
    exact List.getD_append _ _ _ _ hi

theorem exec_new (G : List Gate) (w : List Bool) (g : Gate) :
    (exec (G++[g]) w).getD (w.length+G.length) false =
      g.op.eval (g.inputs.map (fun i => (exec G w).getD i false)) := by
  rw [exec_app,← exec_len]
  simp [exec,Circuit.wires]

def Good (n : Nat) (G : List Gate) : Prop :=
  FanInTwo ⟨G,0⟩ ∧ ReadsBack n ⟨G,0⟩

theorem good_nil (n : Nat) : Good n [] := by simp [Good,FanInTwo,ReadsBack]

theorem good_push {n : Nat} {G : List Gate} (hG : Good n G) (g : Gate)
    (ho : g.op=.and ∨ g.op=.or ∨ g.op=.not) (hh : g.inputs.length≤2)
    (hR : ∀ i∈g.inputs, i<n+G.length) : Good n (G++[g]) := by
  constructor
  · intro a ha
    rcases List.mem_append.mp ha with he|he
    · exact hG.1 a he
    · obtain rfl := List.mem_singleton.mp he
      exact ⟨by simpa using ho,hh⟩
  · intro j hj i hi
    change i∈((G++[g]).getD j ⟨.or,[]⟩).inputs at hi
    by_cases hz : j<G.length
    · rw [List.getD_append _ _ _ _ hz] at hi
      exact hG.2 j hz i hi
    · change j<(G++[g]).length at hj
      have he : j=G.length := by simp only [List.length_append,List.length_singleton] at hj; omega
      subst j
      simp at hi
      exact hR i hi

def Has {X : Type} (S : Source X) (G : List Gate) (f : X → Bool) : Prop :=
  ∃ u < S.width+G.length, ∀ x, (exec G (S.input x)).getD u false=f x

theorem has_congr {X : Type} {S : Source X} {G : List Gate} {f g : X → Bool}
    (h : Has S G f) (e : ∀ i, f i=g i) : Has S G g := (funext e) ▸ h

theorem has_keep {X : Type} {S : Source X} {G H : List Gate} {f : X → Bool}
    (hp : G <+: H) (hf : Has S G f) : Has S H f := by
  obtain ⟨R,rfl⟩ := hp
  obtain ⟨i,hi,he⟩ := hf
  refine ⟨i,by simp only [List.length_append]; omega,fun x => ?_⟩
  rw [exec_app,exec_keep R _ _ (by simpa only [exec_len,S.length_eq] using hi),he]

structure Grow (n : Nat) (G H : List Gate) (a : Nat) : Prop where
  chain : G <+: H
  good : Good n H
  size : H.length≤G.length+a

theorem grow_id {n : Nat} {G : List Gate} (h : Good n G) : Grow n G G 0 :=
  ⟨List.prefix_rfl,h,by simp⟩

theorem grow_le {n : Nat} {G H : List Gate} {a b : Nat} (h : Grow n G H a) (hle : a≤b) : Grow n G H b :=
  ⟨h.chain,h.good,h.size.trans (Nat.add_le_add_left hle _)⟩

theorem grow_chain {n : Nat} {G H J : List Gate} {a b : Nat}
    (h : Grow n G H a) (h' : Grow n H J b) : Grow n G J (a+b) :=
  ⟨h.chain.trans h'.chain,h'.good,by have := h.size; have := h'.size; omega⟩

theorem map_has {X : Type} (S : Source X) (G : List Gate) (Q : List (X→Bool))
    (h : ∀ f∈Q, Has S G f) :
    ∃ T : List Nat, T.length=Q.length ∧ (∀ i∈T, i<S.width+G.length) ∧
      ∀ x, T.map (fun i => (exec G (S.input x)).getD i false) = Q.map (fun f => f x) := by
  induction Q with
  | nil => exact ⟨[],rfl,by simp,by simp⟩
  | cons f Q ih =>
    obtain ⟨i,hi,he⟩ := h f List.mem_cons_self
    obtain ⟨T,hT,hR,hX⟩ := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    refine ⟨i::T,by simp [hT],?_,fun x => by simp only [List.map_cons,he x,hX x]⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hh
    · exact hi
    · exact hR j hh

theorem add_op {X : Type} {S : Source X} {G : List Gate} (hG : Good S.width G)
    (p : GateOp) (hp : p=.and ∨ p=.or ∨ p=.not) (L : List (X→Bool)) (hl : L.length≤2)
    (hf : ∀ f∈L, Has S G f) :
    ∃ H, Grow S.width G H 1 ∧ Has S H (fun x => p.eval (L.map (fun f => f x))) := by
  obtain ⟨T,hlen,hT,he⟩ := map_has S G L hf
  let g : Gate := ⟨p,T⟩
  refine ⟨G++[g],⟨⟨[g],rfl⟩,good_push hG g hp (by simpa [g,hlen] using hl) hT,by simp⟩,
    S.width+G.length,by simp,fun x => ?_⟩
  have h := exec_new G (S.input x) g
  rw [S.length_eq] at h
  rw [h]
  change p.eval _ = _
  rw [he]

def both (p a b : Bool) : Bool := if p then a && b else a || b

theorem add_bin {X : Type} {S : Source X} {G : List Gate} {f g : X→Bool}
    (hG : Good S.width G) (p : Bool) (hf : Has S G f) (hg : Has S G g) :
    ∃ H, Grow S.width G H 1 ∧ Has S H (fun x => both p (f x) (g x)) := by
  have hh := add_op hG (if p then .and else .or) (by cases p <;> simp) [f,g] (by simp)
    (by intro u hu; simp at hu; rcases hu with rfl|rfl <;> assumption)
  cases p <;> simpa [both,GateOp.eval] using hh

theorem add_not {X : Type} {S : Source X} {G : List Gate} {f : X→Bool}
    (hG : Good S.width G) (hf : Has S G f) :
    ∃ H, Grow S.width G H 1 ∧ Has S H (fun x => !(f x)) := by
  simpa [GateOp.eval] using add_op hG .not (Or.inr (Or.inr rfl)) [f] (by simp)
    (by intro u hu; obtain rfl := List.mem_singleton.mp hu; exact hf)

theorem add_const {X : Type} {S : Source X} {G : List Gate} (hG : Good S.width G) (b : Bool) :
    ∃ H, Grow S.width G H 1 ∧ Has S H (fun _ => b) := by
  have hh := add_op hG (if b then .and else .or) (by cases b <;> simp) [] (by simp) (by simp)
  cases b <;> simpa [GateOp.eval] using hh

def HasVec {X : Type} (S : Source X) (G : List Gate) (V : List (X→Bool)) : Prop :=
  ∀ f∈V, Has S G f

theorem vec_keep {X : Type} {S : Source X} {G H : List Gate} {V : List (X→Bool)}
    (hp : G <+: H) (hv : HasVec S G V) : HasVec S H V :=
  fun f hf => has_keep hp (hv f hf)

theorem vec_from {X : Type} {S : Source X} {G : List Gate} {V : List (X→Bool)} {f : X→Bool}
    (hs : Has S G f) (hv : HasVec S G V) : HasVec S G (f::V) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl|h
  · exact hs
  · exact hv u h

def wordValue : List Bool → Nat
  | [] => 0
  | x::xs => x.toNat + 2*wordValue xs

def vValue {X : Type} (V : List (X→Bool)) (x : X) : Nat := wordValue (V.map (fun f => f x))

theorem word_value_lt (w : List Bool) : wordValue w<2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [wordValue,List.length_cons,pow_succ]
    cases b <;> simp [Bool.toNat] <;> omega

theorem word_value_inj (xs ys : List Bool) (h : xs.length=ys.length) (he : wordValue xs=wordValue ys) :
    xs=ys := by
  induction xs generalizing ys with
  | nil => exact (List.length_eq_zero_iff.mp h.symm).symm
  | cons b xs ih =>
    cases ys with
    | nil => simp at h
    | cons c ys =>
      have eq := congrArg (fun t : Nat => t % 2) he
      have hb : b=c := by cases b <;> cases c <;> simp [wordValue,Bool.toNat] at *
      subst c
      congr 1
      apply ih _ (by simpa using h)
      simp only [wordValue] at he
      omega

def addCell (a b c : Bool) : Bool × Bool :=
  (Bool.xor (Bool.xor a b) c, (a&&b) || (c&&(a||b)))

theorem addCell_value (a b c : Bool) :
    (addCell a b c).1.toNat+2*(addCell a b c).2.toNat=a.toNat+b.toNat+c.toNat := by
  revert a b c
  decide +kernel

theorem add_xor {X : Type} {S : Source X} {G : List Gate} {f g : X→Bool}
    (hG : Good S.width G) (hf : Has S G f) (hg : Has S G g) :
    ∃ H, Grow S.width G H 4 ∧ Has S H (fun x => Bool.xor (f x) (g x)) := by
  obtain ⟨A,hA,h₁⟩ := add_bin hG false hf hg
  obtain ⟨B,hB,h₂⟩ := add_bin hA.good true (has_keep hA.chain hf) (has_keep hA.chain hg)
  obtain ⟨C,hC,h₃⟩ := add_not hB.good h₂
  obtain ⟨D,hD,h₄⟩ := add_bin hC.good true (has_keep (hB.chain.trans hC.chain) h₁) h₃
  exact ⟨D,grow_chain (grow_chain (grow_chain hA hB) hC) hD,has_congr h₄ (fun x => by
    cases f x <;> cases g x <;> rfl)⟩

theorem compile_cell {X : Type} {S : Source X} {G : List Gate} {a b c : X→Bool}
    (hG : Good S.width G) (ha : Has S G a) (hb : Has S G b) (hc : Has S G c) :
    ∃ H, Grow S.width G H 12 ∧ Has S H (fun x => (addCell (a x) (b x) (c x)).1) ∧
      Has S H (fun x => (addCell (a x) (b x) (c x)).2) := by
  obtain ⟨A,hA,h₁⟩ := add_xor hG ha hb
  obtain ⟨B,hB,h₂⟩ := add_xor hA.good h₁ (has_keep hA.chain hc)
  have AB := hA.chain.trans hB.chain
  obtain ⟨C,hC,h₃⟩ := add_bin hB.good true (has_keep AB ha) (has_keep AB hb)
  have BC := AB.trans hC.chain
  obtain ⟨D,hD,h₄⟩ := add_bin hC.good false (has_keep BC ha) (has_keep BC hb)
  obtain ⟨E,hE,h₅⟩ := add_bin hD.good true (has_keep (BC.trans hD.chain) hc) h₄
  obtain ⟨F,hF,h₆⟩ := add_bin hE.good false (has_keep (hD.chain.trans hE.chain) h₃) h₅
  have hTot := grow_chain (grow_chain (grow_chain (grow_chain (grow_chain hA hB) hC) hD) hE) hF
  exact ⟨F,hTot,has_keep (((hC.chain.trans hD.chain).trans hE.chain).trans hF.chain) h₂,h₆⟩

def addVec {X : Type} : List (X→Bool) → List (X→Bool) → (X→Bool) → List (X→Bool)×(X→Bool)
  | a::as,b::bs,c =>
    let p := addVec as bs (fun x => (addCell (a x) (b x) (c x)).2)
    ((fun x => (addCell (a x) (b x) (c x)).1)::p.1,p.2)
  | _,_,c => ([],c)

theorem addVec_length {X : Type} (A B : List (X→Bool)) (c : X→Bool) (h : A.length=B.length) :
    (addVec A B c).1.length=A.length := by
  induction A generalizing B c with
  | nil => simp [addVec]
  | cons a A ih =>
    cases B with
    | nil => simp at h
    | cons b B => simp [addVec,ih _ _ (by simpa using h)]

theorem addVec_value {X : Type} (A B : List (X→Bool)) (c : X→Bool) (h : A.length=B.length) (x : X) :
    vValue (addVec A B c).1 x + 2^A.length*((addVec A B c).2 x).toNat =
      vValue A x + vValue B x + (c x).toNat := by
  induction A generalizing B c with
  | nil =>
    have he : B=[] := List.length_eq_zero_iff.mp h.symm
    simp [he,addVec,vValue,wordValue]
  | cons a A ih =>
    cases B with
    | nil => simp at h
    | cons b B =>
      have hB : A.length=B.length := by simpa using h
      let c' := fun x => (addCell (a x) (b x) (c x)).2
      have hp := ih B c' hB
      have hc := addCell_value (a x) (b x) (c x)
      change (addCell (a x) (b x) (c x)).1.toNat + 2*vValue (addVec A B c').1 x +
        2^(A.length+1)*((addVec A B c').2 x).toNat =
          ((a x).toNat+2*vValue A x)+((b x).toNat+2*vValue B x)+(c x).toNat
      rw [pow_succ]
      change (addCell (a x) (b x) (c x)).1.toNat+2*(c' x).toNat=_ at hc
      linarith

theorem addVec_compile {X : Type} {S : Source X} {G : List Gate}
    (A B : List (X→Bool)) (c : X→Bool) (h : A.length=B.length)
    (hG : Good S.width G) (hA : HasVec S G A) (hB : HasVec S G B) (hc : Has S G c) :
    ∃ H, Grow S.width G H (12*A.length) ∧ HasVec S H (addVec A B c).1 ∧ Has S H (addVec A B c).2 := by
  induction A generalizing B c G with
  | nil =>
    exact ⟨G,by simpa using grow_id hG,by simp [addVec,HasVec],hc⟩
  | cons a A ih =>
    cases B with
    | nil => simp at h
    | cons b B =>
      obtain ⟨H,hH,hs,hc'⟩ := compile_cell hG (hA a List.mem_cons_self) (hB b List.mem_cons_self) hc
      obtain ⟨J,hJ,hs',hc''⟩ := ih B _ (by simpa using h) hH.good
        (vec_keep hH.chain (fun f hf => hA f (List.mem_cons_of_mem _ hf)))
        (vec_keep hH.chain (fun f hf => hB f (List.mem_cons_of_mem _ hf))) hc'
      refine ⟨J,?_,vec_from (has_keep hJ.chain hs) hs',hc''⟩
      apply grow_le (grow_chain hH hJ)
      simp only [List.length_cons,Nat.mul_succ]
      omega

theorem word_append (a b : List Bool) :
    wordValue (a++b) = wordValue a + 2^a.length*wordValue b := by
  induction a with
  | nil => simp [wordValue]
  | cons v a ih =>
    simp only [List.cons_append,wordValue,ih,List.length_cons,pow_succ]
    ring

theorem word_take (a : List Bool) (i : Nat) (h : i≤a.length) :
    wordValue (a.take i) = wordValue a % 2^i := by
  have ht : (a.take i).length=i := by simp [List.length_take,Nat.min_eq_left h]
  have hv := word_value_lt (a.take i)
  rw [ht] at hv
  conv_rhs =>
    rw [← List.take_append_drop i a,word_append,ht]
  simp [Nat.mod_eq_of_lt hv]

theorem vValue_len_lt {X : Type} (A : List (X→Bool)) (x : X) : vValue A x<2^A.length := by
  simpa [vValue] using word_value_lt (A.map (· x))

theorem vValue_take {X : Type} (A : List (X→Bool)) (i : Nat) (h : i≤A.length) (x : X) :
    vValue (A.take i) x = vValue A x % 2^i := by
  simpa [vValue,List.map_take] using word_take (A.map (· x)) i (by simpa using h)

def zeros {X : Type} (n : Nat) : List (X→Bool) := List.replicate n (fun _ => false)

theorem zeros_value {X : Type} (n : Nat) (x : X) : vValue (zeros n) x=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 0+2*vValue (zeros n) x=0
    rw [ih]

theorem zeros_has {X : Type} {S : Source X} {G : List Gate}
    (hz : Has S G (fun _ => false)) (k : Nat) : HasVec S G (zeros k) := by
  intro f hf
  have he := (List.mem_replicate.mp hf).2
  rw [he]
  exact hz

def shift {X : Type} (A : List (X→Bool)) : List (X→Bool) :=
  ((fun _ => false)::A).take A.length

theorem shift_length {X : Type} (A : List (X→Bool)) : (shift A).length=A.length := by
  simp [shift,List.length_take]

theorem shift_value {X : Type} (A : List (X→Bool)) (x : X) :
    vValue (shift A) x=(2*vValue A x) % 2^A.length := by
  rw [shift,vValue_take _ _ (by simp)]
  change (0+2*vValue A x) % 2^A.length = _
  rw [Nat.zero_add]

theorem shift_has {X : Type} {S : Source X} {G : List Gate} {A : List (X→Bool)}
    (hz : Has S G (fun _ => false)) (ha : HasVec S G A) : HasVec S G (shift A) := by
  intro f hf
  exact vec_from hz ha f (List.mem_of_mem_take hf)

def cond {X : Type} (A : List (X→Bool)) (b : X→Bool) : List (X→Bool) :=
  A.map (fun f x => b x && f x)

theorem cond_value {X : Type} (A : List (X→Bool)) (b : X→Bool) (x : X) :
    vValue (cond A b) x=(b x).toNat*vValue A x := by
  induction A with
  | nil => simp [cond,vValue,wordValue]
  | cons d A ih =>
    change (b x && d x).toNat+2*vValue (cond A b) x = (b x).toNat*((d x).toNat+2*vValue A x)
    rw [ih]
    cases hb : b x <;> simp [hb,Bool.toNat]

theorem cond_compile {X : Type} {S : Source X} (A : List (X→Bool)) (b : X→Bool)
    (G : List Gate) (hG : Good S.width G) (hA : HasVec S G A) (hb : Has S G b) :
    ∃ H, Grow S.width G H A.length ∧ HasVec S H (cond A b) := by
  induction A generalizing G with
  | nil => exact ⟨G,grow_id hG,by simp [cond,HasVec]⟩
  | cons a A ih =>
    obtain ⟨H,hH,hc⟩ := add_bin hG true hb (hA a List.mem_cons_self)
    obtain ⟨J,hJ,hf⟩ := ih H hH.good
      (vec_keep hH.chain (fun f hf => hA f (List.mem_cons_of_mem _ hf))) (has_keep hH.chain hb)
    exact ⟨J,by simpa [Nat.add_comm] using grow_chain hH hJ,vec_from (has_keep hJ.chain hc) hf⟩

theorem add_zero_mod {X : Type} (A B : List (X→Bool)) (h : A.length=B.length) (x : X) :
    vValue (addVec A B (fun _ => false)).1 x ≡ vValue A x+vValue B x [MOD 2^A.length] := by
  have he := addVec_value A B (fun _ => false) h x
  rw [show (false : Bool).toNat=0 from rfl,Nat.add_zero] at he
  unfold Nat.ModEq
  rw [← he]
  simp

def mulVec {X : Type} : List (X→Bool) → List (X→Bool) → List (X→Bool)
  | A,[] => zeros A.length
  | A,b::bs =>
    let R := mulVec (shift A) bs
    (addVec (cond A b) R (fun _ => false)).1

theorem mulVec_length {X : Type} (A B : List (X→Bool)) :
    (mulVec A B).length=A.length := by
  induction B generalizing A with
  | nil => simp [mulVec,zeros]
  | cons b B ih =>
    have hc : (cond A b).length=(mulVec (shift A) B).length := by simp [cond,ih,shift_length]
    rw [mulVec,addVec_length _ _ _ hc]
    simp [cond]

theorem mulVec_mod {X : Type} (A B : List (X→Bool)) (x : X) :
    vValue (mulVec A B) x ≡ vValue A x*vValue B x [MOD 2^A.length] := by
  induction B generalizing A with
  | nil =>
    change vValue (zeros A.length) x ≡ vValue A x*0 [MOD 2^A.length]
    rw [zeros_value,Nat.mul_zero]
  | cons b B ih =>
    let R := mulVec (shift A) B
    have hr : vValue R x ≡ vValue (shift A) x*vValue B x [MOD 2^A.length] := by
      simpa only [R,shift_length] using ih (shift A)
    have hS : vValue (shift A) x ≡ 2*vValue A x [MOD 2^A.length] := by
      unfold Nat.ModEq
      rw [shift_value]
      simp
    have hR := hr.trans (hS.mul (Nat.ModEq.refl (vValue B x)))
    have he := add_zero_mod (cond A b) R (by simp [cond,R,mulVec_length,shift_length]) x
    have he' : vValue (mulVec A (b::B)) x ≡ vValue (cond A b) x + vValue R x [MOD 2^A.length] := by
      simpa only [mulVec,cond,List.length_map,R] using he
    have hTotal := he'.trans ((Nat.ModEq.refl (vValue (cond A b) x)).add hR)
    have heq : vValue (cond A b) x + 2*vValue A x*vValue B x = vValue A x*vValue (b::B) x := by
      rw [cond_value]
      change (b x).toNat*vValue A x + 2*vValue A x*vValue B x =
        vValue A x*((b x).toNat+2*vValue B x)
      ring
    simpa only [heq] using hTotal

theorem mulVec_exact {X : Type} (A B : List (X→Bool)) (x : X) (h : vValue A x*vValue B x<2^A.length) :
    vValue (mulVec A B) x=vValue A x*vValue B x := by
  have hL := vValue_len_lt (mulVec A B) x
  rw [mulVec_length] at hL
  have he := mulVec_mod A B x
  unfold Nat.ModEq at he
  rwa [Nat.mod_eq_of_lt hL,Nat.mod_eq_of_lt h] at he

theorem mulVec_compile {X : Type} {S : Source X} (A B : List (X→Bool)) (G : List Gate)
    (hG : Good S.width G) (hA : HasVec S G A) (hB : HasVec S G B) (hz : Has S G (fun _ => false)) :
    ∃ H, Grow S.width G H (13*A.length*B.length) ∧ HasVec S H (mulVec A B) := by
  induction B generalizing A G with
  | nil => exact ⟨G,by simpa using grow_id hG,zeros_has hz A.length⟩
  | cons b B ih =>
    obtain ⟨H,hH,hX⟩ := ih (shift A) G hG (shift_has hz hA) (fun f hf => hB f (List.mem_cons_of_mem _ hf)) hz
    obtain ⟨J,hJ,hY⟩ := cond_compile A b H hH.good (vec_keep hH.chain hA)
      (has_keep hH.chain (hB b List.mem_cons_self))
    have hLen : (cond A b).length=(mulVec (shift A) B).length := by simp [cond,mulVec_length,shift_length]
    obtain ⟨K,hK,hM,_⟩ := addVec_compile (cond A b) (mulVec (shift A) B) (fun _ => false)
      hLen hJ.good hY (vec_keep hJ.chain hX) (has_keep (hH.chain.trans hJ.chain) hz)
    refine ⟨K,?_,hM⟩
    apply grow_le (grow_chain (grow_chain hH hJ) hK)
    simp only [cond,List.length_map,List.length_cons,shift_length,Nat.mul_succ]
    omega

def inv {X : Type} (A : List (X→Bool)) : List (X→Bool) := A.map (fun f x => !(f x))

theorem inv_value {X : Type} (A : List (X→Bool)) (x : X) :
    vValue (inv A) x + vValue A x + 1 = 2^A.length := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    change (!(a x)).toNat+2*vValue (inv A) x+((a x).toNat+2*vValue A x)+1=2^(A.length+1)
    rw [pow_succ]
    cases h : a x <;> simp [h,Bool.toNat] <;> omega

theorem inv_compile {X : Type} {S : Source X} (A : List (X→Bool)) (G : List Gate)
    (hG : Good S.width G) (ha : HasVec S G A) :
    ∃ H, Grow S.width G H A.length ∧ HasVec S H (inv A) := by
  induction A generalizing G with
  | nil => exact ⟨G,grow_id hG,by simp [HasVec,inv]⟩
  | cons a A ih =>
    obtain ⟨H,hH,hN⟩ := add_not hG (ha a List.mem_cons_self)
    obtain ⟨J,hJ,hV⟩ := ih H hH.good
      (vec_keep hH.chain (fun f hf => ha f (List.mem_cons_of_mem _ hf)))
    exact ⟨J,by simpa [Nat.add_comm] using grow_chain hH hJ,vec_from (has_keep hJ.chain hN) hV⟩

def subVec {X : Type} (A B : List (X→Bool)) : List (X→Bool)×(X→Bool) :=
  addVec A (inv B) (fun _ => true)

theorem subVec_length {X : Type} (A B : List (X→Bool)) (h : A.length=B.length) :
    (subVec A B).1.length=A.length :=
  addVec_length _ _ _ (by simpa [inv] using h)

theorem subVec_spec {X : Type} (A B : List (X→Bool)) (h : A.length=B.length) (x : X) :
    let D := subVec A B
    (D.2 x=true ↔ vValue B x≤vValue A x) ∧
      (D.2 x=true → vValue D.1 x=vValue A x-vValue B x) := by
  let D := subVec A B
  change (D.2 x=true ↔ vValue B x≤vValue A x) ∧ (D.2 x=true → vValue D.1 x=vValue A x-vValue B x)
  have e := addVec_value A (inv B) (fun _ => true) (by simpa [inv] using h) x
  change vValue D.1 x+2^A.length*(D.2 x).toNat=vValue A x+vValue (inv B) x+1 at e
  have hh := inv_value B x
  rw [← h] at hh
  have hl := vValue_len_lt D.1 x
  rw [show D.1.length=A.length from subVec_length A B h] at hl
  cases hc : D.2 x <;> simp [hc,Bool.toNat] at e ⊢ <;> omega

theorem subVec_compile {X : Type} {S : Source X} {G : List Gate} (A B : List (X→Bool))
    (h : A.length=B.length) (hG : Good S.width G) (ha : HasVec S G A) (hb : HasVec S G B)
    (ht : Has S G (fun _ => true)) :
    ∃ H, Grow S.width G H (13*A.length) ∧ HasVec S H (subVec A B).1 ∧ Has S H (subVec A B).2 := by
  obtain ⟨H,hH,hN⟩ := inv_compile B G hG hb
  obtain ⟨J,hJ,hS,hC⟩ := addVec_compile A (inv B) (fun _ => true) (by simpa [inv] using h)
    hH.good (vec_keep hH.chain ha) hN (has_keep hH.chain ht)
  refine ⟨J,grow_le (grow_chain hH hJ) ?_,hS,hC⟩
  omega

def selected {X : Type} (c : X→Bool) (A B : List (X→Bool)) : List (X→Bool) :=
  List.zipWith (fun a b x => if c x then a x else b x) A B

theorem selected_map {X : Type} (c : X→Bool) (A B : List (X→Bool)) (h : A.length=B.length) (x : X) :
    (selected c A B).map (· x) = if c x then A.map (· x) else B.map (· x) := by
  induction A generalizing B with
  | nil =>
    have he : B=[] := List.length_eq_zero_iff.mp h.symm
    simp [he,selected]
  | cons a A ih =>
    cases B with
    | nil => simp at h
    | cons b B =>
      have hh : A.length=B.length := by simpa using h
      change (if c x then a x else b x) :: (selected c A B).map (· x) = _
      rw [ih _ hh]
      cases hc : c x <;> simp [hc]

theorem select_one {X : Type} {S : Source X} {G : List Gate} (c a b : X→Bool)
    (hG : Good S.width G) (hc : Has S G c) (hn : Has S G (fun x => !(c x)))
    (ha : Has S G a) (hb : Has S G b) :
    ∃ H, Grow S.width G H 3 ∧ Has S H (fun x => if c x then a x else b x) := by
  obtain ⟨L,hL,hA⟩ := add_bin hG true hc ha
  obtain ⟨R,hR,hB⟩ := add_bin hL.good true (has_keep hL.chain hn) (has_keep hL.chain hb)
  obtain ⟨H,hH,hO⟩ := add_bin hR.good false (has_keep hR.chain hA) hB
  exact ⟨H,grow_chain (grow_chain hL hR) hH,has_congr hO (fun x => by
    unfold both
    cases e : c x <;> simp [e])⟩

theorem selectBus {X : Type} {S : Source X} (c : X→Bool) (A B : List (X→Bool))
    (h : A.length=B.length) (G : List Gate) (hG : Good S.width G) (hc : Has S G c)
    (hn : Has S G (fun x => !(c x))) (ha : HasVec S G A) (hb : HasVec S G B) :
    ∃ H, Grow S.width G H (3*A.length) ∧ HasVec S H (selected c A B) := by
  induction A generalizing B G with
  | nil => exact ⟨G,by simpa using grow_id hG,by simp [selected,HasVec]⟩
  | cons a A ih =>
    cases B with
    | nil => simp at h
    | cons b B =>
      obtain ⟨H,hH,hs⟩ := select_one c a b hG hc hn (ha a List.mem_cons_self) (hb b List.mem_cons_self)
      obtain ⟨J,hJ,hv⟩ := ih B (by simpa using h) H hH.good (has_keep hH.chain hc)
        (has_keep hH.chain hn) (vec_keep hH.chain (fun f hf => ha f (List.mem_cons_of_mem _ hf)))
        (vec_keep hH.chain (fun f hf => hb f (List.mem_cons_of_mem _ hf)))
      refine ⟨J,grow_le (grow_chain hH hJ) (by simp only [List.length_cons,Nat.mul_succ]; omega),
        vec_from (has_keep hJ.chain hs) hv⟩

def bring {X : Type} (a : X→Bool) (R : List (X→Bool)) : List (X→Bool) := (a::R).take R.length

theorem bring_len {X : Type} (a : X→Bool) (R : List (X→Bool)) : (bring a R).length=R.length := by
  simp [bring,List.length_take]

theorem bring_val {X : Type} (a : X→Bool) (R : List (X→Bool)) (x : X)
    (h : (a x).toNat+2*vValue R x < 2^R.length) :
    vValue (bring a R) x=(a x).toNat+2*vValue R x := by
  rw [bring,vValue_take _ _ (by simp)]
  exact Nat.mod_eq_of_lt h

def divide {X : Type} (D : List (X→Bool)) : List (X→Bool) → List (X→Bool)×List (X→Bool)
  | [] => ([],zeros D.length)
  | a::A =>
    let (Q,R) := divide D A
    let X := bring a R
    let P := subVec X D
    (P.2::Q,selected P.2 P.1 X)

theorem divide_lengths {X : Type} (A D : List (X→Bool)) :
    (divide D A).1.length=A.length ∧ (divide D A).2.length=D.length := by
  induction A with
  | nil => simp [divide,zeros]
  | cons a A ih =>
    have hl : (bring a (divide D A).2).length=D.length := (bring_len _ _).trans ih.2
    have hs := subVec_length (bring a (divide D A).2) D hl
    simp [divide,selected,hl,hs,ih.1,List.length_zipWith]

theorem divide_spec {X : Type} (A D : List (X→Bool)) (x : X)
    (hP : 0 < vValue D x) (hD : 2*vValue D x ≤ 2^D.length) :
    vValue A x = vValue D x * vValue (divide D A).1 x + vValue (divide D A).2 x ∧
      vValue (divide D A).2 x < vValue D x := by
  induction A with
  | nil =>
    refine ⟨?_,?_⟩
    · change 0=vValue D x*0+vValue (zeros D.length) x
      simp [zeros_value]
    · simpa [divide,zeros_value] using hP
  | cons a A ih =>
    let Q := (divide D A).1
    let R := (divide D A).2
    let X := bring a R
    let P := subVec X D
    have hL : X.length=D.length := (bring_len _ _).trans (divide_lengths A D).2
    have hR : (a x).toNat+2*vValue R x < 2*vValue D x := by
      have hR' : vValue R x<vValue D x := ih.2
      cases e : a x <;> simp [e,Bool.toNat] <;> omega
    have e := bring_val a R x (by rw [(divide_lengths A D).2]; exact lt_of_lt_of_le hR hD)
    have hS := subVec_spec X D hL x
    have hS' : (P.2 x=true ↔ vValue D x ≤ vValue X x) ∧
        (P.2 x=true → vValue P.1 x=vValue X x-vValue D x) := hS
    have hLen : P.1.length=X.length := subVec_length _ _ hL
    have hs : vValue (selected P.2 P.1 X) x =
        if P.2 x then vValue P.1 x else vValue X x := by
      unfold vValue
      rw [selected_map _ _ _ hLen]
      split <;> rfl
    change vValue (a::A) x = vValue D x * vValue (P.2::Q) x + vValue (selected P.2 P.1 X) x ∧
      vValue (selected P.2 P.1 X) x < vValue D x
    rw [hs]
    by_cases hC : P.2 x=true
    · have hsel := hS'.2 hC
      have hCon := hS'.1.mp hC
      rw [if_pos hC,hsel,e]
      constructor
      · change (a x).toNat+2*vValue A x =
          vValue D x * ((P.2 x).toNat+2*vValue Q x) + (_-vValue D x)
        rw [hC]
        have ht : vValue A x=vValue D x*vValue Q x+vValue R x := ih.1
        rw [ht]
        have hBound : vValue D x ≤ (a x).toNat+2*vValue R x := hCon.trans_eq e
        rw [show (true : Bool).toNat=1 from rfl]
        have hExp : vValue D x*(1+2*vValue Q x)=vValue D x+2*(vValue D x*vValue Q x) := by ring
        rw [hExp]
        omega
      · omega
    · have hf : P.2 x=false := Bool.eq_false_iff.mpr hC
      have hn : vValue X x < vValue D x := lt_of_not_ge (fun h => hC (hS'.1.mpr h))
      rw [if_neg hC]
      refine ⟨?_,hn⟩
      change (a x).toNat+2*vValue A x =
        vValue D x * ((P.2 x).toNat+2*vValue Q x) + vValue X x
      rw [hf,e,ih.1]
      simp [Bool.toNat]
      ring

theorem divide_compile {X : Type} {S : Source X} (A D : List (X→Bool)) (G : List Gate)
    (hG : Good S.width G) (ha : HasVec S G A) (hd : HasVec S G D)
    (hz : Has S G (fun _ => false)) (hT : Has S G (fun _ => true)) :
    ∃ H, Grow S.width G H ((16*D.length+1)*A.length) ∧
      HasVec S H (divide D A).1 ∧ HasVec S H (divide D A).2 := by
  induction A generalizing G with
  | nil => exact ⟨G,by simpa using grow_id hG,by simp [divide,HasVec],zeros_has hz D.length⟩
  | cons a A ih =>
    obtain ⟨H,hH,hQ,hR⟩ := ih G hG (fun f hf => ha f (List.mem_cons_of_mem _ hf)) hd hz hT
    let X := bring a (divide D A).2
    let P := subVec X D
    have hX : HasVec S H X := fun f hf =>
      vec_from (has_keep hH.chain (ha a List.mem_cons_self)) hR f (List.mem_of_mem_take hf)
    have hLen : X.length=D.length := (bring_len _ _).trans (divide_lengths A D).2
    obtain ⟨J,hJ,hP,hC⟩ := subVec_compile X D hLen hH.good hX (vec_keep hH.chain hd) (has_keep hH.chain hT)
    obtain ⟨K,hK,hNC⟩ := add_not hJ.good hC
    obtain ⟨L,hL,hRem⟩ := selectBus P.2 P.1 X (subVec_length _ _ hLen) K hK.good
      (has_keep hK.chain hC) hNC (vec_keep hK.chain hP) (vec_keep (hJ.chain.trans hK.chain) hX)
    refine ⟨L,?_,vec_from (has_keep (hK.chain.trans hL.chain) hC)
      (vec_keep ((hJ.chain.trans hK.chain).trans hL.chain) hQ),hRem⟩
    apply grow_le (grow_chain (grow_chain (grow_chain hH hJ) hK) hL)
    rw [show P.1.length=X.length from subVec_length _ _ hLen,hLen,List.length_cons,Nat.mul_succ]
    omega

def cBits {X : Type} : Nat → Nat → List (X→Bool)
  | 0,_ => []
  | w+1,v => (fun _ => decide (v%2=1)) :: cBits w (v/2)

theorem cBits_len {X : Type} (w v : Nat) : (cBits (X := X) w v).length=w := by
  induction w generalizing v with
  | zero => rfl
  | succ w ih => simp [cBits,ih]

theorem cBits_val {X : Type} (w v : Nat) (h : v<2^w) (x : X) :
    vValue (cBits w v) x=v := by
  induction w generalizing v with
  | zero =>
    change 0=v
    simp at h
    omega
  | succ w ih =>
    change (decide (v%2=1)).toNat+2*vValue (cBits w (v/2)) x=v
    have hNext : v/2<2^w := by rw [pow_succ] at h; omega
    rw [ih _ hNext]
    by_cases he : v%2=1 <;> simp [he,Bool.toNat] <;> omega

theorem cBits_has {X : Type} {S : Source X} {G : List Gate}
    (hz : Has S G (fun _ => false)) (hT : Has S G (fun _ => true)) (w v : Nat) :
    HasVec S G (cBits w v) := by
  induction w generalizing v with
  | zero => simp [cBits,HasVec]
  | succ w ih =>
    apply vec_from _ (ih (v/2))
    by_cases h : v%2=1
    · simpa [h] using hT
    · simpa [h] using hz

def minus {X : Type} (A B : List (X→Bool)) : List (X→Bool) :=
  let P := subVec A B
  selected P.2 P.1 (zeros A.length)

theorem minus_len {X : Type} (A B : List (X→Bool)) (h : A.length=B.length) :
    (minus A B).length=A.length := by
  simp [minus,selected,List.length_zipWith,subVec_length _ _ h,zeros]

theorem minus_val {X : Type} (A B : List (X→Bool)) (h : A.length=B.length) (x : X) :
    vValue (minus A B) x=vValue A x-vValue B x := by
  have he : (subVec A B).1.length=(zeros (X := X) A.length).length := by
    simp [subVec_length _ _ h,zeros]
  have hS := subVec_spec A B h x
  unfold minus
  by_cases hp : (subVec A B).2 x=true
  · have hs := selected_map (subVec A B).2 (subVec A B).1 (zeros A.length) he x
    rw [if_pos hp] at hs
    exact (congrArg wordValue hs).trans (hS.2 hp)
  · have hs := selected_map (subVec A B).2 (subVec A B).1 (zeros A.length) he x
    rw [if_neg hp] at hs
    have h' : vValue A x≤vValue B x := le_of_lt (lt_of_not_ge (fun h => hp (hS.1.mpr h)))
    exact (congrArg wordValue hs).trans ((zeros_value _ x).trans (Nat.sub_eq_zero_of_le h').symm)

theorem minus_compile {X : Type} {S : Source X} (A B : List (X→Bool))
    (h : A.length=B.length) (G : List Gate) (hG : Good S.width G)
    (ha : HasVec S G A) (hb : HasVec S G B)
    (hz : Has S G (fun _ => false)) (hT : Has S G (fun _ => true)) :
    ∃ H, Grow S.width G H (16*A.length+1) ∧ HasVec S H (minus A B) := by
  obtain ⟨H,hH,hR,hC⟩ := subVec_compile A B h hG ha hb hT
  obtain ⟨J,hJ,hN⟩ := add_not hH.good hC
  have hEq : (subVec A B).1.length=(zeros (X := X) A.length).length := by
    simp [subVec_length _ _ h,zeros]
  obtain ⟨K,hK,hs⟩ := selectBus (subVec A B).2 (subVec A B).1 (zeros A.length) hEq J hJ.good
    (has_keep hJ.chain hC) hN (vec_keep hJ.chain hR) (zeros_has (has_keep (hH.chain.trans hJ.chain) hz) _)
  exact ⟨K,grow_le (grow_chain (grow_chain hH hJ) hK) (by rw [subVec_length _ _ h]; omega),hs⟩

def width (k r : Nat) := k*r+1

theorem width_power (k r : Nat) : 2^width k r=2*(2^k)^r := by
  rw [width,pow_succ,pow_mul,Nat.mul_comm]

theorem width_pos (k r : Nat) : 0<width k r := by simp [width]

theorem width_lt (k r : Nat) (hr : 0 < r) : 2^k < 2^width k r := by
  rw [width_power]
  have h := Nat.pow_le_pow_right (by positivity : 0<2^k) (show 1≤r by omega)
  rw [pow_one] at h
  have hh : 0 < (2^k)^r := by positivity
  omega

def falling {X : Type} (A : List (X→Bool)) : Nat → List (X→Bool)
  | 0 => cBits A.length 1
  | r+1 => mulVec (minus A (cBits A.length r)) (falling A r)

theorem falling_len {X : Type} (A : List (X→Bool)) (r : Nat) :
    (falling A r).length=A.length := by
  cases r with
  | zero => exact cBits_len _ _
  | succ r => rw [falling,mulVec_length,minus_len _ _ (cBits_len _ _).symm]

theorem falling_val {X : Type} (A : List (X→Bool)) (k R r : Nat) (x : X)
    (hW : A.length=width k R) (hR : 0 < R) (hRB : R≤2^k) (hr : r≤R)
    (ha : vValue A x<2^k) : vValue (falling A r) x=(vValue A x).descFactorial r := by
  induction r with
  | zero =>
    change vValue (cBits A.length 1) x=1
    exact cBits_val _ _ (by
      rw [hW,width_power]
      have : 0<(2^k)^R := by positivity
      omega) x
  | succ r ih =>
    have ht : r < 2^A.length := by
      rw [hW]
      exact (show r≤2^k by omega).trans_lt (width_lt k R hR)
    have hLen : A.length=(cBits (X := X) A.length r).length := (cBits_len _ _).symm
    have hn := minus_val A (cBits A.length r) hLen x
    rw [cBits_val _ _ ht] at hn
    have hd := ih (by omega)
    rw [falling,mulVec_exact,hn,hd,Nat.descFactorial_succ]
    rw [minus_len _ _ hLen,hn,hd,← Nat.descFactorial_succ,hW,width_power]
    have hPow : (vValue A x)^(r+1) ≤ (2^k)^R :=
      (Nat.pow_le_pow_left ha.le _).trans (Nat.pow_le_pow_right (by positivity) hr)
    have hB := (Nat.descFactorial_le_pow (vValue A x) (r+1)).trans hPow
    have hPos : 0<(2^k)^R := by positivity
    omega

theorem square_dom (w : Nat) (hw : 0<w) : w≤w*w := by
  exact (by simpa using Nat.mul_le_mul_right w (show 1≤w by omega))

theorem falling_compile {X : Type} {S : Source X} (A : List (X→Bool))
    (hW : 0<A.length) (r : Nat) (G : List Gate) (hG : Good S.width G)
    (hA : HasVec S G A) (hz : Has S G (fun _ => false)) (hT : Has S G (fun _ => true)) :
    ∃ H, Grow S.width G H (30*A.length^2*r) ∧ HasVec S H (falling A r) := by
  induction r generalizing G with
  | zero => exact ⟨G,by simpa using grow_id hG,cBits_has hz hT A.length 1⟩
  | succ r ih =>
    obtain ⟨H,hH,hF⟩ := ih G hG hA hz hT
    have hLen : A.length=(cBits (X := X) A.length r).length := (cBits_len _ _).symm
    have h0 := has_keep hH.chain hz
    have h1 := has_keep hH.chain hT
    obtain ⟨J,hJ,hM⟩ := minus_compile A (cBits A.length r) hLen H hH.good (vec_keep hH.chain hA)
      (cBits_has h0 h1 _ _) h0 h1
    obtain ⟨K,hK,hOut⟩ := mulVec_compile (minus A (cBits A.length r)) (falling A r) J hJ.good
      hM (vec_keep hJ.chain hF) (has_keep hJ.chain h0)
    refine ⟨K,grow_le (grow_chain (grow_chain hH hJ) hK) ?_,hOut⟩
    rw [minus_len _ _ hLen,falling_len,Nat.mul_succ]
    have h := square_dom A.length hW
    nlinarith

def chooseVec {X : Type} (A : List (X→Bool)) (r : Nat) : List (X→Bool) :=
  (divide (cBits A.length r.factorial) (falling A r)).1

theorem chooseVec_len {X : Type} (A : List (X→Bool)) (r : Nat) :
    (chooseVec A r).length=A.length := ((divide_lengths _ _).1).trans (falling_len A r)

theorem chooseVec_val {X : Type} (A : List (X→Bool)) (k R r : Nat) (x : X)
    (hW : A.length=width k R) (hR : 0<R) (hRB : R≤2^k) (hr : r≤R)
    (ha : vValue A x<2^k) : vValue (chooseVec A r) x=Nat.choose (vValue A x) r := by
  let D := cBits (X := X) A.length r.factorial
  have hPt : r.factorial≤(2^k)^R :=
    (Nat.factorial_le_pow r).trans ((Nat.pow_le_pow_left (hr.trans hRB) _).trans
      (Nat.pow_le_pow_right (by positivity) hr))
  have hp : r.factorial<2^A.length := by
    rw [hW,width_power]
    have : 0 < (2^k)^R := by positivity
    omega
  have hv : vValue D x=r.factorial := cBits_val _ _ hp x
  have hD : 2*vValue D x≤2^D.length := by
    rw [hv,cBits_len,hW,width_power]
    omega
  have hPos : 0 < vValue D x := hv.symm ▸ Nat.factorial_pos r
  have hEq := divide_spec (falling A r) D x hPos hD
  let Q := (divide D (falling A r)).1
  let F := (divide D (falling A r)).2
  have hh : vValue (falling A r) x = vValue F x + vValue D x*vValue Q x := by
    have e : vValue (falling A r) x = vValue D x*vValue Q x+vValue F x := hEq.1
    rw [e,Nat.add_comm]
  have hd : vValue (falling A r) x / vValue D x=vValue Q x := by
    rw [hh,Nat.add_mul_div_left _ _ hPos,Nat.div_eq_of_lt hEq.2,Nat.zero_add]
  rw [falling_val A k R r x hW hR hRB hr ha,hv,← Nat.choose_eq_descFactorial_div_factorial] at hd
  exact hd.symm

theorem chooseVec_compile {X : Type} {S : Source X} (A : List (X→Bool))
    (hW : 0<A.length) (r : Nat) (G : List Gate) (hG : Good S.width G)
    (hA : HasVec S G A) (hz : Has S G (fun _ => false)) (hT : Has S G (fun _ => true)) :
    ∃ H, Grow S.width G H (50*(r+1)*A.length^2) ∧ HasVec S H (chooseVec A r) := by
  obtain ⟨H,hH,hF⟩ := falling_compile A hW r G hG hA hz hT
  have h0 := has_keep hH.chain hz
  have h1 := has_keep hH.chain hT
  obtain ⟨J,hJ,hQ,_⟩ := divide_compile (falling A r) (cBits A.length r.factorial) H hH.good
    hF (cBits_has h0 h1 _ _) h0 h1
  refine ⟨J,grow_le (grow_chain hH hJ) ?_,hQ⟩
  rw [falling_len,cBits_len]
  have h := square_dom A.length hW
  nlinarith [Nat.zero_le (r*A.length^2)]

def plus {X : Type} (A B : List (X→Bool)) : List (X→Bool) :=
  (addVec A B (fun _ => false)).1

theorem plus_len {X : Type} (A B : List (X→Bool)) (h : A.length=B.length) : (plus A B).length=A.length :=
  addVec_length _ _ _ h

theorem plus_val {X : Type} (A B : List (X→Bool)) (h : A.length=B.length) (x : X)
    (b : vValue A x+vValue B x<2^A.length) : vValue (plus A B) x=vValue A x+vValue B x := by
  have hA := vValue_len_lt (plus A B) x
  rw [plus_len _ _ h] at hA
  have he := add_zero_mod A B h x
  unfold Nat.ModEq at he
  change vValue (plus A B) x % 2^A.length = _ at he
  rwa [Nat.mod_eq_of_lt hA,Nat.mod_eq_of_lt b] at he

theorem selected_len {X : Type} (c : X→Bool) (A B : List (X→Bool)) (h : A.length=B.length) :
    (selected c A B).length=A.length := by simp [selected,List.length_zipWith,h]

theorem selected_val {X : Type} (c : X→Bool) (A B : List (X→Bool)) (h : A.length=B.length) (x : X) :
    vValue (selected c A B) x = if c x then vValue A x else vValue B x := by
  unfold vValue
  rw [selected_map _ _ _ h]
  split <;> rfl

def searchVec {X : Type} (A : List (X→Bool)) (r : Nat) : Nat → List (X→Bool) → List (X→Bool)
  | 0,B => B
  | n+1,B =>
    let C := plus B (cBits B.length (2^n))
    let test := (subVec A (chooseVec C r)).2
    searchVec A r n (selected test C B)

theorem searchVec_len {X : Type} (A B : List (X→Bool)) (r n : Nat) :
    (searchVec A r n B).length=B.length := by
  induction n generalizing B with
  | zero => rfl
  | succ n ih =>
    have hL : (plus B (cBits B.length (2^n))).length=B.length := plus_len _ _ (cBits_len _ _).symm
    rw [searchVec,ih,selected_len _ _ _ hL,hL]

theorem searchVec_val {X : Type} (A B : List (X→Bool)) (k R r n : Nat) (x : X)
    (hA : A.length=width k R) (hB : B.length=width k R) (hR : 0<R) (hRB : R≤2^k)
    (hr : r≤R) (h : vValue B x+2^n≤2^k) :
    vValue (searchVec A r n B) x =
      largest (fun j => decide (Nat.choose j r≤vValue A x)) n (vValue B x) := by
  induction n generalizing B with
  | zero => rfl
  | succ n ih =>
    let C := plus B (cBits B.length (2^n))
    let test := (subVec A (chooseVec C r)).2
    let D := selected test C B
    have hP : 2^(n+1)=2^n+2^n := by rw [pow_succ]; omega
    have h0 : 0<2^n := by positivity
    have hz : vValue B x+2^n<2^k := by rw [hP] at h; omega
    have hCB : C.length=B.length := plus_len _ _ (cBits_len _ _).symm
    have hC : vValue C x=vValue B x+2^n := by
      have H := width_lt k R hR
      have cE : vValue (cBits B.length (2^n)) x=2^n := cBits_val _ _ (by rw [hB]; omega) _
      exact (plus_val _ _ (cBits_len _ _).symm x (by rw [cE,hB]; omega)).trans (by rw [cE])
    have hf : vValue (chooseVec C r) x=Nat.choose (vValue B x+2^n) r := by
      rw [chooseVec_val C k R r x (hCB.trans hB) hR hRB hr (by rw [hC]; exact hz),hC]
    have hComp := (subVec_spec A (chooseVec C r) (by rw [chooseVec_len,hCB,hA,hB]) x).1
    have hTest : test x=true ↔ Nat.choose (vValue B x+2^n) r≤vValue A x := by
      simpa only [test,hf] using hComp
    have hD : D.length=width k R := (selected_len _ _ _ hCB).trans (hCB.trans hB)
    have hDv := selected_val test C B hCB x
    change vValue (searchVec A r n D) x = _
    have hSemi : vValue D x+2^n≤2^k := by
      change vValue D x = _ at hDv
      rw [hDv,hC]
      rw [hP] at h
      split <;> omega
    rw [ih D hD hSemi]
    change vValue D x = _ at hDv
    rw [hDv,hC]
    by_cases p : Nat.choose (vValue B x+2^n) r≤vValue A x
    · simp [largest,p,hTest.mpr p]
    · have hp : ¬ test x=true := fun hh => p (hTest.mp hh)
      simp [largest,p,hp]

theorem searchVec_compile {X : Type} {S : Source X} (A B : List (X→Bool)) (r n : Nat)
    (hLen : A.length=B.length) (hPos : 0<A.length) (G : List Gate) (hG : Good S.width G)
    (hA : HasVec S G A) (hB : HasVec S G B)
    (hz : Has S G (fun _ => false)) (hT : Has S G (fun _ => true)) :
    ∃ H, Grow S.width G H (100*(r+1)*A.length^2*n) ∧ HasVec S H (searchVec A r n B) := by
  induction n generalizing B G with
  | zero => exact ⟨G,by simpa using grow_id hG,hB⟩
  | succ n ih =>
    let C := plus B (cBits B.length (2^n))
    let Y := chooseVec C r
    let test := (subVec A Y).2
    let D := selected test C B
    have hCB : C.length=B.length := plus_len _ _ (cBits_len _ _).symm
    obtain ⟨H,hH,hC,_⟩ := addVec_compile B (cBits B.length (2^n)) (fun _ => false)
      (cBits_len _ _).symm hG hB (cBits_has hz hT _ _) hz
    have hC' : HasVec S H C := hC
    obtain ⟨J,hJ,hY⟩ := chooseVec_compile C (by rw [hCB,← hLen]; exact hPos) r H hH.good hC'
      (has_keep hH.chain hz) (has_keep hH.chain hT)
    have hj := hH.chain.trans hJ.chain
    obtain ⟨K,hK,_,hYes⟩ := subVec_compile A Y (by rw [chooseVec_len,hCB,hLen])
      hJ.good (vec_keep hj hA) hY (has_keep hj hT)
    have ht : Has S K test := hYes
    obtain ⟨L,hL,hNo⟩ := add_not hK.good ht
    have hl := (hJ.chain.trans hK.chain).trans hL.chain
    obtain ⟨M,hM,hD⟩ := selectBus test C B hCB L hL.good (has_keep hL.chain ht) hNo
      (vec_keep hl hC') (vec_keep (hH.chain.trans hl) hB)
    have hm := ((hH.chain.trans hl).trans hM.chain)
    obtain ⟨N,hN,hOut⟩ := ih D (by rw [selected_len _ _ _ hCB,hCB,hLen]) M hM.good
      (vec_keep hm hA) hD (has_keep hm hz) (has_keep hm hT)
    refine ⟨N,?_,hOut⟩
    apply grow_le (grow_chain (grow_chain (grow_chain (grow_chain (grow_chain hH hJ) hK) hL) hM) hN)
    rw [hCB,← hLen,Nat.mul_succ]
    have hSq := square_dom A.length hPos
    have hn := Nat.zero_le (r*A.length^2)
    nlinarith

def largestVec {X : Type} (A : List (X→Bool)) (k r : Nat) : List (X→Bool) :=
  searchVec A r k (zeros A.length)

theorem largestVec_len {X : Type} (A : List (X→Bool)) (k r : Nat) :
    (largestVec A k r).length=A.length := by simp [largestVec,searchVec_len,zeros]

def descend {X : Type} (k : Nat) : Nat → List (X→Bool) → List (List (X→Bool))
  | 0,_ => []
  | r+1,A =>
    let v := largestVec A k (r+1)
    v :: descend k r (minus A (chooseVec v (r+1)))

theorem descend_len {X : Type} (k r : Nat) (A : List (X→Bool)) : (descend k r A).length=r := by
  induction r generalizing A with
  | zero => rfl
  | succ n ih => simp [descend,ih]

theorem descend_width {X : Type} (k r : Nat) (A : List (X→Bool)) :
    ∀ w∈descend k r A, w.length=A.length := by
  induction r generalizing A with
  | zero => simp [descend]
  | succ r ih =>
    intro w hw
    let v := largestVec A k (r+1)
    let C := chooseVec v (r+1)
    have he : A.length=C.length := by rw [chooseVec_len,largestVec_len]
    change w∈v::descend k r (minus A C) at hw
    rcases List.mem_cons.mp hw with rfl|h
    · apply largestVec_len
    · exact (ih _ _ h).trans (minus_len _ _ he)

theorem rank_lift {n m : Nat} (h : n ≤ m) (S : Finset (Fin n)) :
    rank (S.map (Fin.castLEEmb h))=rank S := by
  unfold rank
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i _
  have hE : (S.map (Fin.castLEEmb h)).filter (fun y => y ≤ Fin.castLEEmb h i) =
      (S.filter (fun y => y ≤ i)).map (Fin.castLEEmb h) := by
    ext y
    simp only [Finset.mem_filter,Finset.mem_map]
    constructor
    · rintro ⟨⟨a,ha,rfl⟩,hb⟩
      exact ⟨a,⟨ha,hb⟩,rfl⟩
    · rintro ⟨a,⟨ha,hb⟩,rfl⟩
      exact ⟨⟨a,ha,rfl⟩,hb⟩
  rw [hE,Finset.card_map]
  rfl

theorem descend_spec {X : Type} (k R r m : Nat) (A : List (X→Bool)) (x : X)
    (hW : A.length=width k R) (hR : 0<R) (hRB : R≤2^k) (hr : r≤R)
    (hm : m≤2^k) (h : vValue A x<Nat.choose m r) :
    ∃ T : Finset (Fin m), T.card=r ∧ rank T=vValue A x ∧
      (∀ w∈descend k r A, vValue w x < m) ∧ (∀ i, i∈T ↔ ∃ w∈descend k r A, vValue w x=i.val) := by
  classical
  induction r generalizing A m with
  | zero =>
    have he : vValue A x=0 := by simpa using h
    exact ⟨∅,by simp,by simp [rank,he],by simp [descend],by simp [descend]⟩
  | succ r ih =>
    let v := largestVec A k (r+1)
    let C := chooseVec v (r+1)
    let B := minus A C
    let q := vValue A x
    let i := vValue v x
    have hLen : A.length=C.length := by rw [chooseVec_len,largestVec_len]
    have hv : i=largest (fun j => decide (Nat.choose j (r+1)≤q)) k 0 := by
      have hg := searchVec_val A (zeros A.length) k R (r+1) k x
        hW (by simp [zeros,hW]) hR hRB hr (by simp [zeros_value])
      simpa [largestVec,zeros_value,v,i,q] using hg
    have hQ : q<Nat.choose (2^k) (r+1) := h.trans_le (Nat.choose_le_choose _ hm)
    have hi := colex_search k r q hQ
    change (largest (fun j => decide (Nat.choose j (r+1)≤q)) k 0 < 2^k) ∧
      r ≤ largest (fun j => decide (Nat.choose j (r+1)≤q)) k 0 ∧
      Nat.choose (largest (fun j => decide (Nat.choose j (r+1)≤q)) k 0) (r+1)≤q ∧
      q-Nat.choose (largest (fun j => decide (Nat.choose j (r+1)≤q)) k 0) (r+1) <
        Nat.choose (largest (fun j => decide (Nat.choose j (r+1)≤q)) k 0) r at hi
    rw [← hv] at hi
    have him : i < m := by
      by_contra! ho
      exact (not_lt_of_ge ((Nat.choose_le_choose (r+1) ho).trans hi.2.2.1)) h
    have hc : vValue C x=Nat.choose i (r+1) :=
      chooseVec_val v k R (r+1) x ((largestVec_len _ _ _).trans hW) hR hRB hr hi.1
    have hB : vValue B x=q-Nat.choose i (r+1) := (minus_val A C hLen x).trans (by rw [hc])
    obtain ⟨T,hT,hRank,hRange,hMem⟩ := ih i B ((minus_len _ _ hLen).trans hW) (by omega) hi.1.le
      (by rw [hB]; exact hi.2.2.2)
    let U := (insert (Fin.last i) (raise T)).map (Fin.castLEEmb (show i+1 ≤ m by omega))
    have hU : U.card=r+1 := by
      dsimp only [U]
      rw [Finset.card_map,Finset.card_insert_of_notMem (not_last_raise T),card_raise,hT]
    have hvU : rank U=q := by
      dsimp only [U]
      rw [rank_lift,rank_push,hT,hRank,hB]
      omega
    refine ⟨U,hU,hvU,?_,fun j => ?_⟩
    · intro w hw
      change w∈v::descend k r B at hw
      rcases List.mem_cons.mp hw with rfl|hq
      · exact him
      · exact (hRange _ hq).trans him
    have he : j∈U ↔ j.val=i ∨ ∃ y∈T, y.val=j.val := by
      simp only [U,Finset.mem_map,Finset.mem_insert]
      constructor
      · rintro ⟨t,ht,rfl⟩
        rcases ht with rfl|ht
        · exact Or.inl rfl
        · obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp ht
          exact Or.inr ⟨y,hy,rfl⟩
      · rintro (hj|⟨y,hy,hj⟩)
        · exact ⟨Fin.last i,Or.inl rfl,Fin.ext hj.symm⟩
        · exact ⟨y.castSucc,Or.inr (Finset.mem_map.mpr ⟨y,hy,rfl⟩),Fin.ext hj⟩
    rw [he]
    change _ ↔ ∃ w∈v::descend k r B, vValue w x=j.val
    simp only [List.mem_cons,exists_eq_or_imp]
    constructor
    · rintro (hj|⟨y,hy,he⟩)
      · exact Or.inl hj.symm
      · obtain ⟨w,hw,hw'⟩ := (hMem y).mp hy
        exact Or.inr ⟨w,hw,hw'.trans he⟩
    · rintro (hj|⟨w,hw,hw'⟩)
      · exact Or.inl hj.symm
      · let y : Fin i := ⟨vValue w x,hRange _ hw⟩
        exact Or.inr ⟨y,(hMem y).mpr ⟨w,hw,rfl⟩,hw'⟩

theorem descend_compile {X : Type} {S : Source X} (k R r : Nat) (A : List (X→Bool))
    (hr : r≤R) (hW : 0<A.length) (G : List Gate) (hG : Good S.width G)
    (hA : HasVec S G A) (hz : Has S G (fun _ => false)) (hT : Has S G (fun _ => true)) :
    ∃ H, Grow S.width G H (100*(R+1)*A.length^2*(k+1)*r) ∧
      ∀ w∈descend k r A, HasVec S H w := by
  induction r generalizing A G with
  | zero => exact ⟨G,by simpa using grow_id hG,by simp [descend]⟩
  | succ r ih =>
    let v := largestVec A k (r+1)
    let C := chooseVec v (r+1)
    let B := minus A C
    have hLen : A.length=C.length := by rw [chooseVec_len,largestVec_len]
    obtain ⟨H,hH,hV⟩ := searchVec_compile A (zeros A.length) (r+1) k (by simp [zeros]) hW
      G hG hA (zeros_has hz _) hz hT
    have hv : HasVec S H v := hV
    obtain ⟨J,hJ,hC⟩ := chooseVec_compile v (by rw [largestVec_len]; exact hW) (r+1) H hH.good hv
      (has_keep hH.chain hz) (has_keep hH.chain hT)
    have hj := hH.chain.trans hJ.chain
    obtain ⟨K,hK,hB⟩ := minus_compile A C hLen J hJ.good (vec_keep hj hA) hC
      (has_keep hj hz) (has_keep hj hT)
    have hk := hj.trans hK.chain
    have hBw : B.length=A.length := minus_len A C hLen
    obtain ⟨L,hL,hFamily⟩ := ih B (by omega) (by rwa [hBw]) K hK.good hB
      (has_keep hk hz) (has_keep hk hT)
    refine ⟨L,?_,fun w hw => ?_⟩
    · apply grow_le (grow_chain (grow_chain (grow_chain hH hJ) hK) hL)
      rw [hBw,largestVec_len,Nat.mul_succ]
      have hs := square_dom A.length hW
      have hC : r+2≤R+1 := by omega
      have hCoeff : 100*(r+2)*A.length^2*k ≤ 100*(R+1)*A.length^2*k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hC))
      have hCoeff' : 50*(r+2)*A.length^2 ≤ 50*(R+1)*A.length^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hC)
      have hx : A.length^2≤(R+1)*A.length^2 := by exact (by simpa using Nat.mul_le_mul_right (A.length^2) (Nat.succ_pos R))
      nlinarith
    · change w∈v::descend k r B at hw
      rcases List.mem_cons.mp hw with rfl|h
      · exact vec_keep ((hJ.chain.trans hK.chain).trans hL.chain) hv
      · exact hFamily w h

theorem split_low {X : Type} (a : X→Bool) (A : List (X→Bool)) (i : Nat) (x : X) :
    vValue (a::A) x=i ↔ (a x).toNat=i%2 ∧ vValue A x=i/2 := by
  change ((a x).toNat+2*vValue A x=i) ↔ _
  cases h : a x <;> simp [h,Bool.toNat] <;> omega

theorem trie {X : Type} {S : Source X} (A : List (X→Bool)) (cond : X→Bool) (G : List Gate)
    (hG : Good S.width G) (ha : HasVec S G A) (hn : HasVec S G (inv A)) (hc : Has S G cond) :
    ∃ H, Grow S.width G H (2*(2^A.length-1)) ∧
      ∀ i<2^A.length, Has S H (fun x => cond x && decide (vValue A x=i)) := by
  induction A generalizing cond G with
  | nil =>
    refine ⟨G,by simpa using grow_id hG,fun i hi => ?_⟩
    have h : i=0 := by simp at hi; omega
    exact has_congr hc (fun x => by simp [h,vValue,wordValue])
  | cons a A ih =>
    have hA (J : List Gate) (hp : G<+:J) : HasVec S J A :=
      vec_keep hp (fun f hf => ha f (List.mem_cons_of_mem _ hf))
    have hN (J : List Gate) (hp : G<+:J) : HasVec S J (inv A) :=
      vec_keep hp (fun f hf => hn f (List.mem_cons_of_mem _ hf))
    obtain ⟨G₁,h₁,hL⟩ := add_bin hG true hc (hn _ List.mem_cons_self)
    obtain ⟨H₁,h₂,hLo⟩ := ih _ G₁ h₁.good (hA _ h₁.chain) (hN _ h₁.chain) hL
    have hp := h₁.chain.trans h₂.chain
    obtain ⟨G₂,h₃,hR⟩ := add_bin h₂.good true (has_keep hp hc) (has_keep hp (ha a List.mem_cons_self))
    have hP := hp.trans h₃.chain
    obtain ⟨H₂,h₄,hHi⟩ := ih _ G₂ h₃.good (hA _ hP) (hN _ hP) hR
    refine ⟨H₂,?_ ,fun i hi => ?_⟩
    · apply grow_le (grow_chain (grow_chain (grow_chain h₁ h₂) h₃) h₄)
      simp only [List.length_cons,pow_succ]
      have h : 0<2^A.length := by positivity
      omega
    · have hi' : i/2<2^A.length := by
        simp only [List.length_cons,pow_succ] at hi
        omega
      by_cases h : i%2=0
      · refine has_congr (has_keep (h₃.chain.trans h₄.chain) (hLo _ hi')) (fun x => ?_)
        simp [both,split_low,h]
        cases a x <;> simp [Bool.toNat]
      · have hh : i%2=1 := by omega
        refine has_congr (hHi _ hi') (fun x => ?_)
        simp [both,split_low,hh]
        cases a x <;> simp [Bool.toNat]

theorem decode_bus {X : Type} {S : Source X} (A : List (X→Bool)) (k : Nat) (hLen : k≤A.length)
    (G : List Gate) (hG : Good S.width G) (ha : HasVec S G A) (hT : Has S G (fun _ => true)) :
    ∃ H, Grow S.width G H (2*(2^k-1)+k) ∧
      ∀ i<2^k, Has S H (fun x => decide (vValue A x % 2^k=i)) := by
  let B := A.take k
  have hk : B.length=k := by simp [B,List.length_take,Nat.min_eq_left hLen]
  have hB : HasVec S G B := fun f hf => ha f (List.mem_of_mem_take hf)
  obtain ⟨H,hH,hInv⟩ := inv_compile B G hG hB
  obtain ⟨J,hJ,hOut⟩ := trie B (fun _ => true) H hH.good (vec_keep hH.chain hB) hInv (has_keep hH.chain hT)
  refine ⟨J,?_ ,fun i hi => ?_⟩
  · simpa [hk,Nat.add_comm] using grow_chain hH hJ
  · refine has_congr (hOut i (by simpa [hk] using hi)) (fun x => ?_)
    simp [B,vValue_take _ _ hLen]

def bank_or {X : Type} (V : List (X→Bool)) (x : X) : Bool := V.any (· x)

theorem bank_or_compile {X : Type} {S : Source X} (V : List (X→Bool)) (G : List Gate) (hG : Good S.width G)
    (hz : Has S G (fun _ => false)) (hv : HasVec S G V) :
    ∃ H, Grow S.width G H (V.length-1) ∧ Has S H (bank_or V) := by
  induction V generalizing G with
  | nil => exact ⟨G,by simpa using grow_id hG,hz⟩
  | cons a V ih =>
    cases V with
    | nil =>
      exact ⟨G,by simpa using grow_id hG,has_congr (hv a List.mem_cons_self) (fun x => by simp [bank_or])⟩
    | cons b V =>
      obtain ⟨H,hH,hT⟩ := ih G hG hz (fun f hf => hv f (List.mem_cons_of_mem _ hf))
      obtain ⟨J,hJ,hX⟩ := add_bin hH.good false (has_keep hH.chain (hv a List.mem_cons_self)) hT
      exact ⟨J,grow_le (grow_chain hH hJ) (by simp),hX⟩

theorem map_stage {X : Type} {S : Source X} {α : Type} (D : List α) (f : α → X → Bool)
    (coef : Nat) (G : List Gate) (hG : Good S.width G)
    (ha : ∀ i∈D, ∀ H, G<+:H → Good S.width H → ∃ J, Grow S.width H J coef ∧ Has S J (f i)) :
    ∃ H, Grow S.width G H (coef*D.length) ∧ ∀ i∈D, Has S H (f i) := by
  induction D with
  | nil => exact ⟨G,by simpa using grow_id hG,by simp⟩
  | cons a D ih =>
    obtain ⟨H,hH,hv⟩ := ih (fun i hi => ha i (List.mem_cons_of_mem _ hi))
    obtain ⟨J,hJ,hx⟩ := ha a List.mem_cons_self H hH.chain hH.good
    refine ⟨J,?_ ,fun i hi => ?_⟩
    · simpa [Nat.mul_succ] using grow_chain hH hJ
    · rcases List.mem_cons.mp hi with rfl|hi
      · exact hx
      · exact has_keep hJ.chain (hv i hi)

theorem decode_family {X : Type} {S : Source X} (k : Nat) (A : List (List (X→Bool))) (G : List Gate)
    (hG : Good S.width G) (ha : ∀ w∈A, k≤w.length ∧ HasVec S G w)
    (hT : Has S G (fun _ => true)) :
    ∃ H, Grow S.width G H ((2*(2^k-1)+k)*A.length) ∧
      ∀ w∈A, ∀ i<2^k, Has S H (fun x => decide (vValue w x % 2^k=i)) := by
  induction A generalizing G with
  | nil => exact ⟨G,by simpa using grow_id hG,by simp⟩
  | cons a A ih =>
    obtain ⟨H,hH,hv⟩ := ih G hG (fun w hw => ha w (List.mem_cons_of_mem _ hw)) hT
    obtain ⟨J,hJ,hj⟩ := decode_bus a k (ha a List.mem_cons_self).1 H hH.good
      (vec_keep hH.chain (ha a List.mem_cons_self).2) (has_keep hH.chain hT)
    refine ⟨J,by simpa [Nat.mul_succ] using grow_chain hH hJ,fun w hw i hi => ?_⟩
    rcases List.mem_cons.mp hw with rfl|hw
    · exact hj i hi
    · exact has_keep hJ.chain (hv w hw i hi)

def marked {X : Type} (k : Nat) (A : List (List (X→Bool))) (i : Fin (2^k)) (x : X) : Bool :=
  A.any (fun word => decide (vValue word x % 2^k=i.val))

theorem decode_bank {X : Type} {S : Source X} (k : Nat) (A : List (List (X→Bool))) (pol : Bool)
    (G : List Gate) (hG : Good S.width G) (ha : ∀ w∈A, k≤w.length ∧ HasVec S G w)
    (hA : 0<A.length) (hz : Has S G (fun _ => false)) (hT : Has S G (fun _ => true)) :
    ∃ H, Grow S.width G H (4*2^k*A.length) ∧
      ∀ i : Fin (2^k), Has S H (fun x => marked k A i x == pol) := by
  obtain ⟨H,hH,hIndex⟩ := decode_family k A G hG ha hT
  let f (i : Fin (2^k)) (x : X) := marked k A i x == pol
  let I := List.ofFn (fun i : Fin (2^k) => i)
  have stage (i : Fin (2^k)) (U : List Gate) (hU : H<+:U) (hUG : Good S.width U) :
      ∃ J, Grow S.width U J A.length ∧ Has S J (f i) := by
    let D := A.map (fun w x => decide (vValue w x % 2^k=i.val))
    have hM : HasVec S U D := by
      intro f hf
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hf
      exact has_keep hU (hIndex w hw i.val i.isLt)
    obtain ⟨V,hV,hB⟩ := bank_or_compile D U hUG (has_keep (hH.chain.trans hU) hz) hM
    have hF : Has S V (marked k A i) :=
      has_congr hB (fun x => by simp [marked,bank_or,D,List.any_map,Function.comp_def])
    cases pol
    · obtain ⟨W,hW,hN⟩ := add_not hV.good hF
      exact ⟨W,grow_le (grow_chain hV hW) (by simp [D]; omega),has_congr hN (fun x => by simp [f])⟩
    · exact ⟨V,grow_le hV (by simp [D]),has_congr hF (fun x => by simp [f])⟩
  obtain ⟨J,hJ,hAll⟩ := map_stage I f A.length H hH.good (fun i _ => stage i)
  refine ⟨J,grow_le (grow_chain hH hJ) ?_,fun i => hAll i (by simp [I])⟩
  simp only [I,List.length_ofFn]
  have hk : k≤2^k := Nat.le_of_lt (Nat.lt_two_pow_self)
  have h : 2*(2^k-1)+k ≤ 3*2^k := by omega
  calc
    _ ≤ 3*2^k*A.length+A.length*2^k := Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _
    _ = _ := by ring

theorem good_left {n : Nat} {G H : List Gate} (h : Good n (G++H)) : Good n G := by
  constructor
  · exact fun g hg => h.1 g (List.mem_append_left _ hg)
  · intro j hj i hi
    change j<G.length at hj
    apply h.2 j (by change j<(G++H).length; simp only [List.length_append]; omega) i
    change i∈((G++H).getD j ⟨.or,[]⟩).inputs
    rwa [List.getD_append _ _ _ _ hj]

theorem good_last {n : Nat} {G : List Gate} {g : Gate} (h : Good n (G++[g])) :
    ∀ i∈g.inputs, i<n+G.length := by
  intro i hi
  apply h.2 G.length (by simp) i
  change i∈((G++[g]).getD G.length ⟨.or,[]⟩).inputs
  simpa

def sig {X : Type} (P : List Gate) (A : List (X→Bool)) (i : Nat) (x : X) : Bool :=
  (exec P (A.map (fun f => f x))).getD i false

theorem sig_src {X : Type} (A : List (X→Bool)) (i : Nat) (h : i<A.length) (x : X) :
    sig [] A i x=A[i] x := by
  unfold sig
  change (A.map (fun f => f x)).getD i false = _
  rw [List.getD_eq_getElem _ _ (by simpa using h)]
  simp

theorem sig_fresh {X : Type} (P : List Gate) (g : Gate) (A : List (X→Bool)) (x : X) :
    sig (P++[g]) A (A.length+P.length) x =
      g.op.eval (g.inputs.map (fun i => sig P A i x)) := by
  have h := exec_new P (A.map (fun f => f x)) g
  simpa [sig] using h

theorem sig_keep {X : Type} (P : List Gate) (g : Gate) (A : List (X→Bool))
    (i : Nat) (h : i<A.length+P.length) (x : X) : sig (P++[g]) A i x=sig P A i x := by
  unfold sig
  rw [exec_app,exec_keep _ _ _ (by simpa [exec_len] using h)]

theorem sim_one {X : Type} {S : Source X} (A : List (X→Bool)) (P : List Gate)
    (hP : Good A.length P) (G : List Gate) (hG : Good S.width G) (ha : HasVec S G A) :
    ∃ H, Grow S.width G H P.length ∧ ∀ i<A.length+P.length, Has S H (sig P A i) := by
  induction P using List.reverseRecOn with
  | nil =>
    refine ⟨G,grow_id hG,fun i hi => ?_⟩
    have h : i<A.length := by simpa using hi
    exact has_congr (ha A[i] (List.getElem_mem h)) (fun x => (sig_src A i h x).symm)
  | append_singleton P g ih =>
    obtain ⟨H,hH,hW⟩ := ih (good_left hP)
    have ho : g.op=.and ∨ g.op=.or ∨ g.op=.not := by simpa using (hP.1 g (by simp)).1
    have hL : g.inputs.length≤2 := (hP.1 g (by simp)).2
    let all := g.inputs.map (sig P A)
    have hAsk : HasVec S H all := by
      intro f hf
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
      exact hW i (good_last hP i hi)
    obtain ⟨J,hJ,hOut⟩ := add_op hH.good g.op ho all (by simpa [all] using hL) hAsk
    refine ⟨J,by simpa [List.length_append] using grow_chain hH hJ,fun i hi => ?_⟩
    by_cases he : i=A.length+P.length
    · subst i
      exact has_congr hOut (fun x => by rw [sig_fresh]; simp [all,List.map_map,Function.comp_def])
    · have h : i<A.length+P.length := by simp only [List.length_append,List.length_singleton] at hi; omega
      exact has_congr (has_keep hJ.chain (hW i h)) (fun x => (sig_keep P g A i h x).symm)

def Mono (n : Nat) (G : List Gate) : Prop := Good n G ∧ Monotone2 ⟨G,0⟩

theorem mono_nil (n : Nat) : Mono n [] := ⟨good_nil n,by simp [Monotone2]⟩

theorem add_mono {X : Type} {S : Source X} {G : List Gate} (hG : Mono S.width G) (p : GateOp)
    (hp : p=.and ∨ p=.or) (L : List (X→Bool)) (hL : L.length≤2) (h : HasVec S G L) :
    ∃ H, Grow S.width G H 1 ∧ Mono S.width H ∧ Has S H (fun x => p.eval (L.map (fun f => f x))) := by
  obtain ⟨T,hlen,hT,he⟩ := map_has S G L h
  let g : Gate := ⟨p,T⟩
  have hG' := good_push hG.1 g (by tauto) (by simpa [g,hlen] using hL) hT
  refine ⟨G++[g],⟨⟨[g],rfl⟩,hG',by simp⟩,⟨hG',?_⟩,S.width+G.length,by simp,fun x => ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact hG.2 a h
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨by simpa [g] using hp,by simpa [g,hlen] using hL⟩
  · have hp := exec_new G (S.input x) g
    rw [S.length_eq] at hp
    rw [hp]
    change p.eval _ = _
    rw [he]

theorem dual_all (w : List Bool) : GateOp.or.eval (w.map (! ·)) = !(GateOp.and.eval w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (!a || GateOp.or.eval (w.map (! ·))) = !(a && GateOp.and.eval w)
    rw [ih]
    cases a <;> simp

theorem dual_any (w : List Bool) : GateOp.and.eval (w.map (! ·)) = !(GateOp.or.eval w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (!a && GateOp.and.eval (w.map (! ·))) = !(a || GateOp.or.eval w)
    rw [ih]
    cases a <;> simp

theorem dual_gate {X : Type} {S : Source X} (g : Gate) (L : List (X→Bool)) (hLen : L.length≤2)
    (hg : g.op=.and ∨ g.op=.or ∨ g.op=.not) (G : List Gate) (hG : Mono S.width G)
    (h : HasVec S G L) (hn : HasVec S G (inv L))
    (hF : Has S G (fun _ => false)) (hT : Has S G (fun _ => true)) :
    ∃ H, Grow S.width G H 2 ∧ Mono S.width H ∧
      Has S H (fun x => g.op.eval (L.map (fun f => f x))) ∧
      Has S H (fun x => !(g.op.eval (L.map (fun f => f x)))) := by
  rcases hg with hg|hg|hg
  · obtain ⟨H,hH,hMono,hPos⟩ := add_mono hG .and (Or.inl rfl) L hLen h
    obtain ⟨J,hJ,hM,hNeg⟩ := add_mono hMono .or (Or.inr rfl) (inv L) (by simpa [inv] using hLen)
      (vec_keep hH.chain hn)
    refine ⟨J,grow_chain hH hJ,hM,?_,?_⟩
    · simpa [hg] using has_keep hJ.chain hPos
    · exact has_congr hNeg (fun x => by rw [hg]; simpa [inv,List.map_map,Function.comp_def] using dual_all (L.map (· x)))
  · obtain ⟨H,hH,hMono,hPos⟩ := add_mono hG .or (Or.inr rfl) L hLen h
    obtain ⟨J,hJ,hM,hNeg⟩ := add_mono hMono .and (Or.inl rfl) (inv L) (by simpa [inv] using hLen)
      (vec_keep hH.chain hn)
    refine ⟨J,grow_chain hH hJ,hM,?_,?_⟩
    · simpa [hg] using has_keep hJ.chain hPos
    · exact has_congr hNeg (fun x => by rw [hg]; simpa [inv,List.map_map,Function.comp_def] using dual_any (L.map (· x)))
  · rw [hg]
    cases L with
    | nil => exact ⟨G,grow_le (grow_id hG.1) (by decide),hG,hT,hF⟩
    | cons f L =>
      refine ⟨G,grow_le (grow_id hG.1) (by decide),hG,hn _ List.mem_cons_self,?_⟩
      simpa [GateOp.eval] using h f List.mem_cons_self

theorem sim_dual {X : Type} {S : Source X} (A : List (X→Bool)) (P : List Gate)
    (hP : Good A.length P) (G : List Gate) (hG : Mono S.width G)
    (ha : HasVec S G A) (hn : HasVec S G (inv A))
    (hF : Has S G (fun _ => false)) (hT : Has S G (fun _ => true)) :
    ∃ H, Grow S.width G H (2*P.length) ∧ Mono S.width H ∧
      ∀ i<A.length+P.length, Has S H (sig P A i) ∧ Has S H (fun x => !(sig P A i x)) := by
  induction P using List.reverseRecOn with
  | nil =>
    refine ⟨G,by simpa using grow_id hG.1,hG,fun i hi => ?_⟩
    have h : i<A.length := by simpa using hi
    have h1 := ha A[i] (List.getElem_mem h)
    have h2 := hn (fun x => !(A[i] x)) (List.mem_map.mpr ⟨A[i],List.getElem_mem h,rfl⟩)
    exact ⟨has_congr h1 (fun x => (sig_src A i h x).symm),
      has_congr h2 (fun x => congrArg Bool.not (sig_src A i h x).symm)⟩
  | append_singleton P g ih =>
    obtain ⟨H,hH,hM,hW⟩ := ih (good_left hP)
    have ho : g.op=.and ∨ g.op=.or ∨ g.op=.not := by simpa using (hP.1 g (by simp)).1
    have hL : g.inputs.length≤2 := (hP.1 g (by simp)).2
    let all := g.inputs.map (sig P A)
    have hAsk : HasVec S H all := by
      intro f hf
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
      exact (hW i (good_last hP i hi)).1
    have hAskN : HasVec S H (inv all) := by
      intro f hf
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hf
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
      exact (hW i (good_last hP i hi)).2
    obtain ⟨J,hJ,hM',hOut,hInv⟩ := dual_gate g all (by simpa [all] using hL) ho H hM hAsk hAskN
      (has_keep hH.chain hF) (has_keep hH.chain hT)
    refine ⟨J,by simpa [List.length_append,Nat.mul_succ] using grow_chain hH hJ,hM',fun i hi => ?_⟩
    by_cases he : i=A.length+P.length
    · subst i
      have hEq (x : X) :
          g.op.eval (all.map (· x))=sig (P++[g]) A (A.length+P.length) x := by
        rw [sig_fresh]
        simp [all,List.map_map,Function.comp_def]
      exact ⟨has_congr hOut hEq,has_congr hInv (fun x => congrArg Bool.not (hEq x))⟩
    · have h : i<A.length+P.length := by simp only [List.length_append,List.length_singleton] at hi; omega
      obtain ⟨h1,h2⟩ := hW i h
      exact ⟨has_congr (has_keep hJ.chain h1) (fun x => (sig_keep P g A i h x).symm),
        has_congr (has_keep hJ.chain h2) (fun x => congrArg Bool.not (sig_keep P g A i h x).symm)⟩

theorem raw_port {X : Type} (S : Source X) (i : Nat) (hi : i<S.width) (G : List Gate)
    (f : X→Bool) (h : ∀ x, (S.input x).getD i false=f x) : Has S G f := by
  refine ⟨i,by omega,fun x => ?_⟩
  rw [exec_keep _ _ _ (by rw [S.length_eq]; exact hi),h]

def codeLen (k r : Nat) : Nat := Nat.log2 (Nat.choose (2^k) r-1)+1

theorem choose_fits (k r : Nat) : Nat.choose (2^k) r < 2^width k r := by
  rw [width_power]
  have h := Nat.choose_le_pow (2^k) r
  have hpos : 0 < (2^k)^r := by positivity
  omega

theorem code_fits (k r : Nat) : codeLen k r≤width k r := by
  unfold codeLen
  by_cases h : Nat.choose (2^k) r-1=0
  · rw [h,Nat.log2_zero]
    exact width_pos _ _
  · have hp : Nat.choose (2^k) r-1 < 2^width k r := lt_of_le_of_lt (Nat.sub_le _ _) (choose_fits _ _)
    have hq := (Nat.log2_lt (by omega) (k := width k r)).mpr hp
    omega

def binaryValue {L : Nat} (x : Fin L → Bool) : Nat := wordValue (List.ofFn x)

theorem binary_sum {L : Nat} (x : Fin L→Bool) :
    binaryValue x=Finset.univ.sum (fun j : Fin L => if x j then 2^j.val else 0) := by
  induction L with
  | zero => simp [Finset.univ_eq_empty,binaryValue,wordValue]
  | succ L ih =>
    rw [binaryValue,List.ofFn_succ,wordValue,Fin.sum_univ_succ]
    have h := ih (fun i => x i.succ)
    unfold binaryValue at h
    rw [h,Finset.mul_sum]
    apply congrArg₂ (·+·)
    · cases hx : x 0 <;> simp [hx,Bool.toNat]
    · apply Finset.sum_congr rfl
      intro i _
      cases hx : x i.succ <;> simp [hx,pow_succ,Nat.mul_comm]

abbrev Address (L : Nat) := Fin L → Bool
abbrev AddrPair (L : Nat) := Address L × Address L

def addr_source (L : Nat) : Source (AddrPair L) where
  width := 2*L
  input p := List.ofFn p.1 ++ List.ofFn p.2
  length_eq := by intro p; simp; omega

def side {α : Type} (p : Bool) (x : α×α) : α := if p then x.2 else x.1

def addrVec (L : Nat) (p : Bool) : List (AddrPair L→Bool) :=
  List.ofFn (fun i x => side p x i)

theorem addr_len (L : Nat) (p : Bool) : (addrVec L p).length=L := by simp [addrVec]

theorem addr_val (L : Nat) (p : Bool) (x : AddrPair L) :
    vValue (addrVec L p) x=binaryValue (side p x) := by
  simp [vValue,addrVec,binaryValue,List.map_ofFn,Function.comp_def]

theorem addr_has (L : Nat) (p : Bool) (G : List Gate) : HasVec (addr_source L) G (addrVec L p) := by
  intro f hf
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
  cases p
  · refine raw_port (addr_source L) i.val (by simp [addr_source]; have := i.isLt; omega) G _ (fun x => ?_)
    change (List.ofFn x.1 ++ List.ofFn x.2).getD i.val false=x.1 i
    rw [List.getD_append _ _ _ _ (by simpa using i.isLt)]
    simp [List.getD_eq_getElem?_getD,i.isLt]
  · refine raw_port (addr_source L) (L+i.val) (by simp [addr_source]; have := i.isLt; omega) G _ (fun x => ?_)
    change (List.ofFn x.1 ++ List.ofFn x.2).getD (L+i.val) false=x.2 i
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp [List.getD_eq_getElem?_getD,i.isLt]

def pad {X : Type} (A : List (X→Bool)) (w : Nat) : List (X→Bool) := A++zeros (w-A.length)

theorem pad_len {X : Type} (A : List (X→Bool)) (w : Nat) (hw : A.length≤w) : (pad A w).length=w := by
  simp only [pad,zeros,List.length_append,List.length_replicate]
  omega

theorem pad_val {X : Type} (A : List (X→Bool)) (w : Nat) (x : X) :
    vValue (pad A w) x=vValue A x := by
  have h := word_append (A.map (· x)) ((zeros (w-A.length)).map (· x))
  have hf := zeros_value (w-A.length) x
  unfold vValue at hf ⊢
  rw [pad,List.map_append,h,hf,Nat.mul_zero,Nat.add_zero]

theorem pad_has {X : Type} {S : Source X} {G : List Gate} (A : List (X→Bool)) (w : Nat)
    (hA : HasVec S G A) (hz : Has S G (fun _ => false)) : HasVec S G (pad A w) := by
  intro f hf
  exact (List.mem_append.mp hf).elim (hA f) (zeros_has hz _ f)

theorem below {X : Type} {S : Source X} (A : List (X→Bool)) (n : Nat) (hn : n < 2^A.length)
    (G : List Gate) (hG : Good S.width G) (hA : HasVec S G A)
    (hz : Has S G (fun _ => false)) (ht : Has S G (fun _ => true)) :
    ∃ H, Grow S.width G H (13*A.length+1) ∧ Has S H (fun x => decide (vValue A x<n)) := by
  let C := cBits (X := X) A.length n
  have hLen : A.length=C.length := (cBits_len _ _).symm
  obtain ⟨H,hH,_,hC⟩ := subVec_compile A C hLen hG hA (cBits_has hz ht _ _) ht
  obtain ⟨J,hJ,hLess⟩ := add_not hH.good hC
  refine ⟨J,grow_chain hH hJ,has_congr hLess (fun x => ?_)⟩
  have hCmp : (subVec A C).2 x=true ↔ n≤vValue A x := by
    rw [(subVec_spec A C hLen x).1,cBits_val _ _ hn]
  cases he : (subVec A C).2 x
  · have hv : vValue A x<n := lt_of_not_ge (fun hp => Bool.false_ne_true (he.symm.trans (hCmp.mpr hp)))
    simp [he,hv]
  · simp [he,not_lt.mpr (hCmp.mp he)]

def bank {b : Nat} (pol : Bool) (T : Finset (Fin b)) : List Bool :=
  List.ofFn (fun x : Fin b => decide (x∈T) == pol)

def AddressFits (k r : Nat) (A : Nat→Nat→Bool) (limit : Nat) : Prop :=
  let L := codeLen k r
  let M := Nat.choose (2^k) r
  ∃ C : Circuit, FanInTwo C ∧ ReadsBack (2*L) C ∧ C.output < 2*L+C.size ∧ C.size≤limit ∧
    ∀ x y : Address L, (C.wires (List.ofFn x++List.ofFn y)).getD C.output false =
      if binaryValue x < M ∧ binaryValue y < M then A (binaryValue x) (binaryValue y) else false

def TableFits (k r : Nat) (p q : Bool) (A : Nat→Nat→Bool) (limit : Nat) : Prop :=
  let b := 2^k
  ∃ C : Circuit, Monotone2 C ∧ ReadsBack (2*b) C ∧ C.output < 2*b+C.size ∧ C.size≤limit ∧
    ∀ X Y : Finset (Fin b), X.card=r → Y.card=r →
      (C.wires (bank p X++bank q Y)).getD C.output false = A (rank X) (rank Y)

def hull (k r : Nat) : Nat := (r+1)^4*(k+1)^4

theorem hull_pos (k r : Nat) : 0 < hull k r := by unfold hull; positivity

theorem width_le_hull (k r : Nat) : width k r ≤ hull k r := by
  have hs : width k r ≤ (r+1)*(k+1) := by unfold width; nlinarith
  apply hs.trans
  unfold hull
  apply Nat.mul_le_mul
  · simpa using Nat.pow_le_pow_right (by positivity : 0<r+1) (show 1≤4 by decide)
  · simpa using Nat.pow_le_pow_right (by positivity : 0<k+1) (show 1≤4 by decide)

def search_cost (k r : Nat) : Nat := 100*(r+1)*(width k r)^2*(k+1)*r

theorem search_cost_le (k r : Nat) : search_cost k r ≤ 100*hull k r := by
  have hs : width k r ≤ (r+1)*(k+1) := by unfold width; nlinarith
  unfold search_cost hull
  calc
    _ ≤ 100*(r+1)*((r+1)*(k+1))^2*(k+1)*(r+1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _))) (Nat.le_succ _)
    _ = 100*(r+1)^4*(k+1)^3 := by ring
    _ ≤ _ := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) (by decide))

theorem mono_fanin (C : Circuit) (h : Monotone2 C) : FanInTwo C := by
  intro g hg
  obtain ⟨h1,h2⟩ := h g hg
  exact ⟨by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 ⊢; tauto,h2⟩

theorem address_from_table (k r s : Nat) (p q : Bool) (A : Nat→Nat→Bool)
    (hr : 0<r) (hk : 2*r≤2^k) (h : TableFits k r p q A s) :
    AddressFits k r A (s+8*2^k*r+65536*hull k r) := by
  let b := 2^k
  let w := width k r
  let L := codeLen k r
  let M := Nat.choose b r
  let S := addr_source L
  obtain ⟨C,hC,hBack,hOut,hSize,hVal⟩ := h
  have hR : r≤b := by dsimp [b]; omega
  have hw : 0<w := width_pos _ _
  have hK : k≤w := by
    unfold w width
    have e := Nat.mul_le_mul_left k (show 1≤r by omega)
    omega
  let left := pad (addrVec L false) w
  let right := pad (addrVec L true) w
  have hL : left.length=w := pad_len _ _ (by rw [addr_len]; exact code_fits _ _)
  have hR' : right.length=w := pad_len _ _ (by rw [addr_len]; exact code_fits _ _)
  have valL (x : AddrPair L) : vValue left x=binaryValue x.1 :=
    (pad_val _ _ x).trans (addr_val _ false x)
  have valR (x : AddrPair L) : vValue right x=binaryValue x.2 :=
    (pad_val _ _ x).trans (addr_val _ true x)
  obtain ⟨G₀,h₀,hF⟩ := add_const (S := S) (good_nil S.width) false
  obtain ⟨G₁,h₁,hT⟩ := add_const h₀.good true
  have z1 := has_keep h₁.chain hF
  have al := pad_has (addrVec L false) w (addr_has L false G₁) z1
  have ar := pad_has (addrVec L true) w (addr_has L true G₁) z1
  obtain ⟨G₂,h₂,hBusL⟩ := descend_compile k r r left le_rfl (by rwa [hL]) G₁ h₁.good al z1 hT
  let dl := descend k r left
  let dr := descend k r right
  have z2 := has_keep h₂.chain z1
  have t2 := has_keep h₂.chain hT
  have decodeReady (B : List (AddrPair L→Bool)) (hB : B.length=w) (G : List Gate)
      (h : ∀ U∈descend k r B, HasVec S G U) :
      ∀ U∈descend k r B, k≤U.length ∧ HasVec S G U :=
    fun U hU => ⟨by rw [descend_width k r B U hU,hB]; exact hK,h U hU⟩
  obtain ⟨G₃,h₃,hDecodeL⟩ := decode_bank k dl p G₂ h₂.good (decodeReady left hL _ hBusL)
    (by rwa [descend_len]) z2 t2
  have keep1 := h₂.chain.trans h₃.chain
  have z3 := has_keep keep1 z1
  have t3 := has_keep keep1 hT
  obtain ⟨G₄,h₄,hBusR⟩ := descend_compile k r r right le_rfl (by rwa [hR']) G₃ h₃.good
    (vec_keep keep1 ar) z3 t3
  obtain ⟨G₅,h₅,hDecodeR⟩ := decode_bank k dr q G₄ h₄.good (decodeReady right hR' _ hBusR)
    (by rwa [descend_len]) (has_keep h₄.chain z3) (has_keep h₄.chain t3)
  have keep3 := h₄.chain.trans h₅.chain
  have keep5 := keep1.trans keep3
  have z5 := has_keep keep5 z1
  have t5 := has_keep keep5 hT
  obtain ⟨G₆,h₆,hLeft⟩ := below left M (by rw [hL]; exact choose_fits k r) G₅ h₅.good (vec_keep keep5 al) z5 t5
  obtain ⟨G₇,h₇,hRight⟩ := below right M (by rw [hR']; exact choose_fits k r) G₆ h₆.good
    (vec_keep h₆.chain (vec_keep keep5 ar)) (has_keep h₆.chain z5) (has_keep h₆.chain t5)
  let wordL := List.ofFn (fun i : Fin b => fun x => marked k dl i x == p)
  let wordR := List.ofFn (fun i : Fin b => fun x => marked k dr i x == q)
  let word := wordL++wordR
  have hm : word.length=2*b := by simp [word,wordL,wordR]; omega
  have hwG : HasVec S G₇ word := by
    intro u hu
    rcases List.mem_append.mp hu with hl|hr'
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
      exact has_keep (keep3.trans (h₆.chain.trans h₇.chain)) (hDecodeL i)
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr'
      exact has_keep (h₆.chain.trans h₇.chain) (hDecodeR i)
  have hTable : Good word.length C.gates := by rw [hm]; exact ⟨mono_fanin C hC,hBack⟩
  obtain ⟨G₈,h₈,hBase⟩ := sim_one word C.gates hTable G₇ h₇.good hwG
  have hA := hBase C.output (by rw [hm]; exact hOut)
  obtain ⟨G₉,h₉,hValid⟩ := add_bin h₈.good true (has_keep (h₇.chain.trans h₈.chain) hLeft)
    (has_keep h₈.chain hRight)
  obtain ⟨G₁₀,h₁₀,hBoth⟩ := add_bin h₉.good true (has_keep h₉.chain hA) hValid
  obtain ⟨i,hi,hRes⟩ := hBoth
  refine ⟨⟨G₁₀,i⟩,h₁₀.good.1,h₁₀.good.2,hi,?_,fun a y => ?_⟩
  · have T1 := (grow_chain h₀ h₁).size
    have T2 := h₂.size; have T3 := h₃.size; have T4 := h₄.size; have T5 := h₅.size
    have T6 := h₆.size; have T7 := h₇.size; have T8 := h₈.size; have T9 := h₉.size; have Ta := h₁₀.size
    rw [hL] at T2 T6
    rw [hR'] at T4 T7
    rw [descend_len] at T3 T5
    have hCost := search_cost_le k r
    have hH := width_le_hull k r
    have hp := hull_pos k r
    change G₁₀.length ≤ s+8*2^k*r+65536*hull k r
    change C.gates.length ≤ s at hSize
    change G₂.length≤G₁.length+search_cost k r at T2
    change G₄.length≤G₃.length+search_cost k r at T4
    simp only [List.length_nil,Nat.zero_add] at T1
    dsimp only [w,b] at *
    simp only [Nat.mul_assoc] at T3 T5 ⊢
    omega
  · let x : AddrPair L := (a,y)
    have hB : (exec G₁₀ (S.input x)).getD i false =
        both true (sig C.gates word C.output x)
          (both true (decide (vValue left x<M)) (decide (vValue right x<M))) := hRes x
    change (exec G₁₀ (S.input x)).getD i false =
      (if binaryValue a<M ∧ binaryValue y<M then A (binaryValue a) (binaryValue y) else false)
    rw [hB]
    by_cases hL' : binaryValue a<M <;> by_cases hR'' : binaryValue y<M
    · obtain ⟨U,hU,hUL,hUR,hUM⟩ := descend_spec k r r b left x hL hr hR le_rfl le_rfl (by simpa [valL,x] using hL')
      obtain ⟨V,hV,hVL,hVR,hVM⟩ := descend_spec k r r b right x hR' hr hR le_rfl le_rfl (by simpa [valR,x] using hR'')
      have kL (i : Fin b) : marked k dl i x=decide (i∈U) := by
        apply Bool.eq_iff_iff.mpr
        simp only [marked,List.any_eq_true,decide_eq_true_eq]
        exact ⟨fun ⟨v,hv,he⟩ => (hUM i).mpr ⟨v,hv,(Nat.mod_eq_of_lt (hUR _ hv)).symm.trans he⟩,
          fun hi => by obtain ⟨v,hv,he⟩ := (hUM i).mp hi; exact ⟨v,hv,(Nat.mod_eq_of_lt (hUR _ hv)).trans he⟩⟩
      have kR (i : Fin b) : marked k dr i x=decide (i∈V) := by
        apply Bool.eq_iff_iff.mpr
        simp only [marked,List.any_eq_true,decide_eq_true_eq]
        exact ⟨fun ⟨v,hv,he⟩ => (hVM i).mpr ⟨v,hv,(Nat.mod_eq_of_lt (hVR _ hv)).symm.trans he⟩,
          fun hi => by obtain ⟨v,hv,he⟩ := (hVM i).mp hi; exact ⟨v,hv,(Nat.mod_eq_of_lt (hVR _ hv)).trans he⟩⟩
      have hEq : word.map (fun f => f x)=bank p U++bank q V := by
        simp [word,wordL,wordR,List.map_ofFn,kL,kR,bank,Function.comp_def]
      have hC : sig C.gates word C.output x=A (rank U) (rank V) := by
        rw [sig,hEq]
        exact hVal U V hU hV
      rw [hC,hUL,hVL]
      simp [valL,valR,x,hL',hR'',both]
    · simp [valL,valR,x,hL',hR'',both]
    · simp [valL,valR,x,hL',hR'',both]
    · simp [valL,valR,x,hL',hR'',both]

def MHas {X : Type} (S : Source X) (G : List Gate) (p : Bool) (f : X→Bool) : Prop :=
  Has S G (fun x => f x == p)

theorem m_keep {X : Type} {S : Source X} {G H : List Gate} {p : Bool} {f : X→Bool}
    (h : G<+:H) (hf : MHas S G p f) : MHas S H p f := has_keep h hf

theorem m_eq {X : Type} {S : Source X} {G : List Gate} {p : Bool} {f g : X→Bool}
    (hf : MHas S G p f) (he : ∀ x, f x=g x) : MHas S G p g :=
  has_congr hf (fun x => congrArg (fun b : Bool => b==p) (he x))

theorem polar (p q x y : Bool) :
    both (q==p) (x==p) (y==p) = (both q x y == p) := by revert p q x y; decide +kernel

theorem m_bin {X : Type} {S : Source X} {G : List Gate} {f g : X→Bool} (p q : Bool)
    (hG : Mono S.width G) (hf : MHas S G p f) (hg : MHas S G p g) :
    ∃ H, Grow S.width G H 1 ∧ Mono S.width H ∧ MHas S H p (fun x => both q (f x) (g x)) := by
  let z := (q==p)
  have hh := add_mono hG (if z then .and else .or) (by cases z <;> simp)
    [fun x => f x==p,fun x => g x==p] (by simp)
    (by intro a ha; simp at ha; rcases ha with rfl|rfl <;> assumption)
  have hh' : ∃ H, Grow S.width G H 1 ∧ Mono S.width H ∧ Has S H (fun x => both z (f x==p) (g x==p)) := by
    cases e : z <;> simpa [e,both,GateOp.eval] using hh
  obtain ⟨H,hH,hHM,hw⟩ := hh'
  exact ⟨H,hH,hHM,has_congr hw (fun x => polar p q (f x) (g x))⟩

theorem m_const {X : Type} {S : Source X} {G : List Gate} (hG : Mono S.width G) (q : Bool) :
    ∃ H, Grow S.width G H 1 ∧ Mono S.width H ∧ Has S H (fun _ => q) := by
  have h := add_mono hG (if q then .and else .or) (by cases q <;> simp) [] (by simp) (by simp [HasVec])
  cases q <;> simpa [GateOp.eval] using h

theorem m_fixed {X : Type} {S : Source X} {G : List Gate}
    (hz : Has S G (fun _ => false)) (ht : Has S G (fun _ => true)) (p b : Bool) :
    MHas S G p (fun _ => b) := by
  cases p <;> cases b <;> first | exact hz | exact ht

theorem m_stage {X : Type} {S : Source X} {α : Type} (D : List α) (f : α → X→Bool) (p : Bool)
    (coef : Nat) (G : List Gate) (hG : Mono S.width G)
    (h : ∀ i∈D, ∀ H, G<+:H → Mono S.width H →
      ∃ J, Grow S.width H J coef ∧ Mono S.width J ∧ MHas S J p (f i)) :
    ∃ H, Grow S.width G H (coef*D.length) ∧ Mono S.width H ∧ ∀ i∈D, MHas S H p (f i) := by
  induction D with
  | nil => exact ⟨G,by simpa using grow_id hG.1,hG,by simp⟩
  | cons a D ih =>
    obtain ⟨H,hH,hM,ha⟩ := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    obtain ⟨J,hJ,hM',hb⟩ := h a List.mem_cons_self H hH.chain hM
    refine ⟨J,by simpa [Nat.mul_succ] using grow_chain hH hJ,hM',fun i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl|hi
    · exact hb
    · exact m_keep hJ.chain (ha i hi)

def countBits {X : Type} (A : Nat→X→Bool) : Nat → X → Nat
  | 0,_ => 0
  | t+1,x => countBits A t x + (A t x).toNat

theorem count_mono {X : Type} (A : Nat→X→Bool) (x : X) : Monotone (fun t => countBits A t x) :=
  monotone_nat_of_le_succ (fun _ => Nat.le_add_right _ _)

theorem count_reverse {X : Type} (A : Nat→X→Bool) (b t : Nat) (ht : t≤b) (x : X) :
    countBits A (b-t) x + countBits (fun j => A (b-1-j)) t x = countBits A b x := by
  induction t with
  | zero => simp [countBits]
  | succ t ih =>
    have h := ih (by omega)
    have he : b-t = (b-(t+1))+1 := by omega
    rw [he,countBits] at h
    rw [countBits,show b-1-t=b-(t+1) by omega]
    omega

theorem threshold_cell (v j : Nat) (b : Bool) :
    ((b && decide (j≤v)) || decide (j+1≤v))=decide (j+1≤v+b.toNat) := by
  cases b
  · simp [Bool.toNat]
  · have he : j+1≤v+1 ↔ j≤v := by omega
    by_cases h : j≤v
    · simp [Bool.toNat,h,he]
    · have hn : ¬j+1≤v := by omega
      simp [Bool.toNat,h,hn,he]

theorem all_thresholds {X : Type} {S : Source X} (A : Nat→X→Bool) (p : Bool) (r b : Nat)
    (G : List Gate) (hG : Mono S.width G) (hA : ∀ i<b, MHas S G p (A i))
    (hz : Has S G (fun _ => false)) (ht : Has S G (fun _ => true)) :
    ∃ H, Grow S.width G H (2*r*b) ∧ Mono S.width H ∧
      ∀ t≤b, ∀ j≤r, MHas S H p (fun x => decide (j≤countBits A t x)) := by
  induction b with
  | zero =>
    refine ⟨G,by simpa using grow_id hG.1,hG,fun t h j _ => ?_⟩
    have he : t=0 := by omega
    exact m_eq (m_fixed hz ht p (decide (j=0))) (fun x => by simp [he,countBits])
  | succ b ih =>
    obtain ⟨H,hH,hHM,hLevels⟩ := ih (fun i h => hA i (Nat.lt.step h))
    let P (i : Fin r) (x : X) := decide (i.val+1≤countBits A (b+1) x)
    let all := List.ofFn (fun i : Fin r => i)
    have one (i : Fin r) (J : List Gate) (hJ : H<+:J) (hJM : Mono S.width J) :
        ∃ K, Grow S.width J K 2 ∧ Mono S.width K ∧ MHas S K p (P i) := by
      have hb : MHas S J p (A b) := m_keep (hH.chain.trans hJ) (hA _ (by omega))
      have hi := i.isLt
      obtain ⟨K,hK,hKM,hP⟩ := m_bin p true hJM hb (m_keep hJ (hLevels b le_rfl i.val (by omega)))
      obtain ⟨L,hL,hLM,hQ⟩ := m_bin p false hKM hP
        (m_keep (hJ.trans hK.chain) (hLevels b le_rfl (i.val+1) (by omega)))
      exact ⟨L,grow_chain hK hL,hLM,m_eq hQ (fun x => threshold_cell (countBits A b x) i.val (A b x))⟩
    obtain ⟨J,hJ,hJM,hU⟩ := m_stage all P p 2 H hHM (fun i _ => one i)
    refine ⟨J,?_,hJM,fun t h j hj => ?_⟩
    · simpa [all,Nat.mul_succ] using grow_chain hH hJ
    · by_cases hu : t≤b
      · exact m_keep hJ.chain (hLevels _ hu _ hj)
      · have e : t=b+1 := by omega
        subst t
        by_cases hj' : j=0
        · exact m_eq (m_fixed (has_keep (hH.chain.trans hJ.chain) hz) (has_keep (hH.chain.trans hJ.chain) ht) p true)
            (fun x => by simp [hj'])
        · let i : Fin r := ⟨j-1,by omega⟩
          exact m_eq (hU i (by simp [all])) (fun x => by
            change decide (i.val+1≤countBits A (b+1) x)=decide (j≤countBits A (b+1) x)
            rw [show i.val+1=j by dsimp [i]; omega])

def detection {X : Type} (A : Nat→X→Bool) (b r j i : Nat) (x : X) : Bool :=
  decide (j+1≤countBits A (i+1) x) && decide (r-j≤countBits (fun n => A (b-1-n)) (b-i) x)

theorem detection_true {X : Type} (A : Nat→X→Bool) (b r j i : Nat) (x : X)
    (hi : i<b) (hj : j<r) (hr : countBits A b x=r) :
    detection A b r j i x=true ↔ A i x=true ∧ countBits A i x=j := by
  have he := count_reverse A b (b-i) (by omega) x
  rw [show b-(b-i)=i by omega,hr] at he
  by_cases hx : A i x=true
  · simp [detection,countBits,hx,Bool.toNat]
    omega
  · have hv : A i x=false := Bool.eq_false_iff.mpr hx
    simp [detection,countBits,hv,Bool.toNat]
    omega

theorem exists_lone {X : Type} (A : Nat→X→Bool) (b r j : Nat) (x : X) (hj : j<r) (hr : countBits A b x=r) :
    ∃ i<b, A i x=true ∧ countBits A i x=j ∧
      ∀ n<b, A n x=true → countBits A n x=j → n=i := by
  have contains : ∃ t, j+1≤countBits A t x := ⟨b,by omega⟩
  let t := Nat.find contains
  have ht : t≤b := Nat.find_min' contains (by omega)
  have hs := Nat.find_spec contains
  have hp : 0<t := by
    by_contra! h
    change j+1≤countBits A t x at hs
    rw [show t=0 by omega,countBits] at hs
    omega
  let i := t-1
  have hTi : i+1=t := by omega
  have hLt : countBits A i x<j+1 := by
    by_contra! hh
    have h := Nat.find_min' contains hh
    omega
  have ho : A i x=true ∧ countBits A i x=j := by
    change j+1≤countBits A t x at hs
    rw [← hTi,countBits] at hs
    cases hE : A i x <;> simp [hE,Bool.toNat] at hs ⊢ <;> omega
  refine ⟨i,by omega,ho.1,ho.2,fun n _ hA hn => ?_⟩
  have step : countBits A (n+1) x=j+1 := by simp [countBits,hA,Bool.toNat,hn]
  have hN := Nat.find_min' contains step.ge
  change t≤n+1 at hN
  by_contra! he
  have hMore : i+1≤n := by omega
  have hMono := count_mono A x hMore
  change countBits A (i+1) x≤countBits A n x at hMono
  rw [hTi,hn] at hMono
  change j+1≤countBits A t x at hs
  omega

theorem detectors {X : Type} {S : Source X} (A : Nat→X→Bool) (p : Bool) (b r : Nat)
    (G : List Gate) (hG : Mono S.width G) (hA : ∀ i<b, MHas S G p (A i))
    (hz : Has S G (fun _ => false)) (hT : Has S G (fun _ => true)) :
    ∃ H, Grow S.width G H (5*b*r) ∧ Mono S.width H ∧
      ∀ j<r, ∀ i<b, MHas S H p (detection A b r j i) := by
  obtain ⟨H,hH,hHM,hP⟩ := all_thresholds A p r b G hG hA hz hT
  let B (j : Nat) := A (b-1-j)
  obtain ⟨J,hJ,hJM,hR⟩ := all_thresholds B p r b H hHM
    (fun j hj => m_keep hH.chain (hA (b-1-j) (by omega))) (has_keep hH.chain hz) (has_keep hH.chain hT)
  let codes := (List.finRange r).flatMap (fun j => (List.finRange b).map (fun i => (j,i)))
  let f (e : Fin r × Fin b) := detection A b r e.1.val e.2.val
  have one (e : Fin r × Fin b) (U : List Gate) (hU : J<+:U) (hUM : Mono S.width U) :
      ∃ V, Grow S.width U V 1 ∧ Mono S.width V ∧ MHas S V p (f e) := by
    have hl := hP (e.2.val+1) (by have := e.2.isLt; omega) (e.1.val+1) (by have := e.1.isLt; omega)
    have hr := hR (b-e.2.val) (by omega) (r-e.1.val) (by omega)
    exact m_bin p true hUM (m_keep (hJ.chain.trans hU) hl) (m_keep hU hr)
  obtain ⟨K,hK,hKM,hV⟩ := m_stage codes f p 1 J hJM (fun e _ => one e)
  have e : codes.length=r*b := by simp [codes,List.length_flatMap,List.sum_replicate]
  refine ⟨K,?_,hKM,fun j hj i hi => ?_⟩
  · apply grow_le (grow_chain (grow_chain hH hJ) hK)
    rw [e]
    nlinarith
  · exact hV (⟨j,hj⟩,⟨i,hi⟩) (by simp [codes,List.mem_flatMap,List.mem_map])

def orBus {X : Type} (A B : List (X→Bool)) : List (X→Bool) :=
  List.zipWith (fun f g x => f x || g x) A B

theorem orBus_map {X : Type} (A B : List (X→Bool)) (x : X) :
    (orBus A B).map (· x)=List.zipWith (·||·) (A.map (· x)) (B.map (· x)) := by
  induction A generalizing B <;> cases B <;> simp_all [orBus]

theorem or_right_zero (A : List Bool) : List.zipWith (·||·) A (List.replicate A.length false)=A := by
  induction A with
  | nil => rfl
  | cons _ A ih => simp [List.replicate_succ,ih]

theorem or_left_zero (A : List Bool) : List.zipWith (·||·) (List.replicate A.length false) A=A := by
  induction A with
  | nil => rfl
  | cons _ A ih => simp [List.replicate_succ,ih]

theorem or_m_compile {X : Type} {S : Source X} (A B : List (X→Bool)) (p : Bool)
    (h : A.length=B.length) (G : List Gate) (hG : Mono S.width G)
    (ha : ∀ f∈A, MHas S G p f) (hb : ∀ f∈B, MHas S G p f) :
    ∃ H, Grow S.width G H A.length ∧ Mono S.width H ∧ ∀ f∈orBus A B, MHas S H p f := by
  induction A generalizing B G with
  | nil => exact ⟨G,grow_id hG.1,hG,by simp [orBus]⟩
  | cons a A ih =>
    cases B with
    | nil => simp at h
    | cons b B =>
      obtain ⟨H,hH,hM,hO⟩ := m_bin p false hG (ha a List.mem_cons_self) (hb b List.mem_cons_self)
      obtain ⟨J,hJ,hM',hV⟩ := ih B (by simpa using h) H hM
        (fun f hf => m_keep hH.chain (ha f (List.mem_cons_of_mem _ hf)))
        (fun f hf => m_keep hH.chain (hb f (List.mem_cons_of_mem _ hf)))
      refine ⟨J,by simpa [Nat.add_comm] using grow_chain hH hJ,hM',fun f hf => ?_⟩
      rcases List.mem_cons.mp hf with rfl|hf
      · exact m_keep hJ.chain hO
      · exact hV f hf

structure Pack (X : Type) where
  live : X→Bool
  pos : List (X→Bool)
  neg : List (X→Bool)

def pack {X : Type} (D : Nat→X→Bool) : Nat → Nat → Pack X
  | 0,s => ⟨D s,[],[]⟩
  | k+1,s =>
    let a := pack D k s
    let b := pack D k (s+2^k)
    ⟨fun x => a.live x || b.live x,orBus a.pos b.pos++[b.live],orBus a.neg b.neg++[a.live]⟩

theorem pack_len {X : Type} (D : Nat→X→Bool) (k s : Nat) :
    (pack D k s).pos.length=k ∧ (pack D k s).neg.length=k := by
  induction k generalizing s with
  | zero => simp [pack]
  | succ k ih =>
    have l := ih s
    have r := ih (s+2^k)
    simp [pack,orBus,List.length_zipWith,l.1,l.2,r.1,r.2]

theorem pack_quiet {X : Type} (D : Nat→X→Bool) (k s : Nat) (x : X)
    (h : ∀ j, s≤j → j<s+2^k → D j x=false) :
    let A := pack D k s
    A.live x=false ∧ A.pos.map (· x)=List.replicate k false ∧ A.neg.map (· x)=List.replicate k false := by
  induction k generalizing s with
  | zero => exact ⟨h s le_rfl (by simp),rfl,rfl⟩
  | succ k ih =>
    rw [pow_succ] at h
    have hLeft := ih s (fun j hs hj => h j hs (by omega))
    have hRight := ih (s+2^k) (fun j hs hj => h j (by omega) (by omega))
    obtain ⟨hl,hLp,hLn⟩ := hLeft
    obtain ⟨hr,hRp,hRn⟩ := hRight
    let A := pack D k s
    let B := pack D k (s+2^k)
    change A.live x=false at hl
    change B.live x=false at hr
    change A.pos.map (· x)=List.replicate k false at hLp
    change A.neg.map (· x)=List.replicate k false at hLn
    change B.pos.map (· x)=List.replicate k false at hRp
    change B.neg.map (· x)=List.replicate k false at hRn
    have f : List.zipWith (·||·) (List.replicate k false) (List.replicate k false) =
        List.replicate k false := by simpa only [List.length_replicate] using or_right_zero (List.replicate k false)
    refine ⟨?_,?_,?_⟩
    · change (A.live x || B.live x)=false
      rw [hl,hr]
      rfl
    · change (orBus A.pos B.pos++[B.live]).map (· x)=_
      rw [List.map_append,orBus_map,List.map_singleton,hLp,hRp,hr,f]
      exact (List.replicate_add k 1 false).symm
    · change (orBus A.neg B.neg++[A.live]).map (· x)=_
      rw [List.map_append,orBus_map,List.map_singleton,hLn,hRn,hl,f]
      exact (List.replicate_add k 1 false).symm

theorem pack_lone {X : Type} (D : Nat→X→Bool) (k s : Nat) (x : X) (i : Nat)
    (hi : s ≤ i) (hI : i<s+2^k) (hOn : D i x=true)
    (hOff : ∀ j, s≤j → j<s+2^k → j≠i → D j x=false) :
    let A := pack D k s
    A.live x=true ∧ vValue A.pos x=i-s ∧ A.neg.map (· x)=(A.pos.map (· x)).map (! ·) := by
  induction k generalizing s with
  | zero =>
    have e : i=s := by simp at hI; omega
    subst i
    exact ⟨hOn,by simp [pack,vValue,wordValue],rfl⟩
  | succ k ih =>
    rw [pow_succ] at hI hOff
    let L := pack D k s
    let R := pack D k (s+2^k)
    have Lp : (L.pos.map (· x)).length=k := by simp [L,(pack_len D k s).1]
    have Ln : (L.neg.map (· x)).length=k := by simp [L,(pack_len D k s).2]
    have Rp : (R.pos.map (· x)).length=k := by simp [R,(pack_len D k (s+2^k)).1]
    have Rn : (R.neg.map (· x)).length=k := by simp [R,(pack_len D k (s+2^k)).2]
    by_cases h : i<s+2^k
    · obtain ⟨hA,hB,hC⟩ := ih s hi h (fun j hs hj hn => hOff j hs (by omega) hn)
      obtain ⟨hN,hP,hQ⟩ := pack_quiet D k (s+2^k) x (fun j hs hj => hOff j (by omega) (by omega) (by omega))
      change L.live x=true at hA; change R.live x=false at hN
      change vValue L.pos x=i-s at hB
      change L.neg.map (· x)=(L.pos.map (· x)).map (! ·) at hC
      change R.pos.map (· x)=List.replicate k false at hP
      change R.neg.map (· x)=List.replicate k false at hQ
      change (L.live x || R.live x)=true ∧
        vValue (orBus L.pos R.pos++[R.live]) x=i-s ∧
        (orBus L.neg R.neg++[L.live]).map (· x)=((orBus L.pos R.pos++[R.live]).map (· x)).map (! ·)
      unfold vValue at hB ⊢
      have ep : List.zipWith (·||·) (L.pos.map (· x)) (List.replicate k false)=L.pos.map (· x) := by
        simpa only [Lp] using or_right_zero (L.pos.map (· x))
      have en : List.zipWith (·||·) (L.neg.map (· x)) (List.replicate k false)=L.neg.map (· x) := by
        simpa only [Ln] using or_right_zero (L.neg.map (· x))
      refine ⟨by simp [hA,hN],?_,?_⟩
      · rw [List.map_append,orBus_map,List.map_singleton,hP,ep,hN,word_append,Lp,hB]
        simp [wordValue,Bool.toNat]
      · simp only [List.map_append,orBus_map,List.map_singleton,hQ,hP,en,ep,hA,hN]
        rw [hC]
        rfl
    · have hi' : s+2^k ≤ i := Nat.le_of_not_gt h
      obtain ⟨hA,hB,hC⟩ := ih (s+2^k) hi' (by omega)
        (fun j hs hj hn => hOff j (by omega) (by omega) hn)
      obtain ⟨hN,hP,hQ⟩ := pack_quiet D k s x (fun j hs hj => hOff j hs (by omega) (by omega))
      change R.live x=true at hA; change L.live x=false at hN
      change vValue R.pos x=i-(s+2^k) at hB
      change R.neg.map (· x)=(R.pos.map (· x)).map (! ·) at hC
      change L.pos.map (· x)=List.replicate k false at hP
      change L.neg.map (· x)=List.replicate k false at hQ
      change (L.live x || R.live x)=true ∧
        vValue (orBus L.pos R.pos++[R.live]) x=i-s ∧
        (orBus L.neg R.neg++[L.live]).map (· x)=((orBus L.pos R.pos++[R.live]).map (· x)).map (! ·)
      unfold vValue at hB ⊢
      have ep : List.zipWith (·||·) (List.replicate k false) (R.pos.map (· x))=R.pos.map (· x) := by
        simpa only [Rp] using or_left_zero (R.pos.map (· x))
      have en : List.zipWith (·||·) (List.replicate k false) (R.neg.map (· x))=R.neg.map (· x) := by
        simpa only [Rn] using or_left_zero (R.neg.map (· x))
      refine ⟨by simp [hA,hN],?_,?_⟩
      · rw [List.map_append,orBus_map,List.map_singleton,hP,ep,hA,word_append,Rp,hB]
        simp [wordValue,Bool.toNat]
        omega
      · simp only [List.map_append,orBus_map,List.map_singleton,hQ,hP,en,ep,hA,hN]
        rw [hC]
        rfl

def pack_cost (k : Nat) := 3*2^k-(2*k+3)

theorem pack_charge (k : Nat) : 2*k+3≤3*2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    omega

theorem pack_cost_step (k : Nat) : pack_cost (k+1)=2*pack_cost k+2*k+1 := by
  have h := pack_charge k
  have h' := pack_charge (k+1)
  unfold pack_cost
  rw [pow_succ] at h' ⊢
  omega

theorem pack_install {X : Type} {S : Source X} (D : Nat→X→Bool) (k s : Nat) (p : Bool)
    (G : List Gate) (hG : Mono S.width G) (h : ∀ j, s≤j → j<s+2^k → MHas S G p (D j)) :
    ∃ H, Grow S.width G H (pack_cost k) ∧ Mono S.width H ∧
      MHas S H p (pack D k s).live ∧ ∀ f∈(pack D k s).pos++(pack D k s).neg, MHas S H p f := by
  induction k generalizing s G with
  | zero => exact ⟨G,grow_id hG.1,hG,h s le_rfl (by simp),by simp [pack]⟩
  | succ k ih =>
    rw [pow_succ] at h
    let l := pack D k s
    let r := pack D k (s+2^k)
    obtain ⟨H,hH,hM,hLive,hL⟩ := ih s G hG (fun j hs hj => h j hs (by omega))
    obtain ⟨J,hJ,hJM,hOn,hR⟩ := ih (s+2^k) H hM
      (fun j hs hj => m_keep hH.chain (h j (by omega) (by omega)))
    have hLo := (pack_len D k s)
    have hHi := (pack_len D k (s+2^k))
    obtain ⟨K,hK,hKM,hP⟩ := or_m_compile l.pos r.pos p (hLo.1.trans hHi.1.symm) J hJM
      (fun f hf => m_keep hJ.chain (hL f (List.mem_append_left _ hf))) (fun f hf => hR f (List.mem_append_left _ hf))
    obtain ⟨U,hU,hUM,hN⟩ := or_m_compile l.neg r.neg p (hLo.2.trans hHi.2.symm) K hKM
      (fun f hf => m_keep (hJ.chain.trans hK.chain) (hL f (List.mem_append_right _ hf)))
      (fun f hf => m_keep hK.chain (hR f (List.mem_append_right _ hf)))
    have hp := hK.chain.trans hU.chain
    obtain ⟨V,hV,hVM,hLive'⟩ := m_bin p false hUM (m_keep (hJ.chain.trans hp) hLive) (m_keep hp hOn)
    refine ⟨V,?_,hVM,hLive',fun f hf => ?_⟩
    · apply grow_le (grow_chain (grow_chain (grow_chain (grow_chain hH hJ) hK) hU) hV)
      rw [pack_cost_step,show l.pos.length=k from hLo.1,show l.neg.length=k from hLo.2]
      omega
    · change f∈(orBus l.pos r.pos++[r.live])++(orBus l.neg r.neg++[l.live]) at hf
      rcases List.mem_append.mp hf with hf|hf <;> rcases List.mem_append.mp hf with hf|hf
      · exact m_keep (hU.chain.trans hV.chain) (hP f hf)
      · obtain rfl := List.mem_singleton.mp hf
        exact m_keep (hp.trans hV.chain) hOn
      · exact m_keep hV.chain (hN f hf)
      · obtain rfl := List.mem_singleton.mp hf
        exact m_keep ((hJ.chain.trans hp).trans hV.chain) hLive

theorem packs {X : Type} {S : Source X} (D : Nat→Nat→X→Bool) (k : Nat) (L : List Nat) (p : Bool)
    (G : List Gate) (hG : Mono S.width G)
    (h : ∀ j∈L, ∀ i<2^k, MHas S G p (D j i)) :
    ∃ H, Grow S.width G H (3*2^k*L.length) ∧ Mono S.width H ∧
      ∀ j∈L, ∀ f∈(pack (D j) k 0).pos++(pack (D j) k 0).neg, MHas S H p f := by
  induction L generalizing G with
  | nil => exact ⟨G,by simpa using grow_id hG.1,hG,by simp⟩
  | cons a L ih =>
    obtain ⟨H,hH,hM,hV⟩ := ih G hG (fun j hj => h j (List.mem_cons_of_mem _ hj))
    obtain ⟨J,hJ,hM',_,hv⟩ := pack_install (D a) k 0 p H hM
      (fun j _ hi => m_keep hH.chain (h a List.mem_cons_self j (by simpa using hi)))
    refine ⟨J,grow_le (grow_chain hH hJ) ?_,hM',fun j hj f hf => ?_⟩
    · unfold pack_cost
      rw [List.length_cons,Nat.mul_succ]
      omega
    · rcases List.mem_cons.mp hj with rfl|hj
      · exact hv f hf
      · exact m_keep hJ.chain (hV j hj f hf)

def marksFn {X : Type} {b : Nat} (T : X→Finset (Fin b)) (i : Nat) (x : X) : Bool :=
  if h : i<b then decide ((⟨i,h⟩ : Fin b)∈T x) else false

theorem count_sum {X : Type} (A : Nat→X→Bool) (n : Nat) (x : X) :
    countBits A n x = ∑ i ∈ Finset.range n, (A i x).toNat := by
  induction n with
  | zero => simp [countBits]
  | succ n ih => rw [countBits,Finset.sum_range_succ,ih]

theorem count_card {X : Type} {b : Nat} (T : X→Finset (Fin b)) (n : Nat) (hn : n≤b) (x : X) :
    countBits (marksFn T) n x = ((T x).filter (fun i => i.val<n)).card := by
  rw [count_sum]
  let F := (Finset.range n).filter (fun i => marksFn T i x=true)
  have h : countBits (marksFn T) n x = F.card := by
    rw [count_sum]
    simp only [F,Finset.card_eq_sum_ones,Finset.sum_filter,Bool.toNat]
    apply Finset.sum_congr rfl
    intro i _
    cases marksFn T i x <;> rfl
  rw [← count_sum,h]
  have e : F = ((T x).filter (fun i => i.val<n)).map Fin.valEmbedding := by
    ext i
    simp only [F,Finset.mem_filter,Finset.mem_range,Finset.mem_map]
    constructor
    · intro hi
      have hI := hi.1.trans_le hn
      refine ⟨⟨i,hI⟩,⟨?_,hi.1⟩,rfl⟩
      simpa [marksFn,hI] using hi.2
    · rintro ⟨j,⟨hJ,hj⟩,rfl⟩
      exact ⟨hj,by simp [marksFn,j.isLt,hJ]⟩
  rw [e,Finset.card_map]

theorem count_total {X : Type} {b : Nat} (T : X→Finset (Fin b)) (x : X) :
    countBits (marksFn T) b x=(T x).card := by
  rw [count_card _ _ le_rfl]
  simp [Fin.isLt]

theorem ordered_indices {X : Type} {b : Nat} (T : X→Finset (Fin b)) (r : Nat) (x : X) (hr : (T x).card=r) :
    ∃ I : Fin r → Fin b,
      (∀ j : Fin r, ∀ i<b, detection (marksFn T) b r j.val i x=true ↔ i=(I j).val) ∧
      rank (T x)=∑ j : Fin r, Nat.choose (I j).val (j.val+1) := by
  have hTot : countBits (marksFn T) b x=r := (count_total T x).trans hr
  have hAll (j : Fin r) := exists_lone (marksFn T) b r j.val x j.isLt hTot
  choose i hi hm he huniq using hAll
  let I (j : Fin r) : Fin b := ⟨i j,hi j⟩
  have hI (j : Fin r) : I j∈T x := by simpa [I,marksFn,hi j] using hm j
  have hIdx (j : Fin r) : countBits (marksFn T) (I j).val x=j.val := he j
  refine ⟨I,fun j u hu => ?_,?_⟩
  · rw [detection_true _ _ _ _ _ _ hu j.isLt hTot]
    constructor
    · exact fun h => huniq j u hu h.1 h.2
    · rintro (rfl); exact ⟨hm j,he j⟩
  symm
  unfold rank
  apply Finset.sum_bij (fun j _ => I j)
  · exact fun j _ => hI j
  · intro j _ a _ h
    apply Fin.ext
    rw [← hIdx j,← hIdx a,h]
  · intro j hj
    have hMark : marksFn T j.val x=true := by simp [marksFn,j.isLt,hj]
    have hC : countBits (marksFn T) j.val x<r := by
      have h := count_mono (marksFn T) x (show j.val+1≤b by have := j.isLt; omega)
      change countBits (marksFn T) (j.val+1) x≤countBits (marksFn T) b x at h
      rw [hTot,countBits,hMark] at h
      simp [Bool.toNat] at h
      omega
    let a : Fin r := ⟨countBits (marksFn T) j.val x,hC⟩
    exact ⟨a,Finset.mem_univ _,Fin.ext ((huniq a j.val j.isLt hMark rfl).symm)⟩
  · intro j hj
    have hf := count_card T ((I j).val+1) (by have := (I j).isLt; omega) x
    have e : (T x).filter (fun y => y≤I j) = (T x).filter (fun y => y.val<(I j).val+1) := by
      ext y
      simp only [Finset.mem_filter]
      have h : y≤I j ↔ y.val<(I j).val+1 := by change y.val ≤ (I j).val ↔ _; omega
      rw [h]
    have he' : countBits (marksFn T) ((I j).val+1) x = j.val+1 := by
      rw [countBits,hIdx]
      change j.val+(marksFn T (i j) x).toNat=_
      rw [hm j]
      rfl
    rw [e,← hf,he']

abbrev Choice (b r : Nat) := {T : Finset (Fin b) // T.card=r}
abbrev ChoicePair (b r : Nat) := Choice b r × Choice b r

def bank_source (k r : Nat) (p q : Bool) : Source (ChoicePair (2^k) r) where
  width := 2*2^k
  input x := bank p x.1.val++bank q x.2.val
  length_eq := by intro x; simp [bank]; omega

theorem bank_raw (k r : Nat) (p q u : Bool) (G : List Gate) :
    ∀ i<2^k, MHas (bank_source k r p q) G (if u then q else p)
      (marksFn (fun x => (side u x).val) i) := by
  intro i hi
  cases u
  · refine raw_port _ i (by dsimp [bank_source]; omega) G _ (fun x => ?_)
    simp only [bank_source,side,marksFn,hi,dif_pos]
    rw [List.getD_append _ _ _ _ (by simpa [bank] using hi)]
    simp [bank,List.getD_eq_getElem?_getD,hi]
  · refine raw_port _ (2^k+i) (by dsimp [bank_source]; omega) G _ (fun x => ?_)
    simp only [bank_source,side,marksFn,hi,dif_pos]
    rw [List.getD_append_right _ _ _ _ (by simp [bank])]
    simp [bank,List.getD_eq_getElem?_getD,hi]

theorem functions_ext {X : Type} (A B : List (X→Bool)) (h : A.length=B.length)
    (he : ∀ x, A.map (· x)=B.map (· x)) : A=B := by
  apply List.ext_getElem h
  intro j hj hj'
  funext x
  have e := he x
  exact (by
    have l : j<(A.map (· x)).length := by simpa using hj
    have r : j<(B.map (· x)).length := by simpa using hj'
    have h' : (A.map (· x))[j]'l=(B.map (· x))[j]'r := by simp [e]
    simpa using h')

def PVec {X : Type} (A : Nat→X→Bool) (k r : Nat) (j : Fin r) : List (X→Bool) :=
  (pack (detection A (2^k) r j.val) k 0).pos

def PNeg {X : Type} (A : Nat→X→Bool) (k r : Nat) (j : Fin r) : List (X→Bool) :=
  (pack (detection A (2^k) r j.val) k 0).neg

theorem packs_values {X : Type} (k r : Nat) (T : X→Finset (Fin (2^k))) (x : X) (hr : (T x).card=r) :
    (∀ j : Fin r, vValue (PVec (marksFn T) k r j) x<2^k ∧
      (PNeg (marksFn T) k r j).map (· x) = ((PVec (marksFn T) k r j).map (· x)).map (! ·)) ∧
      rank (T x)=∑ j : Fin r, Nat.choose (vValue (PVec (marksFn T) k r j) x) (j.val+1) := by
  obtain ⟨I,hI,hRank⟩ := ordered_indices T r x hr
  have hf (j : Fin r) := pack_lone (detection (marksFn T) (2^k) r j.val) k 0 x (I j).val
    (Nat.zero_le _) (by simpa using (I j).isLt) ((hI j _ (I j).isLt).mpr rfl)
    (fun l _ hl hne => Bool.eq_false_iff.mpr (fun h => hne ((hI j l (by simpa using hl)).mp h)))
  refine ⟨fun j => ?_,?_⟩
  · have hv := (hf j).2.1
    have hh : vValue (PVec (marksFn T) k r j) x=(I j).val := by simpa [PVec] using hv
    exact ⟨hh.symm ▸ (I j).isLt,(hf j).2.2⟩
  · rw [hRank]
    apply Finset.sum_congr rfl
    intro j _
    have hv : vValue (PVec (marksFn T) k r j) x=(I j).val := by simpa [PVec] using (hf j).2.1
    rw [hv]

theorem bank_encoder (k r : Nat) (p q u : Bool) (G : List Gate) (hG : Mono (2*2^k) G)
    (hz : Has (bank_source k r p q) G (fun _ => false))
    (hT : Has (bank_source k r p q) G (fun _ => true)) :
    let A := marksFn (fun x : ChoicePair (2^k) r => (side u x).val)
    ∃ H, Grow (2*2^k) G H (8*2^k*r) ∧ Mono (2*2^k) H ∧
      ∀ j : Fin r, HasVec (bank_source k r p q) H (PVec A k r j) ∧
        HasVec (bank_source k r p q) H (inv (PVec A k r j)) := by
  let T (x : ChoicePair (2^k) r) := (side u x).val
  let A := marksFn T
  let pol := if u then q else p
  have hA := bank_raw k r p q u G
  obtain ⟨H,hH,hM,hD⟩ := detectors A pol (2^k) r G hG hA hz hT
  let J := List.range r
  obtain ⟨K,hK,hKM,hPack⟩ := packs (detection A (2^k) r) k J pol H hM
    (fun j hj => hD j (List.mem_range.mp hj))
  refine ⟨K,?_,hKM,fun j => ?_⟩
  · apply grow_le (grow_chain hH hK)
    simp only [J,List.length_range]; ring_nf; rfl
  · have hEq : inv (PVec A k r j) = PNeg A k r j := by
      apply functions_ext
      · simp [inv,PVec,PNeg,(pack_len _ _ _).1,(pack_len _ _ _).2]
      · intro x
        have he := (packs_values k r T x (side u x).property).1 j
        have e := he.2
        simp [A,inv,List.map_map,Function.comp_def,e]
    have hU (f : ChoicePair (2^k) r→Bool) (hf : f∈PVec A k r j) :
        MHas (bank_source k r p q) K pol f ∧ MHas (bank_source k r p q) K pol (fun x => !(f x)) := by
      have h := hPack j.val (List.mem_range.mpr j.isLt)
      refine ⟨h f (List.mem_append_left _ hf),h _ (List.mem_append_right _ ?_)⟩
      change (fun x => !(f x))∈PNeg A k r j
      rw [← hEq]
      exact List.mem_map.mpr ⟨f,hf,rfl⟩
    constructor
    · intro f hf
      obtain ⟨h1,h2⟩ := hU f hf
      cases ep : pol
      · exact has_congr h2 (fun x => by change ((!f x)==pol)=f x; rw [ep]; cases f x <;> rfl)
      · exact has_congr h1 (fun x => by change (f x==pol)=f x; rw [ep]; cases f x <;> rfl)
    · intro f hf
      have hx : f∈(PVec A k r j).map (fun fg x => !(fg x)) := hf
      obtain ⟨fg,hf',rfl⟩ := List.mem_map.mp hx
      obtain ⟨h1,h2⟩ := hU fg hf'
      cases ep : pol
      · exact has_congr h1 (fun x => by change (fg x==pol)=(!fg x); rw [ep]; cases fg x <;> rfl)
      · exact has_congr h2 (fun x => by change ((!fg x)==pol)=(!fg x); rw [ep]; cases fg x <;> rfl)

theorem code_cover (k r : Nat) : Nat.choose (2^k) r≤2^codeLen k r := by
  let n := Nat.choose (2^k) r-1
  by_cases h : n=0
  · change Nat.choose (2^k) r≤2^(n.log2+1)
    rw [h,Nat.log2_zero]
    dsimp [n] at h
    omega
  · have e : n < 2^(n.log2+1) := (Nat.log2_lt h).mp (Nat.lt_succ_self _)
    change Nat.choose (2^k) r ≤ 2^(n.log2+1)
    dsimp [n] at e ⊢
    omega

def sumBus {X : Type} (w : Nat) : List (List (X→Bool)) → List (X→Bool)
  | [] => zeros w
  | A::L => plus A (sumBus w L)

theorem sumBus_len {X : Type} (w : Nat) (L : List (List (X→Bool))) (h : ∀ A∈L, A.length=w) :
    (sumBus w L).length=w := by
  induction L with
  | nil => simp [sumBus,zeros]
  | cons A L ih =>
    have e := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    rw [sumBus,plus_len _ _ ((h A List.mem_cons_self).trans e.symm)]
    exact h A List.mem_cons_self

theorem sumBus_val {X : Type} (w : Nat) (L : List (List (X→Bool))) (h : ∀ A∈L, A.length=w) (x : X)
    (hB : (L.map (fun A => vValue A x)).sum<2^w) :
    vValue (sumBus w L) x=(L.map (fun A => vValue A x)).sum := by
  induction L with
  | nil => exact zeros_value w x
  | cons A L ih =>
    have hRest (A' : List (X→Bool)) (hA : A'∈L) := h A' (List.mem_cons_of_mem _ hA)
    have hw := h A List.mem_cons_self
    have hLs := sumBus_len w L hRest
    have hLt : (L.map (fun A => vValue A x)).sum<2^w := by
      change vValue A x+(L.map (fun A => vValue A x)).sum<2^w at hB
      omega
    have hVal := ih hRest hLt
    rw [sumBus,plus_val _ _ (hw.trans hLs.symm) x (by rw [hVal,hw]; exact hB),hVal]
    rfl

theorem sumBus_compile {X : Type} {S : Source X} (w : Nat) (L : List (List (X→Bool))) (G : List Gate)
    (hG : Good S.width G) (h : ∀ A∈L, A.length=w ∧ HasVec S G A) (hz : Has S G (fun _ => false)) :
    ∃ H, Grow S.width G H (12*w*L.length) ∧ HasVec S H (sumBus w L) := by
  induction L generalizing G with
  | nil => exact ⟨G,by simpa using grow_id hG,zeros_has hz _⟩
  | cons A L ih =>
    have hRest (A' : List (X→Bool)) (hA : A'∈L) := h A' (List.mem_cons_of_mem _ hA)
    obtain ⟨H,hH,hSum⟩ := ih G hG hRest hz
    have e := sumBus_len w L (fun A' hA => (hRest A' hA).1)
    obtain ⟨J,hJ,hAdd,_⟩ := addVec_compile A (sumBus w L) (fun _ => false) ((h A List.mem_cons_self).1.trans e.symm)
      hH.good (vec_keep hH.chain (h A List.mem_cons_self).2) hSum (has_keep hH.chain hz)
    refine ⟨J,?_,hAdd⟩
    apply grow_le (grow_chain hH hJ)
    rw [(h A List.mem_cons_self).1,List.length_cons,Nat.mul_succ]

def virtual {X : Type} (A : List (X→Bool)) : Source X where
  width := A.length
  input x := A.map (· x)
  length_eq := by simp

theorem virtual_raw {X : Type} (A : List (X→Bool)) (G : List Gate) : HasVec (virtual A) G A := by
  intro f hf
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hf
  subst f
  refine raw_port (virtual A) i hi G _ (fun x => ?_)
  change (A.map (· x)).getD i false=A[i] x
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

theorem choose_install {X : Type} {S : Source X} {n : Nat} (V : Fin n→List (X→Bool)) (J : List (Fin n))
    (w : Nat) (hw : 0<w) (G : List Gate) (hG : Good S.width G)
    (h : ∀ j∈J, (V j).length=w ∧ HasVec S G (V j))
    (hz : Has S G (fun _ => false)) (hT : Has S G (fun _ => true)) :
    ∃ H, Grow S.width G H (50*(n+1)*w^2*J.length) ∧
      ∀ j∈J, HasVec S H (chooseVec (V j) (j.val+1)) := by
  induction J generalizing G with
  | nil => exact ⟨G,by simpa using grow_id hG,by simp⟩
  | cons j J ih =>
    obtain ⟨H,hH,hU⟩ := ih G hG (fun i hi => h i (List.mem_cons_of_mem _ hi)) hz hT
    have hd := h j List.mem_cons_self
    obtain ⟨K,hK,hRank⟩ := chooseVec_compile (V j) (by rwa [hd.1]) (j.val+1) H hH.good
      (vec_keep hH.chain hd.2) (has_keep hH.chain hz) (has_keep hH.chain hT)
    refine ⟨K,?_,fun i hi => ?_⟩
    · apply grow_le (grow_chain hH hK)
      rw [List.length_cons,Nat.mul_succ,hd.1]
      have hie : j.val+1+1≤n+1 := by have := j.isLt; omega
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hie)) _
    · rcases List.mem_cons.mp hi with rfl|hi
      · exact hRank
      · exact vec_keep hK.chain (hU i hi)

theorem list_sum_ofFn {n : Nat} (f : Fin n→Nat) : (List.ofFn f).sum=∑ i, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ,List.sum_cons,Fin.sum_univ_succ,ih]

theorem word_block {X : Type} {S : Source X} (k r : Nat) (V : Fin r→List (X→Bool))
    (hl : ∀ j : Fin r, (V j).length=k) (hr : 0<r) (hB : r≤2^k) (target : X→Nat)
    (ht : ∀ x, target x=∑ j : Fin r, Nat.choose (vValue (V j) x) (j.val+1))
    (hBnd : ∀ x, target x < Nat.choose (2^k) r)
    (G : List Gate) (hG : Mono S.width G) (hV : ∀ j : Fin r, HasVec S G (V j) ∧ HasVec S G (inv (V j)))
    (hz : Has S G (fun _ => false)) (hT : Has S G (fun _ => true)) :
    ∃ H, Grow S.width G H (2*(100*hull k r+2)) ∧ Mono S.width H ∧
      ∃ V' : List (X→Bool), V'.length=codeLen k r ∧ HasVec S H V' ∧ HasVec S H (inv V') ∧
        ∀ x, vValue V' x=target x := by
  let W := width k r
  let L := codeLen k r
  let Z := List.ofFn (fun j : Fin r => j)
  let D := Z.flatMap V
  let src := virtual D
  have hD : HasVec S G D := by
    intro f hf
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hf
    exact (hV j).1 f hj
  have hN : HasVec S G (inv D) := by
    intro f hf
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp ha
    exact (hV j).2 _ (List.mem_map.mpr ⟨a,hj,rfl⟩)
  obtain ⟨U₀,hU₀,hF⟩ := add_const (S := src) (good_nil src.width) false
  obtain ⟨U₁,hU₁,hT'⟩ := add_const hU₀.good true
  have hF' := has_keep hU₁.chain hF
  let Vp (j : Fin r) := pad (V j) W
  have hK : k≤W := by
    unfold W width
    have := Nat.mul_le_mul_left k (show 1≤r by omega)
    omega
  have hLen (j : Fin r) : (Vp j).length=W := pad_len _ _ ((hl j).le.trans hK)
  have hAV (j : Fin r) : HasVec src U₁ (Vp j) :=
    pad_has (V j) W (fun f hf => virtual_raw D U₁ f (List.mem_flatMap.mpr ⟨j,by simp [Z],hf⟩)) hF'
  obtain ⟨U₂,hU₂,hAll⟩ := choose_install Vp Z W (width_pos k r) U₁ hU₁.good
    (fun j _ => ⟨hLen j,hAV j⟩) hF' hT'
  let enc := Z.map (fun j => chooseVec (Vp j) (j.val+1))
  have hEnc (A : List (X→Bool)) (ha : A∈enc) : A.length=W ∧ HasVec src U₂ A := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    exact ⟨(chooseVec_len _ _).trans (hLen j),hAll j hj⟩
  obtain ⟨U₃,hU₃,hSum⟩ := sumBus_compile W enc U₂ hU₂.good hEnc (has_keep hU₂.chain hF')
  let Bus := (sumBus W enc).take L
  have hSL : (sumBus W enc).length=W := sumBus_len _ _ (fun a ha => (hEnc a ha).1)
  have hLB : L≤(sumBus W enc).length := by rw [hSL]; exact code_fits _ _
  have hBus : HasVec src U₃ Bus := fun f hf => hSum f (List.mem_of_mem_take hf)
  have hBusL : Bus.length=L := by simp [Bus,List.length_take,Nat.min_eq_left hLB]
  have correct (x : X) : vValue Bus x=target x := by
    have hSum' : (enc.map (fun v => vValue v x)).sum=target x := by
      have hv (j : Fin r) : vValue (chooseVec (Vp j) (j.val+1)) x=Nat.choose (vValue (V j) x) (j.val+1) := by
        rw [chooseVec_val _ k r _ x (hLen j) hr hB (Nat.succ_le_of_lt j.isLt) (by
          rw [pad_val]; simpa [hl j] using vValue_len_lt (V j) x),pad_val]
      dsimp only [enc,Z]
      rw [List.map_map,List.map_ofFn,list_sum_ofFn,ht]
      exact Finset.sum_congr rfl (fun j _ => hv j)
    have hOk : (enc.map (fun v => vValue v x)).sum<2^W := by
      rw [hSum']
      exact (hBnd x).trans (choose_fits k r)
    have hExact := sumBus_val W enc (fun a ha => (hEnc a ha).1) x hOk
    dsimp only [Bus]
    rw [vValue_take _ _ hLB,hExact,hSum']
    exact Nat.mod_eq_of_lt ((hBnd x).trans_le (code_cover k r))
  obtain ⟨t,htLen,hPort,hPorts⟩ := map_has src U₃ Bus hBus
  have hPoly : U₃.length≤100*hull k r+2 := by
    have h₀ := (grow_chain hU₀ hU₁).size
    have h₂ := hU₂.size
    have h₃ := hU₃.size
    simp only [List.length_nil,Nat.zero_add] at h₀
    simp only [Z,List.length_ofFn] at h₂
    simp only [enc,Z,List.length_map,List.length_ofFn] at h₃
    have h := search_cost_le k r
    have hp : 100*(r+1)*W^2*r ≤ search_cost k r := by
      unfold search_cost
      change (100*(r+1)*W^2)*r ≤ ((100*(r+1)*W^2)*(k+1))*r
      apply Nat.mul_le_mul_right
      exact (by simpa using Nat.mul_le_mul_left (100*(r+1)*W^2) (Nat.succ_pos k))
    have hz := square_dom W (width_pos k r)
    have rcase : 50*(r+1)*W^2*r+12*W*r≤100*(r+1)*W^2*r := by
      rw [← Nat.add_mul]
      apply Nat.mul_le_mul_right
      nlinarith [Nat.zero_le (r*W^2)]
    omega
  obtain ⟨H,hH,hHM,hW⟩ := sim_dual D U₃ hU₃.good G hG hD hN hz hT
  let out := t.map (sig U₃ D)
  refine ⟨H,grow_le hH (Nat.mul_le_mul_left _ hPoly),hHM,out,?_,?_,?_,?_⟩
  · simp [out,htLen,hBusL,L]
  · intro f hf
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
    exact (hW i (hPort i hi)).1
  · intro f hf
    obtain ⟨f',hf',rfl⟩ := List.mem_map.mp hf
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf'
    exact (hW i (hPort i hi)).2
  · intro x
    have h := hPorts x
    change (t.map (fun i => sig U₃ D i x)) = _ at h
    have he : (out.map (· x))=(Bus.map (· x)) := by
      simpa [out,List.map_map,Function.comp_def] using h
    exact (congrArg wordValue he).trans (correct x)

theorem length_word {L : Nat} (w : List Bool) (hw : w.length=L) :
    ∃ x : Address L, List.ofFn x=w := by
  subst L
  exact ⟨fun i => w[i.val],List.ofFn_getElem⟩

theorem table_from_address (k r s : Nat) (p q : Bool) (A : Nat→Nat→Bool)
    (hr : 0 < r) (hk : 2*r≤2^k) (h : AddressFits k r A s) :
    TableFits k r p q A (2*s+16*2^k*r+65536*hull k r) := by
  let b := 2^k
  let L := codeLen k r
  let S := bank_source k r p q
  let X := ChoicePair b r
  let TL (x : X) := x.1.val
  let TR (x : X) := x.2.val
  obtain ⟨C,hC,hBack,hOut,hSize,hVal⟩ := h
  have hR : r≤2^k := by omega
  obtain ⟨G₀,h₀,hM,hF⟩ := m_const (S := S) (mono_nil S.width) false
  obtain ⟨G₁,h₁,hM',hT⟩ := m_const hM true
  have hF' := has_keep h₁.chain hF
  obtain ⟨G₂,h₂,hM₂,hL⟩ := bank_encoder k r p q false G₁ hM' hF' hT
  obtain ⟨G₃,h₃,hM₃,hR'⟩ := bank_encoder k r p q true G₂ hM₂ (has_keep h₂.chain hF') (has_keep h₂.chain hT)
  have hFlat := h₂.chain.trans h₃.chain
  have hZ := has_keep hFlat hF'
  have hOne := has_keep hFlat hT
  let V := PVec (marksFn TL) k r
  let W := PVec (marksFn TR) k r
  have hl (j : Fin r) : (V j).length=k := (pack_len _ _ _).1
  have hw (j : Fin r) : (W j).length=k := (pack_len _ _ _).1
  have leftVal (x : X) : rank (TL x)=∑ j : Fin r, Nat.choose (vValue (V j) x) (j.val+1) :=
    (packs_values k r TL x x.1.property).2
  have rightVal (x : X) : rank (TR x)=∑ j : Fin r, Nat.choose (vValue (W j) x) (j.val+1) :=
    (packs_values k r TR x x.2.property).2
  have HSpec (j : Fin r) : HasVec S G₃ (V j) ∧ HasVec S G₃ (inv (V j)) :=
    ⟨vec_keep h₃.chain (hL j).1,vec_keep h₃.chain (hL j).2⟩
  obtain ⟨G₄,h₄,hM₄,LB,hLL,hLB,hInvL,hVL⟩ := word_block k r V hl hr hR (fun x => rank (TL x)) leftVal
    (fun x => by rw [← x.1.property]; exact rank_bound (TL x)) G₃ hM₃ HSpec hZ hOne
  have HSpec' (j : Fin r) : HasVec S G₄ (W j) ∧ HasVec S G₄ (inv (W j)) :=
    ⟨vec_keep h₄.chain (hR' j).1,vec_keep h₄.chain (hR' j).2⟩
  obtain ⟨G₅,h₅,hM₅,RB,hRR,hRB,hInvR,hVR⟩ := word_block k r W hw hr hR (fun x => rank (TR x)) rightVal
    (fun x => by rw [← x.2.property]; exact rank_bound (TR x)) G₄ hM₄ HSpec' (has_keep h₄.chain hZ) (has_keep h₄.chain hOne)
  let full := LB++RB
  have hFull : full.length=2*L := by simp [full,hLL,hRR]; omega
  have ha : HasVec S G₅ full := by
    intro f hf
    exact (List.mem_append.mp hf).elim (fun he => has_keep h₅.chain (hLB f he)) (hRB f)
  have hn : HasVec S G₅ (inv full) := by
    intro f hf
    change f∈inv (LB++RB) at hf
    rw [inv,List.map_append] at hf
    exact (List.mem_append.mp hf).elim (fun he => has_keep h₅.chain (hInvL f he)) (hInvR f)
  have hp := h₄.chain.trans h₅.chain
  obtain ⟨G₆,h₆,hM₆,hDone⟩ := sim_dual full C.gates (by rw [hFull]; exact ⟨hC,hBack⟩) G₅ hM₅ ha hn
    (has_keep hp hZ) (has_keep hp hOne)
  obtain ⟨o,ho,hOut'⟩ := (hDone C.output (by rw [hFull]; exact hOut)).1
  refine ⟨⟨G₆,o⟩,hM₆.2,hM₆.1.2,ho,?_,fun t u ht hu => ?_⟩
  · have v1 := (grow_chain h₀ h₁).size
    have v2 := h₂.size; have v3 := h₃.size; have v4 := h₄.size; have v5 := h₅.size; have v6 := h₆.size
    have hp := hull_pos k r
    change C.gates.length ≤ s at hSize
    change G₆.length ≤ 2*s+16*2^k*r+65536*hull k r
    simp only [List.length_nil,Nat.zero_add] at v1
    simp only [Nat.mul_assoc] at v2 v3 ⊢
    omega
  · let x : X := (⟨t,ht⟩,⟨u,hu⟩)
    change (exec G₆ (S.input x)).getD o false = _
    rw [hOut' x]
    obtain ⟨a,ha'⟩ := length_word (L := L) (LB.map (· x)) (by simp [hLL,L])
    obtain ⟨z,hz'⟩ := length_word (L := L) (RB.map (· x)) (by simp [hRR,L])
    have hLVal : binaryValue a=rank t := by rw [binaryValue,ha']; exact hVL x
    have hRVal : binaryValue z=rank u := by rw [binaryValue,hz']; exact hVR x
    have hA := hVal a z
    unfold sig
    dsimp only [full]
    rw [List.map_append,← ha',← hz']
    change (C.wires (List.ofFn a++List.ofFn z)).getD C.output false = _
    rw [hA,hLVal,hRVal,if_pos ⟨by rw [← ht]; exact rank_bound t,by rw [← hu]; exact rank_bound u⟩]

end PEqualNP.Outside.L_lib_2162_aux

theorem PEqualNP.Outside.L_lib_2162 :
    ∀ (k r : Nat) (leftMarks rightMarks : Bool) (A : Nat → Nat → Bool),
  0 < r → 2*r ≤ 2^k →
  let b := 2^k
  let M := Nat.choose b r
  let L := Nat.log2 (M-1)+1
  let value := fun (bits : Fin L → Bool) => (Finset.univ : Finset (Fin L)).sum
    (fun j => if bits j then 2^j.val else 0)
  let rank := fun (S : Finset (Fin b)) => S.sum (fun i => Nat.choose i.val ((S.filter (fun y => y ≤ i)).card))
  let bank := fun (pol : Bool) (T : Finset (Fin b)) =>
    List.ofFn (fun x : Fin b => decide (x ∈ T) == pol)
  let addressFits := fun (budget : Nat) =>
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*L) C ∧
      C.output < 2*L+C.size ∧ C.size ≤ budget ∧
      ∀ a z : Fin L → Bool, (C.wires (List.ofFn a ++ List.ofFn z)).getD C.output false =
        (if value a < M ∧ value z < M then A (value a) (value z) else false)
  let tableFits := fun (limit : Nat) =>
    ∃ P : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 P ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*b) P ∧
      P.output < 2*b+P.size ∧ P.size ≤ limit ∧
      ∀ S T : Finset (Fin b), S.card = r → T.card = r →
        (P.wires (bank leftMarks S ++ bank rightMarks T)).getD P.output false = A (rank S) (rank T)
  let H := 65536*(r+1)^4*(k+1)^4
  ∀ s : Nat, (addressFits s → tableFits (2*s+16*b*r+H)) ∧
    (tableFits s → addressFits (s+8*b*r+H)) := by
  intro k r p q A hr hk
  dsimp only
  intro s
  constructor
  · simpa only [PEqualNP.Outside.L_lib_2162_aux.AddressFits,PEqualNP.Outside.L_lib_2162_aux.TableFits,
      PEqualNP.Outside.L_lib_2162_aux.binary_sum,PEqualNP.Outside.L_lib_2162_aux.codeLen,
      PEqualNP.Outside.L_lib_2162_aux.bank,PEqualNP.Outside.L_lib_2162_aux.rank,
      PEqualNP.Outside.L_lib_2162_aux.hull,Nat.mul_assoc] using
      PEqualNP.Outside.L_lib_2162_aux.table_from_address k r s p q A hr hk
  · simpa only [PEqualNP.Outside.L_lib_2162_aux.AddressFits,PEqualNP.Outside.L_lib_2162_aux.TableFits,
      PEqualNP.Outside.L_lib_2162_aux.binary_sum,PEqualNP.Outside.L_lib_2162_aux.codeLen,
      PEqualNP.Outside.L_lib_2162_aux.bank,PEqualNP.Outside.L_lib_2162_aux.rank,
      PEqualNP.Outside.L_lib_2162_aux.hull,Nat.mul_assoc] using
      PEqualNP.Outside.L_lib_2162_aux.address_from_table k r s p q A hr hk
