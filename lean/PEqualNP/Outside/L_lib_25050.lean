import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25050

open PEqualNP.UniformTemplate

theorem foldBit (ys : List Nat) (p : Nat → Bool) (a i : Nat) :
    ((ys.foldl (fun b t => if p t then b ||| (1 <<< t) else b) a).testBit i) =
    (a.testBit i || (ys.contains i && p i)) := by
  induction ys generalizing a with
  | nil => simp
  | cons t ys ih =>
    rw [List.foldl_cons, ih]
    by_cases e : t=i
    · subst t
      cases hp : p i <;> simp [Nat.testBit_or, Nat.one_shiftLeft]
    · cases hp : p t <;> simp [Nat.testBit_or, Nat.one_shiftLeft, e, Ne.symm e]

theorem maskBit (N : Nat) (p : Nat → Bool) (i : Nat) :
    (maskOf N p).testBit i = (decide (i<N) && p i) := by
  rw [maskOf,foldBit]
  simp

def Small (N x : Nat) : Prop := ∀ (i : Nat), N ≤ i → x.testBit i = false

theorem relSmall {N : Nat} {l : List Nat} (h : ∀ a∈l, Small N a) (i : Nat) :
    Small N (getRel l i) := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD]
  cases e : l[i-1]? with
  | none => simp [Small]
  | some v => exact h _ (List.mem_of_getElem? e)

theorem evalSmall (n r m : Nat) (prv cur : List Nat)
    (hp : ∀ a∈prv, Small (n^r) a) (hc : ∀ a∈cur, Small (n^r) a) (g : Rule) :
    Small (n^r) (evalRule n r m prv cur g) := by
  have p := relSmall hp
  have c := relSmall hc
  intro k hk
  cases g <;> simp [evalRule,maskBit,Nat.not_lt.mpr hk,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,p _ k hk,c _ k hk]

theorem foldSmall (n r m : Nat) (rules : List Rule) (prv cur : List Nat)
    (hp : ∀ a∈prv, Small (n^r) a) (hc : ∀ a∈cur, Small (n^r) a) :
    ∀ z∈rules.foldl (fun acc rl => acc++[evalRule n r m prv acc rl]) cur, Small (n^r) z := by
  induction rules generalizing cur with
  | nil => exact hc
  | cons rl rest ih =>
    apply ih
    intro a h
    simp only [List.mem_append,List.mem_singleton] at h
    rcases h with h|rfl
    · exact hc a h
    · exact evalSmall n r m prv cur hp hc rl

theorem iterRound (n r m : Nat) (T : List Rule) (k : Nat) (s : List Nat) :
    iter n r m T (k+1) s=round n r m T (iter n r m T k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    change iter n r m T (k+1) (round n r m T s) =
      round n r m T (iter n r m T k (round n r m T s))
    exact ih _

theorem allSmall (n r m : Nat) (T : List Rule) (k : Nat) (s : List Nat)
    (h : ∀ a∈s,Small (n^r) a) : ∀ a∈iter n r m T k s,Small (n^r) a := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [iterRound]
    exact foldSmall n r m T _ [] ih (by simp)

theorem replaceSelf (n t : Nat) : setDig n t 1 (t%n)=t := by
  simp only [setDig,dig,Nat.sub_self,Nat.pow_zero,Nat.div_one,Nat.mul_one]
  exact Nat.sub_add_cancel (Nat.mod_le _ _)

def univ (n W : Nat) : Nat :=
  let U := 2^(n^3)-1
  U ^^^ maskOf (n^3) (fun t => (List.range n).any fun v =>
    (U ^^^ W).testBit (setDig n t 1 v))

theorem univFull (n W : Nat) (hn : 0<n) (hw : Small (n^3) W) :
    univ n W = 2^(n^3)-1 ↔ W=2^(n^3)-1 := by
  let U := 2^(n^3)-1
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro t
    by_cases ht : t<n^3
    · have hh := congrArg (fun q : Nat => q.testBit t) h
      have hno : ((List.range n).any fun v => (U ^^^ W).testBit (setDig n t 1 v))=false := by
        simpa [univ,maskBit,ht,U,Nat.testBit_xor] using hh
      have tx : (U ^^^ W).testBit t=false := by
        by_cases b : (U ^^^ W).testBit t=true
        · have yes : ((List.range n).any fun v => (U ^^^ W).testBit (setDig n t 1 v)) = true := List.any_eq_true.mpr ⟨t%n,List.mem_range.mpr (Nat.mod_lt _ hn),
            by rwa [replaceSelf]⟩
          rw [yes] at hno
          contradiction
        · cases f : (U ^^^ W).testBit t <;> simp_all
      simpa [U,Nat.testBit_xor,ht] using tx
    · simp [ht,hw t (Nat.le_of_not_gt ht)]
  · intro h
    subst W
    apply Nat.eq_of_testBit_eq
    intro t
    have z : ((List.range n).any fun v =>
      ((2^(n^3)-1) ^^^ (2^(n^3)-1)).testBit (setDig n t 1 v))=false := by simp
    rw [show univ n (2^(n^3)-1) = (2^(n^3)-1) ^^^ maskOf (n^3) (fun t => (List.range n).any fun v =>
      ((2^(n^3)-1) ^^^ (2^(n^3)-1)).testBit (setDig n t 1 v)) by rfl, Nat.testBit_xor, maskBit,z]
    simp

theorem andFull {N a b : Nat} (ha : Small N a) (hb : Small N b) :
    a &&& b = 2^N-1 ↔ a=2^N-1 ∧ b=2^N-1 := by
  constructor
  · intro eq
    have h (i : Nat) (hi : i<N) : a.testBit i=true ∧ b.testBit i=true := by
      have bit := congrArg (fun x : Nat=>x.testBit i) eq
      simpa [Nat.testBit_and,hi] using bit
    constructor <;> apply Nat.eq_of_testBit_eq <;> intro i
    · by_cases hi : i<N
      · simp [hi,(h i hi).1]
      · simp [hi,ha i (by omega)]
    · by_cases hi : i<N
      · simp [hi,(h i hi).2]
      · simp [hi,hb i (by omega)]
  · rintro ⟨rfl,rfl⟩
    simp

theorem foldAppend (n r m : Nat) (p a : List Nat) (l : List Rule) :
    ∃ q, l.foldl (fun acc rl => acc ++ [evalRule n r m p acc rl]) a = a ++ q ∧ q.length=l.length := by
  induction l generalizing a with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons g l ih =>
    obtain ⟨q,h,k⟩ := ih (a++[evalRule n r m p a g])
    exact ⟨_::q,by simpa [List.foldl_cons,List.append_assoc] using h,by simp [k]⟩

theorem rdLen (n r m : Nat) (p : List Nat) (T : List Rule) :
    (round n r m T p).length=T.length := by
  obtain ⟨q,h,k⟩ := foldAppend n r m p [] T
  simpa [PEqualNP.UniformTemplate.round,h] using k

theorem rdExt (n r m : Nat) (p : List Nat) (T : List Rule) (i : Nat) :
    ∃ q, round n r m T p=round n r m (T.take i) p++q := by
  obtain ⟨q,e,_⟩ := foldAppend n r m p (round n r m (T.take i) p) (T.drop i)
  refine ⟨q,?_⟩
  rw [←e]
  unfold PEqualNP.UniformTemplate.round
  rw [←List.foldl_append,List.take_append_drop]

theorem rdSame (n r m : Nat) (p : List Nat) (T : List Rule) (j i : Nat)
    (h : j-1<min i T.length) :
    getRel (round n r m (T.take i) p) j=getRel (round n r m T p) j := by
  obtain ⟨q,e⟩ := rdExt n r m p T i
  rw [e,getRel,getRel,List.getD_append]
  simpa [rdLen] using h

theorem rdAt (n r m : Nat) (p : List Nat) (T : List Rule) (i : Nat) (hi : i<T.length) :
    getRel (round n r m T p) (i+1) = evalRule n r m p (round n r m (T.take i) p) T[i] := by
  rw [←rdSame n r m p T (i+1) (i+1) (by omega)]
  rw [List.take_succ_eq_append_getElem hi]
  simp only [PEqualNP.UniformTemplate.round,List.foldl_append,List.foldl_cons,List.foldl_nil,getRel,Nat.add_sub_cancel]
  rw [List.getD_append_right]
  · rw [show ((T.take i).foldl (fun cur rl => cur ++ [evalRule n r m p cur rl]) []).length=i by
          change (round n r m (T.take i) p).length=i; rw [rdLen,List.length_take,Nat.min_eq_left (by omega)]]
    simp
  · change (round n r m (T.take i) p).length ≤ i
    rw [rdLen,List.length_take]
    exact Nat.min_le_left _ _
theorem univSmall (n W : Nat) : Small (n^3) (univ n W) := by
  intro i hi
  simp [univ,Nat.testBit_xor,maskBit,Nat.not_lt.mpr hi]

end PEqualNP.Outside.L_lib_25050

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_25050 :
∀ n m k : ℕ, 1 ≤ n →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 26, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.ex 1 3, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.and 1 5, PEqualNP.UniformTemplate.Rule.ex 1 6, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.not 4, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.not 13, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.and 14 16, PEqualNP.UniformTemplate.Rule.and 9 10, PEqualNP.UniformTemplate.Rule.and 11 18, PEqualNP.UniformTemplate.Rule.and 12 19, PEqualNP.UniformTemplate.Rule.and 17 20, PEqualNP.UniformTemplate.Rule.ex 3 21, PEqualNP.UniformTemplate.Rule.ex 2 22, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.and 8 24, PEqualNP.UniformTemplate.Rule.or 1 25, PEqualNP.UniformTemplate.Rule.not 26, PEqualNP.UniformTemplate.Rule.ex 1 27, PEqualNP.UniformTemplate.Rule.not 28, PEqualNP.UniformTemplate.Rule.prev 52, PEqualNP.UniformTemplate.Rule.and 2 30, PEqualNP.UniformTemplate.Rule.ex 1 31, PEqualNP.UniformTemplate.Rule.and 5 30, PEqualNP.UniformTemplate.Rule.ex 1 33, PEqualNP.UniformTemplate.Rule.not 30, PEqualNP.UniformTemplate.Rule.not 2, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.and 36 37, PEqualNP.UniformTemplate.Rule.not 5, PEqualNP.UniformTemplate.Rule.not 10, PEqualNP.UniformTemplate.Rule.and 39 40, PEqualNP.UniformTemplate.Rule.not 32, PEqualNP.UniformTemplate.Rule.not 34, PEqualNP.UniformTemplate.Rule.and 38 41, PEqualNP.UniformTemplate.Rule.and 42 44, PEqualNP.UniformTemplate.Rule.and 43 45, PEqualNP.UniformTemplate.Rule.and 15 46, PEqualNP.UniformTemplate.Rule.ex 3 47, PEqualNP.UniformTemplate.Rule.ex 2 48, PEqualNP.UniformTemplate.Rule.not 49, PEqualNP.UniformTemplate.Rule.and 35 50, PEqualNP.UniformTemplate.Rule.or 30 51, PEqualNP.UniformTemplate.Rule.not 52, PEqualNP.UniformTemplate.Rule.ex 1 53, PEqualNP.UniformTemplate.Rule.not 54, PEqualNP.UniformTemplate.Rule.and 29 55]
  let s : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)
  (PEqualNP.UniformTemplate.getRel s 56 = 2 ^ (n ^ 3) - 1 ↔
    (PEqualNP.UniformTemplate.getRel s 26 = 2 ^ (n ^ 3) - 1 ∧ PEqualNP.UniformTemplate.getRel s 52 = 2 ^ (n ^ 3) - 1)) := by
  intro n m k hn
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 26, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.ex 1 3, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.and 1 5, PEqualNP.UniformTemplate.Rule.ex 1 6, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.not 4, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.not 13, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.and 14 16, PEqualNP.UniformTemplate.Rule.and 9 10, PEqualNP.UniformTemplate.Rule.and 11 18, PEqualNP.UniformTemplate.Rule.and 12 19, PEqualNP.UniformTemplate.Rule.and 17 20, PEqualNP.UniformTemplate.Rule.ex 3 21, PEqualNP.UniformTemplate.Rule.ex 2 22, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.and 8 24, PEqualNP.UniformTemplate.Rule.or 1 25, PEqualNP.UniformTemplate.Rule.not 26, PEqualNP.UniformTemplate.Rule.ex 1 27, PEqualNP.UniformTemplate.Rule.not 28, PEqualNP.UniformTemplate.Rule.prev 52, PEqualNP.UniformTemplate.Rule.and 2 30, PEqualNP.UniformTemplate.Rule.ex 1 31, PEqualNP.UniformTemplate.Rule.and 5 30, PEqualNP.UniformTemplate.Rule.ex 1 33, PEqualNP.UniformTemplate.Rule.not 30, PEqualNP.UniformTemplate.Rule.not 2, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.and 36 37, PEqualNP.UniformTemplate.Rule.not 5, PEqualNP.UniformTemplate.Rule.not 10, PEqualNP.UniformTemplate.Rule.and 39 40, PEqualNP.UniformTemplate.Rule.not 32, PEqualNP.UniformTemplate.Rule.not 34, PEqualNP.UniformTemplate.Rule.and 38 41, PEqualNP.UniformTemplate.Rule.and 42 44, PEqualNP.UniformTemplate.Rule.and 43 45, PEqualNP.UniformTemplate.Rule.and 15 46, PEqualNP.UniformTemplate.Rule.ex 3 47, PEqualNP.UniformTemplate.Rule.ex 2 48, PEqualNP.UniformTemplate.Rule.not 49, PEqualNP.UniformTemplate.Rule.and 35 50, PEqualNP.UniformTemplate.Rule.or 30 51, PEqualNP.UniformTemplate.Rule.not 52, PEqualNP.UniformTemplate.Rule.ex 1 53, PEqualNP.UniformTemplate.Rule.not 54, PEqualNP.UniformTemplate.Rule.and 29 55]
  let Z := T.map fun _ => (0 : Nat)
  change (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 3 m T k Z) 56 = 2^(n^3)-1 ↔
    PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 3 m T k Z) 26 = 2^(n^3)-1 ∧
    PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 3 m T k Z) 52 = 2^(n^3)-1)
  have tr (p : List Nat) : PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.round n 3 m T p) 56 =
      PEqualNP.Outside.L_lib_25050.univ n (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.round n 3 m T p) 26) &&&
      PEqualNP.Outside.L_lib_25050.univ n (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.round n 3 m T p) 52) := by
    have ht : T.length=56 := rfl
    have same (j i : Nat) (h : j-1<min i 56) :=
      PEqualNP.Outside.L_lib_25050.rdSame n 3 m p T j i (by simpa [ht] using h)
    have e27 := PEqualNP.Outside.L_lib_25050.rdAt n 3 m p T 26 (by omega)
    have e28 := PEqualNP.Outside.L_lib_25050.rdAt n 3 m p T 27 (by omega)
    have e29 := PEqualNP.Outside.L_lib_25050.rdAt n 3 m p T 28 (by omega)
    have e53 := PEqualNP.Outside.L_lib_25050.rdAt n 3 m p T 52 (by omega)
    have e54 := PEqualNP.Outside.L_lib_25050.rdAt n 3 m p T 53 (by omega)
    have e55 := PEqualNP.Outside.L_lib_25050.rdAt n 3 m p T 54 (by omega)
    have e56 := PEqualNP.Outside.L_lib_25050.rdAt n 3 m p T 55 (by omega)
    rw [show T[26] = .not 26 from rfl, PEqualNP.UniformTemplate.evalRule, same 26 26 (by decide)] at e27
    rw [show T[27] = .ex 1 27 from rfl, PEqualNP.UniformTemplate.evalRule, same 27 27 (by decide),e27] at e28
    rw [show T[28] = .not 28 from rfl, PEqualNP.UniformTemplate.evalRule, same 28 28 (by decide),e28] at e29
    rw [show T[52] = .not 52 from rfl, PEqualNP.UniformTemplate.evalRule, same 52 52 (by decide)] at e53
    rw [show T[53] = .ex 1 53 from rfl, PEqualNP.UniformTemplate.evalRule, same 53 53 (by decide),e53] at e54
    rw [show T[54] = .not 54 from rfl, PEqualNP.UniformTemplate.evalRule, same 54 54 (by decide),e54] at e55
    rw [show T[55] = .and 29 55 from rfl, PEqualNP.UniformTemplate.evalRule, same 29 55 (by decide), same 55 55 (by decide), e29, e55] at e56
    exact e56
  cases k with
  | zero =>
    have nz : 0 ≠ 2^(n^3)-1 := by
      have hp : 0<n^3 := Nat.pow_pos (by omega)
      have q : 1<2^(n^3) := Nat.one_lt_two_pow (by omega)
      omega
    change (0 = 2^(n^3)-1 ↔ 0 = 2^(n^3)-1 ∧ 0 = 2^(n^3)-1)
    simp [nz]
  | succ k =>
    have zz : ∀ a∈Z, PEqualNP.Outside.L_lib_25050.Small (n^3) a := by
      intro a ha
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
      simp [PEqualNP.Outside.L_lib_25050.Small]
    have bounded := PEqualNP.Outside.L_lib_25050.allSmall n 3 m T (k+1) Z zz
    have b26 := PEqualNP.Outside.L_lib_25050.relSmall bounded 26
    have b52 := PEqualNP.Outside.L_lib_25050.relSmall bounded 52
    rw [PEqualNP.Outside.L_lib_25050.iterRound] at b26 b52 ⊢
    rw [tr, PEqualNP.Outside.L_lib_25050.andFull
          (PEqualNP.Outside.L_lib_25050.univSmall n _)
          (PEqualNP.Outside.L_lib_25050.univSmall n _),
        PEqualNP.Outside.L_lib_25050.univFull n _ (by omega) b26,
        PEqualNP.Outside.L_lib_25050.univFull n _ (by omega) b52]
