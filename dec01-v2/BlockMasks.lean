import Mathlib
namespace MatchingRectangleFloor.BlockMasks
open Finset
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
abbrev Rest (q : V→C) (r : C→V) := {v : V // v≠r (q v)}
def observed (q : V→C) (m : V→Bool) (c : C) := univ.filter (fun v => q v=c ∧ m v=true)
def Balanced (q : V→C) (m : V→Bool) := ∀c,Even (observed q m c).card
def put (q : V→C) (r : C→V) (x : Rest q r→Bool) (y : C→Bool) (v : V) :=
  if h : v=r (q v) then y (q v) else x ⟨v,h⟩
def keep (q : V→C) (r : C→V) (m : V→Bool) : Rest q r→Bool := fun v => m v

theorem restore (q : V→C) (r : C→V) (m : V→Bool) : put q r (keep q r m) (fun c=>m (r c))=m := by
  funext v
  by_cases e : v=r (q v)
  · simp only [put,dif_pos e];exact congrArg m e.symm
  · simp [put,e,keep]

theorem keep_put (q : V→C) (r : C→V) (x : Rest q r→Bool) (y : C→Bool) : keep q r (put q r x y)=x := by
  funext v
  simp [keep,put,v.property]

theorem rep_put (q : V→C) (r : C→V) (sec : ∀c,q (r c)=c)
    (x : Rest q r→Bool) (y : C→Bool) (c : C) : put q r x y (r c)=y c := by
  have atRep : r c=r (q (r c)) := congrArg r (sec c).symm
  simp only [put,dif_pos atRep,sec]

def fullEquiv (q : V→C) (r : C→V) (sec : ∀c,q (r c)=c) :
    ((Rest q r→Bool) × (C→Bool)) ≃ (V→Bool) where
  toFun z := put q r z.1 z.2
  invFun m := (keep q r m,fun c=>m (r c))
  left_inv z := Prod.ext (keep_put _ _ _ _) (funext (rep_put q r sec _ _))
  right_inv m := restore q r m

theorem block_count (q : V→C) (r : C→V) (sec : ∀c,q (r c)=c)
    (x : Rest q r→Bool) (y : C→Bool) (c : C) :
    (observed q (put q r x y) c).card =
    (observed q (put q r x (fun _=>false)) c).card+(if y c then 1 else 0) := by
  let base := observed q (put q r x (fun _=>false)) c
  have missing : r c∉base := by simp [base,observed,rep_put q r sec]
  have e : observed q (put q r x y) c=if y c then insert (r c) base else base := by
    ext v
    by_cases cl : q v=c
    · by_cases rep : v=r c
      · subst v;cases b : y c <;> simp [base,observed,sec,rep_put q r sec,b]
      · have far : v≠r (q v) := by simpa only [cl] using rep
        cases b : y c <;> simp [base,observed,cl,put,far,rep,b]
    · have far : v≠r c := fun e => cl ((congrArg q e).trans (sec c))
      cases b : y c <;> simp [base,observed,cl,far,b]
  rw [e]
  cases b : y c <;> simp [b,missing,base]

def correct (q : V→C) (r : C→V) (x : Rest q r→Bool) (c : C) :=
  decide ((observed q (put q r x (fun _=>false)) c).card % 2 = 1)

theorem balanced_iff (q : V→C) (r : C→V) (sec : ∀c,q (r c)=c)
    (x : Rest q r→Bool) (y : C→Bool) : Balanced q (put q r x y) ↔ y=correct q r x := by
  constructor
  · intro h
    funext c
    have e := h c
    rw [block_count q r sec,Nat.even_iff] at e
    unfold correct
    cases b : y c <;> simp [b] at e ⊢ <;> omega
  · rintro rfl c
    rw [block_count q r sec,Nat.even_iff]
    unfold correct
    split_ifs <;> simp_all <;> omega

def evenEquiv (q : V→C) (r : C→V) (sec : ∀c,q (r c)=c) :
    (Rest q r→Bool) ≃ {m : V→Bool // Balanced q m} where
  toFun x := ⟨put q r x (correct q r x),(balanced_iff q r sec _ _).mpr rfl⟩
  invFun m := keep q r m.val
  left_inv x := keep_put _ _ _ _
  right_inv m := by
    apply Subtype.ext
    have b : Balanced q (put q r (keep q r m.val) (fun c=>m.val (r c))) := by
      rw [restore];exact m.property
    have y := (balanced_iff q r sec _ _).mp b
    change put q r (keep q r m.val) (correct q r (keep q r m.val))=m.val
    rw [←y,restore]

theorem exact_card (q : V→C) (r : C→V) (sec : ∀c,q (r c)=c) :
    Nat.card {m : V→Bool // Balanced q m}*2^(Fintype.card C)=2^(Fintype.card V) := by
  classical
  have c := Nat.card_congr (fullEquiv q r sec)
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=C→Bool),Nat.card_eq_fintype_card (α:=V→Bool)] at c
  rw [←Nat.card_congr (evenEquiv q r sec)]
  simpa only [Fintype.card_fun,Fintype.card_bool] using c
end MatchingRectangleFloor.BlockMasks
