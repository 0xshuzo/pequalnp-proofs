import Mathlib
namespace RingContraction
def ang (a j : Nat) := if j < a then min 10 j else (10 + min 10 (j-(a+a%2)))%20

private theorem ang_lt (a j : Nat) : ang a j < 20 := by unfold ang;split <;>omega

private theorem arc_step (a b j : Nat) (ha : 10≤a) (hb : 10+a%2≤b) (hj : j < a+b) :
    ang a ((j+1)%(a+b)) = ang a j ∨
     (ang a ((j+1)%(a+b))=(ang a j+1)%20 ∧ j%2=(ang a j)%2) := by
  by_cases mid : j+1 < a+b
  · rw [Nat.mod_eq_of_lt mid]
    unfold ang
    simp only [Nat.min_def]
    split_ifs <;> omega
  · have wrap : j+1=a+b := by omega
    rw [wrap,Nat.mod_self]
    unfold ang
    simp only [Nat.min_def]
    split_ifs <;> omega


end RingContraction
namespace RingContraction
def Stepping (a b : Nat) := ∃ f : Nat→Nat, f 0=0 ∧ f a=10 ∧ ∀ j < a+b,
    f ((j+1)%(a+b))=f j ∨ (f ((j+1)%(a+b))=(f j+1)%20 ∧ j%2=(f j)%2)

def stepsTaken (f : Nat→Nat) (m : Nat) : Nat→Nat
  | 0 => 0
  | n+1 => stepsTaken f m n + (if f ((n+1)%m) = f (n%m) then 0 else 1)

theorem exact_angular_condition (a b : Nat) (bh : 0 < b) :
    Stepping a b ↔ 10 ≤ a ∧ 10+a%2 ≤ b := by
  constructor
  · rintro ⟨f,z,t,act⟩
    let m := a+b
    let L := stepsTaken f m
    have pos : 0 < m := by dsimp [m];omega
    have inside : a < m := by dsimp [m];omega
    have lift : ∀ k, k ≤ m → L k%20=f (k%m) := by
      intro k
      induction k with
      | zero => simp [L,stepsTaken,z]
      | succ k ih =>
        intro le
        have lt : k < m := le
        have modk := Nat.mod_eq_of_lt lt
        have prev := ih (Nat.le_of_lt lt)
        have h := act k lt
        change (L k+(if f ((k+1)%m)=f (k%m) then 0 else 1))%20=_
        by_cases same : f ((k+1)%m)=f (k%m)
        · rw [if_pos same,Nat.add_zero,prev,same]
        · rw [if_neg same]
          have go := h.resolve_left (fun eq => same (modk ▸ eq))
          rw [modk] at prev
          rw [go.1,←prev]
          omega
    have unit (k : Nat) : L k ≤ L (k+1) ∧ L (k+1) ≤ L k+1 := by
      change _ ≤ L k+(if _ then 0 else 1) ∧ L k+(if _ then 0 else 1) ≤ _
      split <;> omega
    have interval (k d : Nat) : L k ≤ L (k+d) ∧ L (k+d) ≤ L k+d := by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [Nat.add_succ]
        have h := unit (k+d)
        omega
    have xa : L a%20=10 := by simpa only [Nat.mod_eq_of_lt inside,t] using lift a (Nat.le_of_lt inside)
    have xm : L m%20=0 := by simpa only [Nat.mod_self,z] using lift m (Nat.le_refl _)
    have r1 := interval 0 a
    have r2 := interval a b
    have initial : L 0=0 := rfl
    rw [Nat.zero_add,initial] at r1
    change L a ≤ L m ∧ L m ≤ L a+b at r2
    have minb : L a+10 ≤ L m := by omega
    refine ⟨by omega,?_⟩
    by_cases even : a%2=0
    · omega
    have first := act a inside
    have wait : f ((a+1)%m)=f a := first.resolve_right (by rw [t]; omega)
    have pause : L (a+1)=L a := by
      change L a+(if f ((a+1)%m)=f (a%m) then 0 else 1)=L a
      rw [Nat.mod_eq_of_lt inside,if_pos wait,Nat.add_zero]
    have rem := (interval (a+1) (b-1)).2
    have total : a+1+(b-1)=m := by dsimp [m];omega
    rw [total,pause] at rem
    omega
  · rintro ⟨ha,hb⟩
    refine ⟨ang a,?_,?_,fun j h=>arc_step a b j ha hb h⟩
    · simp [ang,show 0 < a by omega]
    · simp [ang]
end RingContraction
