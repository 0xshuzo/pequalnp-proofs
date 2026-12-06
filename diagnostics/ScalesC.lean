import PEqualNP.Defs
namespace PEqualNP.Outside.Scales171443

private theorem huge (d : Nat) : 24*(d+10)+1≤2^(d+10) := by
  induction d with
  | zero => decide
  | succ d ih =>
    change 24*((d+10)+1)+1 ≤ 2^((d+10)+1)
    rw [pow_succ]; omega

private theorem withSizes (d j a n N : Nat) (big : 24*j+1≤a) (ad : d+3≤a) (ja : j≤a) (ha : 2^j=a) (hn : 2^(24*j)=n) (hN : 2^a=N) : ∃ N n c k l : Nat, d≤N ∧ n≤N ∧ 0<c ∧ 2≤l ∧
    l*(l-1)≤c ∧ c<k ∧ n*(n-1)/2≤(Nat.log 2 N)^48 ∧
    (N+2)^d+1 < (n/(16*k*l^4*(Nat.log 2 n+1)^2))^l := by
  let l := a^2
  let c := a^4
  let k := c+1
  have aa : 2≤a := by omega
  have an : n=a^24 := by rw [←ha,←hn,←pow_mul,Nat.mul_comm 24 j]
  have na : n≤N := by rw [←hn,←hN]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have lnN : Nat.log 2 N=a := by rw [←hN,Nat.log_pow (by decide)]
  have ln : Nat.log 2 n=24*j := by rw [←hn,Nat.log_pow (by decide)]
  have nlarge : 2≤N := by rw [←hN]; exact (show 2^1≤2^a from Nat.pow_le_pow_right (by decide) (by omega))
  have dN : d≤N := by
    have z : a≤N := calc
      a = 2^j := ha.symm
      _ ≤ 2^a := Nat.pow_le_pow_right (by decide) ja
      _ = N := hN
    omega
  have lpos : 2≤l := by dsimp [l]; nlinarith
  have cpos : 0<c := by change 0<a^4; positivity
  have cc : l*(l-1)≤c := calc
    _ ≤ l*l := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = _ := by dsimp [l,c]; ring
  refine ⟨N,n,c,k,l,dN,na,cpos,lpos,cc,by simp [k],?_,?_⟩
  · rw [lnN,an]
    calc
      a^24*(a^24-1)/2 ≤ a^24*(a^24-1) := Nat.div_le_self _ _
      _ ≤ a^24*a^24 := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = _ := by ring
  have pk : k≤2*a^4 := by change a^4+1≤2*a^4; change 0<a^4 at cpos; omega
  have logcap : Nat.log 2 n+1≤a := by simpa only [ln] using big
  have denom : 16*k*l^4*(Nat.log 2 n+1)^2≤32*a^14 := calc
    _ ≤ 16*(2*a^4)*(a^2)^4*a^2 := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ pk)) (Nat.pow_le_pow_left logcap _)
    _ = _ := by ring
  have high : 64≤a^10 := (show 64≤2^10 by decide).trans (Nat.pow_le_pow_left aa _)
  have tw : 2≤n/(16*k*l^4*(Nat.log 2 n+1)^2) := by
    apply (Nat.le_div_iff_mul_le (by dsimp [k,c,l]; positivity)).mpr
    calc
      _ ≤ 2*(32*a^14) := Nat.mul_le_mul_left _ denom
      _ = a^14*64 := by ring
      _ ≤ a^14*a^10 := Nat.mul_le_mul_left _ high
      _ = n := by rw [an]; ring
  have small : (N+2)^d ≤ 2^((a+1)*d) := by
    rw [pow_mul,pow_succ]
    rw [hN]; exact Nat.pow_le_pow_left (by omega) d
  have widen : (a+1)*d+2≤l := by
    dsimp [l]; nlinarith [Nat.mul_le_mul_left a ad]
  calc
    _ ≤ 2^((a+1)*d)+1 := Nat.add_le_add_right small _
    _ < 2^((a+1)*d+2) := by rw [pow_add]; have : 0<2^((a+1)*d) := by positivity; omega
    _ ≤ 2^l := Nat.pow_le_pow_right (by decide) widen
    _ ≤ _ := Nat.pow_le_pow_left tw l
theorem scales (d : Nat) : ∃ N n c k l : Nat, d≤N ∧ n≤N ∧ 0<c ∧ 2≤l ∧
    l*(l-1)≤c ∧ c<k ∧ n*(n-1)/2≤(Nat.log 2 N)^48 ∧
    (N+2)^d+1 < (n/(16*k*l^4*(Nat.log 2 n+1)^2))^l := by
  let j := d+10
  let a := 2^j
  have big : 24*j+1≤a := huge d
  exact withSizes d j a (2^(24*j)) (2^a) big (by dsimp [j] at big; omega) (by omega) rfl rfl rfl
end PEqualNP.Outside.Scales171443
