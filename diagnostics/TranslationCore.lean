import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_10009.Translation

abbrev F := ZMod 5
abbrev P := F × F
abbrev D := Fin 6
def value (d : D) (p : P) : F := if d=5 then p.1 else p.2 + (d.val:F)*p.1
def cross (d : D) (x : F) : P := if d=5 then (x,0) else (0,x)
def shifts (a : Finset P) (t : P) := a.image (fun p => p+t)

theorem value_add (d : D) (p t : P) : value d (p+t)=value d p+value d t := by
  by_cases h : d=5 <;> simp [value,h, mul_add] <;> ring
theorem value_cross (d : D) (x : F) : value d (cross d x)=x := by
  by_cases h : d=5 <;> simp [value,cross,h]
theorem value_mul (d : D) (t : P) (n : Nat) : value d (n • t)=(n:F)*value d t := by
  induction n with
  | zero => simp [value]
  | succ n ih => rw [succ_nsmul,value_add,ih,Nat.cast_succ,add_mul,one_mul]
theorem separate : ∀ d e : D, d≠e → ∀ t : P, value d t=0 → value e t=0 → t=0 := by
  decide +kernel
private theorem hits : ∀ a b c : F, b≠0 → ∃ n : Fin 5, a+(n.val:F)*b=c := by
  decide +kernel

theorem value_eq_of_shifts (a : Finset P) (p : P) (hp : p∈a) (d : D) (c : F)
    (avoid : ∀ q∈a,value d q≠c) (u v : P) (eq : shifts a u=shifts a v) :
    value d u=value d v := by
  let t := u-v
  have stays (q : P) (hq : q∈a) : q+t∈a := by
    have hm : q+u∈shifts a u := Finset.mem_image.mpr ⟨q,hq,rfl⟩
    rw [eq] at hm
    obtain ⟨r,hr,he⟩ := Finset.mem_image.mp hm
    have hrq : r=q+t := by
      dsimp [t]
      calc
        r=(r+v)-v := by abel
        _=(q+u)-v := by rw [he]
        _=_ := by abel
    exact hrq ▸ hr
  have alln (n : Nat) : p+n • t∈a := by
    induction n with
    | zero => simpa using hp
    | succ n ih => simpa only [succ_nsmul,add_assoc] using stays (p+n • t) ih
  have hz : value d t=0 := by
    by_contra h
    obtain ⟨n,hn⟩ := hits (value d p) (value d t) c h
    exact avoid _ (alln n.val) (by rwa [value_add,value_mul])
  have ht : t+v=u := by dsimp [t]; abel
  rw [←ht,value_add,hz,zero_add]

theorem wide_injective (a : Finset P) (p : P) (hp : p∈a) (d e : D) (hne : d≠e)
    (x y : F) (hx : ∀ q∈a,value d q≠x) (hy : ∀ q∈a,value e q≠y) :
    Function.Injective (shifts a) := by
  intro u v eq
  have hu := value_eq_of_shifts a p hp d x hx u v eq
  have hv := value_eq_of_shifts a p hp e y hy u v eq
  have hz (k : D) (h : value k u=value k v) : value k (u-v)=0 := by
    have t := value_add k (u-v) v
    rw [sub_add_cancel,h] at t
    exact add_right_cancel (show value k (u-v)+value k v=0+value k v by simpa using t.symm)
  exact sub_eq_zero.mp (separate d e hne (u-v) (hz d hu) (hz e hv))

end PEqualNP.Outside.L_meta_10009.Translation
