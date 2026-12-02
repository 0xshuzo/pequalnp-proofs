import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_pcx_617.Flat
variable {k m : ℕ}
def n (k m s : ℕ) := k+m*(s-1)
def vertex (src dst : Fin m → Fin k) (s : ℕ) (e : Fin m) (t : ℕ) :=
  if t=0 then (src e).val else if t=s then (dst e).val else k+e.val*(s-1)+(t-1)
def proper (src dst : Fin m → Fin k) (s : ℕ) (g : ℕ→Fin 3) :=
  ∀ e t, t < s → g (vertex src dst s e t) ≠ g (vertex src dst s e (t+1))
def inside (k s e t : ℕ) := k+e*(s-1)+(t-1)
lemma vertex_zero (src dst : Fin m → Fin k) (s : ℕ) (e : Fin m) : vertex src dst s e 0=(src e).val := by simp [vertex]
lemma vertex_end (src dst : Fin m → Fin k) (s : ℕ) (hs : 0 < s) (e : Fin m) : vertex src dst s e s=(dst e).val := by simp [vertex,Nat.ne_of_gt hs]
lemma vertex_inside (src dst : Fin m → Fin k) (s : ℕ) (e : Fin m) (t : ℕ) (h : 0 < t) (ht : t < s) : vertex src dst s e t=inside k s e.val t := by simp [vertex,inside,Nat.ne_of_gt h,Nat.ne_of_lt ht]
lemma inside_ge (k s e t : ℕ) : k ≤ inside k s e t := by simp [inside]
lemma inside_lt {s t : ℕ} (e : Fin m) (ht : 0 < t) (hs : t < s) : inside k s e.val t < n k m s := by
  have h := Nat.mul_le_mul_right (s-1) (show e.val+1 ≤ m from e.isLt)
  rw [Nat.add_mul] at h
  simp only [one_mul] at h
  unfold inside n
  omega
lemma inside_owner {s t : ℕ} (e : Fin m) (ht : 0 < t) (hs : t < s) :
    (inside k s e.val t-k)/(s-1)=e.val := by
  have h : 0 < s-1 := by omega
  have q : t-1 < s-1 := by omega
  have id : inside k s e.val t-k = (t-1)+e.val*(s-1) := by unfold inside;omega
  rw [id,Nat.add_mul_div_right _ _ h, Nat.div_eq_of_lt q, Nat.zero_add]
lemma inside_pos {s t : ℕ} (e : Fin m) (ht : 0 < t) (hs : t < s) :
    (inside k s e.val t-k)%(s-1)+1=t := by
  have id : inside k s e.val t-k = (t-1)+e.val*(s-1) := by unfold inside;omega
  rw [id,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  omega
lemma vertex_lt (src dst : Fin m → Fin k) (s : ℕ) (e : Fin m) (t : ℕ) (ht : t ≤ s) :
    vertex src dst s e t < n k m s := by
  by_cases a : t=0
  · subst t;rw [vertex_zero];have := (src e).isLt;unfold n;omega
  by_cases b : t=s
  · subst t;rw [vertex_end _ _ _ (by omega)];have := (dst e).isLt;unfold n;omega
  rw [vertex_inside _ _ _ _ _ (by omega) (by omega)]
  exact inside_lt e (by omega) (by omega)
lemma vertex_ne (src dst : Fin m → Fin k) (s : ℕ) (hn : ∀ e,src e ≠ dst e) (e : Fin m)
    (t : ℕ) (ht : t < s) : vertex src dst s e t ≠ vertex src dst s e (t+1) := by
  by_cases a : t=0
  · subst t;rw [vertex_zero]
    by_cases b : s=1
    · subst s;rw [vertex_end _ _ _ (by omega)];exact fun h => hn e (Fin.ext h)
    · rw [vertex_inside _ _ _ _ _ (by omega) (by omega)];have := (src e).isLt;have := inside_ge k s e.val 1;omega
  rw [vertex_inside _ _ _ _ _ (by omega) ht]
  by_cases b : t+1=s
  · rw [b,vertex_end _ _ _ (by omega)];have := (dst e).isLt;have := inside_ge k s e.val t;omega
  rw [vertex_inside _ _ _ _ _ (by omega) (by omega)]
  unfold inside
  omega

def sign (b : Bool) : ℤ := if b then 1 else -1
def disp (u : List (ℕ×Bool)) (a : ℕ) : ℤ := (u.map (fun z => if z.1=a then sign z.2 else 0)).sum
def step (x : ℕ→ℤ) (z : ℕ×Bool) (a : ℕ) := x a + if z.1=a then sign z.2 else 0
lemma disp_append (u v : List (ℕ×Bool)) (a : ℕ) : disp (u++v) a=disp u a+disp v a := by simp [disp]
lemma disp_nil (a : ℕ) : disp [] a=0 := by simp [disp]
lemma disp_one (z : ℕ×Bool) (a : ℕ) : disp [z] a=if z.1=a then sign z.2 else 0 := by simp [disp]
def tone (h : ℤ) := Fin.ofNat 3 (h%3).toNat
lemma tone_spec (h : ℤ) : ((tone h).val:ℤ)=h%3 := by
  change (((h%3).toNat%3:ℕ):ℤ)=_
  omega
lemma tone_eq_iff (a b : ℤ) : tone a=tone b ↔ a%3=b%3 := by
  constructor
  · intro h;rw [←tone_spec,←tone_spec b,h]
  · intro h;apply Fin.ext;have := tone_spec a;have := tone_spec b;omega
lemma tone_shift (a b : ℤ) (h : a%3=b%3) (z : ℤ) : tone (a+2*z)=tone (b+2*z) := by
  rw [tone_eq_iff];omega
lemma tone_proper {a b : ℤ} (h : |a-b|=1) : tone a ≠ tone b := by
  intro eq;have mo := (tone_eq_iff _ _).mp eq;rw [abs_eq (by decide : (0:ℤ) ≤ 1)] at h;omega
end PEqualNP.Outside.L_pcx_617.Flat
