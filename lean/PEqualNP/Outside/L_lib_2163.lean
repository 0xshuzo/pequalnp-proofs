import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2163

private theorem splitSum (A B C D G H t : Int)
    (ab : A ≤ B) (cd : C ≤ D) (gh : G ≤ H)
    (ac : A - C ≤ H) (bd : B - D ≤ H)
    (ca : G ≤ A - C) (db : G ≤ B - D)
    (lo : A + C ≤ t) (hi : t ≤ B + D)
    (par : max (A-D) G ≠ min (B-C) H ∨ (t - max (A-D) G) % 2 = 0) :
    ∃ p v : Int, p + v = t ∧ A ≤ p ∧ p ≤ B ∧ C ≤ v ∧ v ≤ D ∧
      G ≤ p-v ∧ p-v ≤ H := by
  have same : G = H → (t - G) % 2 = 0 := by
    intro eq
    have l : A-D ≤ G := by omega
    have r : H ≤ B-C := by omega
    rw [max_eq_right l, min_eq_right r] at par
    exact par.resolve_left (not_not_intro eq)
  have mid : (t+G+1)/2 ≤ (t+H)/2 := by
    by_cases eq : G = H
    · have := same eq
      omega
    · omega
  let p := max A (max (t-D) ((t+G+1)/2))
  refine ⟨p, t-p, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp [p]
  all_goals omega

private theorem realize {n : Nat} (d : Fin n → Fin n → Int) (o i j k : Fin n)
    (z : ∀ u, d u u = 0) (tri : ∀ u v w, d u w ≤ d u v + d v w)
    (p v : Int) (lp : -d i o ≤ p) (hp : p ≤ d o i)
    (lv : -d k j ≤ v) (hv : v ≤ d j k)
    (ls : -(d i j + d k o) ≤ p+v) (hs : p+v ≤ d o k + d j i)
    (ld : -(d i k + d j o) ≤ p-v) (hd : p-v ≤ d o j + d k i) :
    ∃ x : Fin n → Int, (∀ u w, x w - x u ≤ d u w) ∧
      (x i - x o) + (x k - x j) = p+v := by
  let s := min (min (d o j) (p + d i j)) (min (d o k - v) (p + d i k - v))
  have bounds : -d j o ≤ s ∧ p-d j i ≤ s ∧ -v-d k o ≤ s ∧ p-v-d k i ≤ s := by
    dsimp [s]
    simp only [le_min_iff]
    have := tri o j o
    have := tri i j o
    have := tri j o k
    have := tri o j i
    have := tri i j i
    have := tri j i k
    have := tri k o j
    have := tri o k o
    have := tri i k o
    have := tri k i j
    have := tri o k i
    have := tri i k i
    simp only [z] at *
    omega
  let x := fun w => min (min (d o w) (p + d i w))
    (min (s + d j w) (s + v + d k w))
  refine ⟨x, ?_, ?_⟩
  · intro u w
    have := tri o u w
    have := tri i u w
    have := tri j u w
    have := tri k u w
    dsimp [x]
    omega
  · have ub : s ≤ d o j ∧ s ≤ p+d i j ∧ s+v ≤ d o k ∧ s+v ≤ p+d i k := by
      dsimp [s]
      omega
    have xo : x o = 0 := by dsimp [x]; rw [z]; omega
    have xi : x i = p := by dsimp [x]; rw [z]; omega
    have xj : x j = s := by dsimp [x]; rw [z]; omega
    have xk : x k = s+v := by dsimp [x]; rw [z]; omega
    rw [xo, xi, xj, xk]
    omega

end PEqualNP.Outside.L_lib_2163

theorem PEqualNP.Outside.L_lib_2163 : (∀ (n : Nat) (d : Fin n → Fin n → Int) (a : Fin 4 → Fin n),
  (∀ i, d i i = 0) → (∀ i j k, d i k ≤ d i j + d j k) →
  let m := fun (i j k l : Fin 4) =>
    min (d (a i) (a j) + d (a k) (a l)) (d (a i) (a l) + d (a k) (a j))
  let tLo := -(m 1 0 3 2)
  let tHi := m 0 1 2 3
  let bLo := -(m 1 0 2 3)
  let bHi := m 0 1 3 2
  ∀ t : Int,
    (∃ x : Fin n → Int, (∀ i j, x j - x i ≤ d i j) ∧
      (x (a 1) - x (a 0)) + (x (a 3) - x (a 2)) = t) ↔
    tLo ≤ t ∧ t ≤ tHi ∧ (bLo ≠ bHi ∨ (t - bLo) % 2 = 0)) := by
  intro n d a z tri
  dsimp only
  intro t
  let o := a 0
  let i := a 1
  let j := a 2
  let k := a 3
  change _ ↔ -(min (d i o + d k j) (d i j + d k o)) ≤ t ∧
    t ≤ min (d o i + d j k) (d o k + d j i) ∧
    (-(min (d i o + d j k) (d i k + d j o)) ≠
      min (d o i + d k j) (d o j + d k i) ∨ _)
  constructor
  · rintro ⟨x, h, ht⟩
    change (x i - x o) + (x k - x j) = t at ht
    have sumBound (u w y b : Fin n) : (x w - x u) + (x b - x y) ≤
        min (d u w + d y b) (d u b + d y w) := by
      have := h u w
      have := h y b
      have := h u b
      have := h y w
      exact le_min (by omega) (by omega)
    have := sumBound i o k j
    have := sumBound o i j k
    have := sumBound i o j k
    have := sumBound o i k j
    change _ ∧ _ ∧ (_ ∨ (t - -(min (d i o + d j k) (d i k + d j o))) % 2 = 0)
    omega
  · rintro ⟨lo, hi, par⟩
    change _ ∨ (t - -(min (d i o + d j k) (d i k + d j o))) % 2 = 0 at par
    have cycle (u w : Fin n) : 0 ≤ d u w + d w u := z u ▸ tri u w u
    have path (u w y b : Fin n) : d u b ≤ d u w + d w y + d y b := by
      have := tri u w y
      have := tri u y b
      omega
    have lEq : -(min (d i o + d j k) (d i k + d j o)) =
        max (-d i o - d j k) (-(d i k + d j o)) := by omega
    have hEq : min (d o i + d k j) (d o j + d k i) =
        min (d o i - -d k j) (d o j + d k i) := by simp
    rw [lEq, hEq] at par
    obtain ⟨p,v,he,lp,hp,lv,hv,ld,hd⟩ :=
      PEqualNP.Outside.L_lib_2163.splitSum (-d i o) (d o i) (-d k j) (d j k)
        (-(d i k + d j o)) (d o j + d k i) t
        (by have := cycle i o; omega) (by have := cycle k j; omega)
        (by have := cycle i k; have := cycle j o; omega)
        (by have := path k i o j; omega) (by have := path o j k i; omega)
        (by have := path i k j o; omega) (by have := path j o i k; omega)
        (by omega) (by omega) par
    rw [← he]
    exact PEqualNP.Outside.L_lib_2163.realize d o i j k z tri p v lp hp lv hv
      (by omega) (by omega) ld hd
