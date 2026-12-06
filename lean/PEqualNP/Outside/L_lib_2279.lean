import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2279_aux

abbrev Color := Nat → Nat → Fin 3

def step (u v : Fin 3) : Int := if (u.val+1)%3 = v.val then 1 else -1
theorem step_bridge (u v : Fin 3) (d : Decidable ((u.val+1)%3=v.val)) :
    @ite Int ((u.val+1)%3=v.val) d 1 (-1) = step u v := by
  unfold step
  by_cases h : (u.val+1)%3=v.val <;> simp [h]
def che (f : Color) (x y : Nat) : Int := step (f x y) (f (x+1) y)
def cve (f : Color) (x y : Nat) : Int := step (f x y) (f x (y+1))

def rect (f : Color) (x y w h : Nat) : Int :=
  (∑ i ∈ Finset.range w, (che f (x+i) y - che f (x+i) (y+h))) +
  (∑ j ∈ Finset.range h, (cve f (x+w) (y+j) - cve f x (y+j)))

def rawRect (f : Color) (x y h : Nat) : Int :=
  ∑ i ∈ Finset.range h, (che f (x+i) y + cve f (x+h) (y+i) -
    che f (x+i) (y+h) - cve f x (y+i))

theorem raw_eq (f : Color) (x y h : Nat) : rawRect f x y h = rect f x y h h := by
  unfold rawRect rect
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib]
  ring

theorem rect_h (f : Color) (x y u v h : Nat) :
    rect f x y (u+v) h = rect f x y u h + rect f (x+u) y v h := by
  unfold rect
  rw [Finset.sum_range_add]
  simp only [Nat.add_assoc]
  have hd (yy : Nat) := fun j => cve f (x+u+v) (yy+j) - cve f x (yy+j)
  simp only [Finset.sum_sub_distrib]
  ring

theorem rect_v (f : Color) (x y w u v : Nat) :
    rect f x y w (u+v) = rect f x y w u + rect f x (y+u) w v := by
  unfold rect
  rw [Finset.sum_range_add]
  simp only [Nat.add_assoc,Finset.sum_sub_distrib]
  ring

theorem cell_zero (a b c d : Fin 3) (h1 : a ≠ b) (h2 : b ≠ c)
    (h3 : d ≠ c) (h4 : a ≠ d) :
    step a b + step b c - step d c - step a d = 0 := by
  revert a b c d
  decide +kernel

theorem filled (f : Color) (x y w h : Nat)
    (H : ∀ i < w, ∀ j ≤ h, f (x+i) (y+j) ≠ f (x+i+1) (y+j))
    (V : ∀ i ≤ w, ∀ j < h, f (x+i) (y+j) ≠ f (x+i) (y+j+1)) :
    rect f x y w h = 0 := by
  induction w generalizing x with
  | zero => simp [rect]
  | succ w ih =>
    rw [show w+1 = w+1 from rfl,rect_h]
    have hleft := ih x (fun i hi j hj => H i (by omega) j hj)
      (fun i hi j hj => V i (by omega) j hj)
    rw [hleft,zero_add]
    have H' (j : Nat) (hj : j ≤ h) : f (x+w) (y+j) ≠ f (x+w+1) (y+j) := H w (by omega) j hj
    have V0 (j : Nat) (hj : j < h) : f (x+w) (y+j) ≠ f (x+w) (y+j+1) := V w (by omega) j hj
    have V1 (j : Nat) (hj : j < h) : f (x+w+1) (y+j) ≠ f (x+w+1) (y+j+1) := V (w+1) (by omega) j hj
    clear H V ih hleft
    induction h with
    | zero => simp [rect]
    | succ h ih =>
      rw [rect_v,ih (fun j hj => H' j (by omega)) (fun j hj => V0 j (by omega)) (fun j hj => V1 j (by omega)),
        zero_add]
      simp only [rect,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,che,cve,Nat.add_zero]
      have hv := cell_zero _ _ _ _ (H' h (by omega)) (V1 h (by omega))
        (H' (h+1) (by omega)) (V0 h (by omega))
      have eY : y+(h+1) = y+h+1 := by omega
      rw [eY] at hv
      linarith

def band (k t : Nat) := t % (4*k) ≤ k

def bandCases (k t : Nat) := t ≤ k ∨ 4*k ≤ t ∧ t ≤ 5*k ∨ 8*k ≤ t ∧ t ≤ 9*k

theorem band_eq (k t : Nat) (hk : 0 < k) (ht : t ≤ 9*k) :
    band k t ↔ bandCases k t := by
  unfold band bandCases
  by_cases h₁ : t < 4*k
  · rw [Nat.mod_eq_of_lt h₁]
    omega
  · by_cases h₂ : t < 8*k
    · have he : t = (t-4*k)+4*k := by omega
      have hmod : t%(4*k) = t-4*k := by
        conv_lhs => rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      omega
    · have he : t = (t-8*k)+(4*k)*2 := by omega
      have hmod : t%(4*k) = t-8*k := by
        conv_lhs => rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      omega

def legal (f : Color) (k : Nat) :=
  ∀ x ≤ 9*k, ∀ y ≤ 9*k, (band k x ∨ band k y) →
    (x < 9*k → (band k (x+1) ∨ band k y) → f x y ≠ f (x+1) y) ∧
    (y < 9*k → (band k x ∨ band k (y+1)) → f x y ≠ f x (y+1))

theorem filled_of_band (k : Nat) (f : Color) (h : legal f k) (x y w hh : Nat)
    (hx : x+w ≤ 9*k) (hy : y+hh ≤ 9*k)
    (hb : (∀ i ≤ w, band k (x+i)) ∨ (∀ j ≤ hh, band k (y+j))) :
    rect f x y w hh = 0 := by
  apply filled
  · intro i hi j hj
    rcases hb with hb | hb
    · exact (h (x+i) (by omega) (y+j) (by omega) (Or.inl (hb i (by omega)))).1
        (by omega) (Or.inl (by simpa [Nat.add_assoc] using hb (i+1) (by omega)))
    · exact (h (x+i) (by omega) (y+j) (by omega) (Or.inr (hb j hj))).1
        (by omega) (Or.inr (hb j hj))
  · intro i hi j hj
    rcases hb with hb | hb
    · exact (h (x+i) (by omega) (y+j) (by omega) (Or.inl (hb i hi))).2
        (by omega) (Or.inl (hb i hi))
    · exact (h (x+i) (by omega) (y+j) (by omega) (Or.inr (hb j (by omega)))).2
        (by omega) (Or.inr (by simpa [Nat.add_assoc] using hb (j+1) (by omega)))

theorem row_split (f : Color) (k y h : Nat) :
    rect f 0 y (9*k) h = rect f 0 y k h + rect f k y (3*k) h +
      rect f (4*k) y k h + rect f (5*k) y (3*k) h + rect f (8*k) y k h := by
  let g (x w : Nat) := rect f x y w h
  have hs : ∀ x u v, g x (u+v) = g x u + g (x+u) v := fun x u v => rect_h f x y u v h
  have h9 : 9*k = k+(3*k+(k+(3*k+k))) := by omega
  have h0 := hs 0 k (3*k+(k+(3*k+k)))
  have h1 := hs k (3*k) (k+(3*k+k))
  have h2 := hs (4*k) k (3*k+k)
  have h3 := hs (5*k) (3*k) k
  change g 0 (9*k) = _
  rw [h9,h0,Nat.zero_add,h1,show k+3*k=4*k by omega,h2,
    show 4*k+k=5*k by omega,h3,show 5*k+3*k=8*k by omega]
  ring

theorem col_split (f : Color) (k x w : Nat) :
    rect f x 0 w (9*k) = rect f x 0 w k + rect f x k w (3*k) +
      rect f x (4*k) w k + rect f x (5*k) w (3*k) + rect f x (8*k) w k := by
  let g (y h : Nat) := rect f x y w h
  have hs : ∀ y u v, g y (u+v) = g y u + g (y+u) v := fun y u v => rect_v f x y w u v
  have h9 : 9*k = k+(3*k+(k+(3*k+k))) := by omega
  have h0 := hs 0 k (3*k+(k+(3*k+k)))
  have h1 := hs k (3*k) (k+(3*k+k))
  have h2 := hs (4*k) k (3*k+k)
  have h3 := hs (5*k) (3*k) k
  change g 0 (9*k) = _
  rw [h9,h0,Nat.zero_add,h1,show k+3*k=4*k by omega,h2,
    show 4*k+k=5*k by omega,h3,show 5*k+3*k=8*k by omega]
  ring

theorem conserve (f : Color) (k : Nat) (hk : 0 < k) (hf : legal f k) :
    rect f 0 0 (9*k) (9*k) = rawRect f k k (3*k) + rawRect f k (5*k) (3*k) +
      rawRect f (5*k) k (3*k) + rawRect f (5*k) (5*k) (3*k) := by
  have S (x : Nat) (hx : x = 0 ∨ x = 4*k ∨ x = 8*k) (i : Nat) (hi : i ≤ k) :
      band k (x+i) := by
    apply (band_eq k _ hk (by rcases hx with h | h | h <;> omega)).mpr
    unfold bandCases
    rcases hx with h | h | h <;> omega
  have HX (x y h : Nat) (hx : x = 0 ∨ x = 4*k ∨ x = 8*k) (hy : y+h ≤ 9*k) :
      rect f x y k h = 0 :=
    filled_of_band k f hf x y k h (by rcases hx with h | h | h <;> omega) hy (Or.inl (S x hx))
  have HY (x y w : Nat) (hy : y = 0 ∨ y = 4*k ∨ y = 8*k) (hx : x+w ≤ 9*k) :
      rect f x y w k = 0 :=
    filled_of_band k f hf x y w k hx (by rcases hy with h | h | h <;> omega) (Or.inr (S y hy))
  rw [row_split,HX _ _ _ (Or.inl rfl) (by omega),HX _ _ _ (Or.inr (Or.inl rfl)) (by omega),
    HX _ _ _ (Or.inr (Or.inr rfl)) (by omega),col_split f k k (3*k),col_split f k (5*k) (3*k)]
  simp only [HY k 0 (3*k) (Or.inl rfl) (by omega),
    HY k (4*k) (3*k) (Or.inr (Or.inl rfl)) (by omega),
    HY k (8*k) (3*k) (Or.inr (Or.inr rfl)) (by omega),
    HY (5*k) 0 (3*k) (Or.inl rfl) (by omega),
    HY (5*k) (4*k) (3*k) (Or.inr (Or.inl rfl)) (by omega),
    HY (5*k) (8*k) (3*k) (Or.inr (Or.inr rfl)) (by omega),raw_eq]
  ring

theorem orient (a b : Fin 3) (h : a ≠ b) : step a b = -step b a := by
  revert a b
  decide +kernel

def ramp (s v t : Nat) := min (t-s) (3*v)

theorem ramp_diff (s v t : Nat) :
    (ramp s v (t+1) : Int) - (ramp s v t : Int) =
      if s ≤ t ∧ t < s+3*v then 1 else 0 := by
  unfold ramp
  split <;> omega

theorem ramp_count (s v x len : Nat) (hx : x ≤ s) (hy : s+3*v ≤ x+len) :
    (∑ i ∈ Finset.range len, (if s ≤ x+i ∧ x+i < s+3*v then (1 : Int) else 0)) = 3*v := by
  have hs (i : Nat) : (if s ≤ x+i ∧ x+i < s+3*v then (1 : Int) else 0) =
      (ramp s v (x+(i+1)) : Int) - ramp s v (x+i) := by
    rw [← Nat.add_assoc,ramp_diff]
  simp_rw [hs]
  exact (Finset.sum_range_sub (fun i => (ramp s v (x+i) : Int)) len).trans (by
    simp [ramp, Nat.sub_eq_zero_of_le hx, min_eq_right (by omega : 3*v ≤ x+len-s)])

def color (a : Int) : Fin 3 :=
  ⟨(a%3).toNat,by omega⟩

theorem color_zero : color 0 = 0 := rfl

theorem color_flip (a b : Int) (h : b-a=1 ∨ b-a = -1) :
    color a ≠ color b ∧ step (color a) (color b) = b-a := by
  unfold step
  have ha : (color a).val = (a%3).toNat := rfl
  have hb : (color b).val = (b%3).toNat := rfl
  rw [ha,hb]
  rcases h with h | h
  · have hEq : ((a%3).toNat+1)%3 = (b%3).toNat := by omega
    exact ⟨fun he => by have e := congrArg Fin.val he; rw [ha,hb] at e; omega,by rw [ite_eq_left hEq,h]⟩
  · have hEq : ((a%3).toNat+1)%3 ≠ (b%3).toNat := by omega
    exact ⟨fun he => by have e := congrArg Fin.val he; rw [ha,hb] at e; omega,by rw [ite_eq_right hEq,h]⟩

theorem color_cast (u v a b : Int) (hu : u%3 = a%3) (hv : v%3 = b%3)
    (h : b-a=1 ∨ b-a= -1) :
    color u ≠ color v ∧ step (color u) (color v) = b-a := by
  have he : color u = color a := Fin.ext (congrArg Int.toNat hu)
  have hf : color v = color b := Fin.ext (congrArg Int.toNat hv)
  rw [he,hf]
  exact color_flip a b h

theorem ramp_skips (s v t : Nat) (h : t ≤ s ∨ s+3*v ≤ t) : (ramp s v t)%3 = 0 := by
  unfold ramp
  rcases h with h | h
  · simp [Nat.sub_eq_zero_of_le h]
  · rw [min_eq_right (by omega : 3*v ≤ t-s)]
    omega

theorem slice_change (lo hi t : Nat) (h : lo ≤ hi)
    (hne : ¬ ((lo ≤ t ∧ t ≤ hi) ↔ (lo ≤ t+1 ∧ t+1 ≤ hi))) :
    t+1 = lo ∨ t = hi := by omega

theorem ramp_int (s v t : Nat) (h : ramp s v t % 3 = 0) :
    ((2*(ramp s v t : Nat) : Int))%3 = 0 := by omega

theorem edge_decor (base : Int) (r₀ r₁ : Nat)
    (h : (r₁ : Int)-r₀ = 0 ∨ (r₁ : Int)-r₀ = 1) :
    color (base-2*(r₀:Int)) ≠ color (base+1-2*(r₁:Int)) ∧
      step (color (base-2*(r₀:Int))) (color (base+1-2*(r₁:Int))) =
        1-2*((r₁:Int)-r₀) := by
  have hh : base+1-2*(r₁:Int)-(base-2*(r₀:Int)) = 1-2*((r₁:Int)-r₀) := by ring
  rw [← hh]
  exact color_flip _ _ (by rw [hh]; rcases h with h | h <;> simp [h])

theorem b0 (k : Nat) (hk : 0 < k) : band k 0 :=
  (band_eq k 0 hk (by omega)).2 (Or.inl (Nat.zero_le k))
theorem b9 (k : Nat) (hk : 0 < k) : band k (9*k) :=
  (band_eq k _ hk le_rfl).2 (Or.inr (Or.inr ⟨by omega,le_rfl⟩))
theorem bx (k : Nat) (hk : 0 < k) (x : Nat)
    (h : x = k ∨ x = 4*k ∨ x = 5*k ∨ x = 8*k) : band k x := by
  apply (band_eq k x hk (by rcases h with rfl | rfl | rfl | rfl <;> omega)).2
  unfold bandCases
  rcases h with rfl | rfl | rfl | rfl <;> omega

theorem quotient (i k t : Nat) (hk : 0 < k) : i/k < t ↔ i < t*k := by
  exact Nat.div_lt_iff_lt_mul hk

theorem seed_sign (i k a : Nat) (hk : 0 < k) (hi : i < 9*k) (ha : a = 1 ∨ a = 3) :
    let j := 9*k-(i+1)
    (28 ≤ 27+i/k ∧ 27+i/k < 28+a) ↔ (8-a)*k ≤ j ∧ j < (8-a)*k+a*k := by
  intro j
  have he (s : Nat) : i/k < s ↔ i < s*k := Nat.div_lt_iff_lt_mul hk
  have h₁ : 28 ≤ 27+i/k ↔ k ≤ i := by
    specialize he 1
    simp only [one_mul] at he
    omega
  have h₂ : 27+i/k < 28+a ↔ i < (1+a)*k := by
    specialize he (1+a)
    omega
  rw [h₁,h₂]
  rcases ha with rfl | rfl <;> simp [j] <;> omega

theorem seq_reverse (n : Nat) (f : Nat → Int) :
    (∑ i ∈ Finset.range n, f (n-(i+1))) = ∑ i ∈ Finset.range n, f i := by
  refine Finset.sum_bij (fun i _ => n-(i+1)) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)
  · intro i hi j hj he
    have h₁ := Finset.mem_range.mp hi
    have h₂ := Finset.mem_range.mp hj
    omega
  · intro j hj
    have h₀ := Finset.mem_range.mp hj
    exact ⟨n-(j+1),Finset.mem_range.mpr (by omega),by omega⟩
  · intro i _
    rfl

theorem rect_from_boundary (f : Color) (k a : Nat) (hk : 0 < k)
    (f0 : ∀ i < 9*k, che f i 0 = 1 ∧ cve f (9*k) i = 1 ∧ che f i (9*k) = 1 ∧
      cve f 0 (9*k-(i+1)) =
        1-2*(if 28 ≤ 27+i/k ∧ 27+i/k<28+a then (1:Int) else 0))
    (ha : a ≤ 3) : rect f 0 0 (9*k) (9*k) = 2*(a*k : Nat) := by
  have hH : (∑ i ∈ Finset.range (9*k), (che f i 0 - che f i (9*k))) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hh := f0 i (Finset.mem_range.mp hi)
    rw [hh.1,hh.2.2.1]
    simp
  unfold rect
  simp only [Nat.zero_add,hH,zero_add]
  rw [← seq_reverse (9*k) (fun j => cve f (9*k) j - cve f 0 j)]
  have hr (i : Nat) (hi : i ∈ Finset.range (9*k)) :
      cve f (9*k) (9*k-(i+1)) - cve f 0 (9*k-(i+1)) =
      2*(if k ≤ i ∧ i < k+a*k then (1:Int) else 0) := by
    have hi' := Finset.mem_range.mp hi
    rw [(f0 _ (by omega)).2.1,(f0 i hi').2.2.2]
    have he : (28 ≤ 27+i/k ∧ 27+i/k<28+a) ↔ (k ≤ i ∧ i < k+a*k) := by
      have h₁ := quotient i k 1 hk
      have h₂ := quotient i k (a+1) hk
      simp only [one_mul,Nat.add_mul] at h₁ h₂
      omega
    by_cases H : k ≤ i ∧ i < k+a*k
    · rw [ite_eq_left (he.mpr H),ite_eq_left H]
      ring
    · rw [ite_eq_right (fun hh => H (he.mp hh)),ite_eq_right H]
      ring
  rw [Finset.sum_congr rfl hr,← Finset.mul_sum]
  have hLen : k+a*k ≤ 9*k := by
    have h := Nat.mul_le_mul_right k ha
    omega
  have hs (i : Nat) :
    (if k ≤ i ∧ i < k+a*k then (1:Int) else 0) =
      ((min ((i+1)-k) (a*k):Nat):Int) - ((min (i-k) (a*k):Nat):Int) := by
    by_cases h : k ≤ i ∧ i < k+a*k <;> simp [h] <;> omega
  simp_rw [hs]
  exact congrArg (2*·) ((Finset.sum_range_sub (fun i => ((min (i-k) (a*k):Nat):Int)) (9*k)).trans
    (by simp [min_eq_right (by omega : a*k ≤ 9*k-k)]))

def familyWord (a i : Nat) : Bool := decide (i<18 ∨ (28 ≤ i ∧ i < 28+a))

def outputSign (a i : Nat) : Int := if familyWord a i then 1 else -1
theorem output_bridge (a i : Nat) (d : Decidable (familyWord a i = true)) :
    @ite Int (familyWord a i = true) d 1 (-1) = outputSign a i := by
  unfold outputSign
  by_cases h : familyWord a i = true <;> simp [h]

def outer (f : Color) (k a : Nat) :=
  ∀ i < 9*k, che f i 0 = outputSign a (i/k) ∧
    cve f (9*k) i = outputSign a (9+i/k) ∧
    step (f (9*k-i) (9*k)) (f (9*k-(i+1)) (9*k)) = outputSign a (18+i/k) ∧
    step (f 0 (9*k-i)) (f 0 (9*k-(i+1))) = outputSign a (27+i/k)

theorem outer_trans (f : Color) (k a : Nat) (hk : 0 < k) (hf : legal f k) :
    outer f k a ↔ ∀ i < 9*k, che f i 0 = 1 ∧ cve f (9*k) i = 1 ∧
      che f i (9*k) = 1 ∧
      cve f 0 (9*k-(i+1)) = 1-2*(if 28 ≤ 27+i/k ∧ 27+i/k<28+a then (1:Int) else 0) := by
  have hp (i : Nat) (hi : i < 9*k) : i/k < 9 := (quotient i k 9 hk).mpr hi
  have s0 (i : Nat) (hi : i < 9*k) : outputSign a (i/k) = 1 := by
    have hd := hp i hi
    simp [outputSign,familyWord,show i/k < 18 by omega]
  have s1 (i : Nat) (hi : i < 9*k) : outputSign a (9+i/k) = 1 := by
    have hd := hp i hi
    simp [outputSign,familyWord,show 9+i/k < 18 by omega]
  have s2 (i : Nat) (hi : i < 9*k) : outputSign a (18+i/k) = -1 := by
    have hd := hp i hi
    simp [outputSign,familyWord,show ¬ 28 ≤ 18+i/k by omega]
  have s3 (i : Nat) :
      outputSign a (27+i/k) = -(1-2*(if 28 ≤ 27+i/k ∧ 27+i/k<28+a then (1:Int) else 0)) := by
    have hno : ¬ 27+i/k < 18 := not_lt_of_ge
      ((by decide : 18 ≤ 27).trans (Nat.le_add_right 27 _))
    simp only [outputSign,familyWord,decide_eq_true_eq,hno,false_or]
    split <;> norm_num
  have revtop (i : Nat) (hi : i < 9*k) :
      step (f (9*k-i) (9*k)) (f (9*k-(i+1)) (9*k)) =
        -che f (9*k-(i+1)) (9*k) := by
    have hx : 9*k-i=9*k-(i+1)+1 := by omega
    rw [hx]
    exact orient _ _ ((hf (9*k-(i+1)) (by omega) (9*k) le_rfl (Or.inr (b9 k hk))).1
      (by omega) (Or.inr (b9 k hk))).symm
  have revleft (i : Nat) (hi : i < 9*k) :
      step (f 0 (9*k-i)) (f 0 (9*k-(i+1))) =
        -cve f 0 (9*k-(i+1)) := by
    have hy : 9*k-i=9*k-(i+1)+1 := by omega
    rw [hy]
    exact orient _ _ ((hf 0 (Nat.zero_le _) (9*k-(i+1)) (by omega) (Or.inl (b0 k hk))).2
      (by omega) (Or.inl (b0 k hk))).symm
  constructor
  · intro h i hi
    have h' := h i hi
    obtain ⟨h1,h2,h3,h4⟩ := h'
    rw [s0 _ hi] at h1
    rw [s1 _ hi] at h2
    have hx := (h (9*k-(i+1)) (by omega)).2.2.1
    rw [revtop _ (by omega), s2 _ (by omega),show 9*k-(9*k-(i+1)+1)=i by omega] at hx
    rw [revleft i hi,s3] at h4
    exact ⟨h1,h2,by linarith,by linarith⟩
  · intro h i hi
    obtain ⟨h1,h2,_,h4⟩ := h i hi
    have hx := (h (9*k-(i+1)) (by omega)).2.2.1
    exact ⟨h1.trans (s0 _ hi).symm,h2.trans (s1 _ hi).symm,
      by rw [revtop _ hi,hx,s2 _ hi],by rw [revleft _ hi,h4,s3]⟩

def simple (k a : Nat) (w : (Fin 2 × Fin 2) → Int) :=
  ∃ f : Color, f 0 0 = 0 ∧ legal f k ∧ outer f k a ∧
    ∀ q : Fin 2 × Fin 2, rawRect f (q.1.val*(4*k)+k) (q.2.val*(4*k)+k) (3*k) = 6*w q

theorem simple_total (k a : Nat) (hk : 0 < k) (ha : a ≤ 3)
    (w : (Fin 2 × Fin 2) → Int) (h : simple k a w) :
    (a*k : Nat) = 3 * (w (0,0) + w (0,1) + w (1,0) + w (1,1)) := by
  obtain ⟨f,_,hf,ho,hw⟩ := h
  have htot := rect_from_boundary f k a hk ((outer_trans f k a hk hf).mp ho) ha
  have hc := conserve f k hk hf
  have h₀ := hw (0,0)
  have h₁ := hw (0,1)
  have h₂ := hw (1,0)
  have h₃ := hw (1,1)
  have hh : 4*k+k=5*k := by omega
  simp only [Fin.val_zero,Fin.val_one,zero_mul,one_mul,zero_add,hh] at h₀ h₁ h₂ h₃
  linarith

private def mid (k x : ℕ) : Prop := 4*k ≤ x ∧ x ≤ 5*k

private instance (k x : ℕ) : Decidable (mid k x) := by unfold mid; infer_instance

private structure Flow (k : ℕ) where
  west : ℕ
  east : ℕ
  southL : ℕ
  southR : ℕ
  west_le : west ≤ k
  east_le : east ≤ k
  southL_le : southL ≤ k
  southR_le : southR ≤ k

private def vertical {k : ℕ} (F : Flow k) (x : ℕ) : ℕ :=
  if x ≤ k then F.west else if mid k x then F.east else 0

private def V {k : ℕ} (F : Flow k) (x y : ℕ) : ℕ :=
  ramp (5*k) (vertical F x) y

private def H {k : ℕ} (F : Flow k) (x y : ℕ) : ℕ :=
  if mid k y then ramp k F.southL x + ramp (5*k) F.southR x else 0

private def level {k : ℕ} (F : Flow k) (x y : ℕ) : ℤ := (x:ℤ)+y - 2*(H F x y : ℤ) - 2*(V F x y : ℤ)

private def route {k : ℕ} (F : Flow k) : Color := fun x y => color (level F x y)

private def dropH {k : ℕ} (F : Flow k) (x y : ℕ) : Prop :=
  mid k y ∧ ((k ≤ x ∧ x < k+3*F.southL) ∨ (5*k ≤ x ∧ x < 5*k+3*F.southR))

private def dropV {k : ℕ} (F : Flow k) (x y : ℕ) : Prop :=
  5*k ≤ y ∧ y < 5*k+3*vertical F x

private instance {k : ℕ} (F : Flow k) (x y : ℕ) : Decidable (dropH F x y) := by unfold dropH; infer_instance
private instance {k : ℕ} (F : Flow k) (x y : ℕ) : Decidable (dropV F x y) := by unfold dropV; infer_instance

private theorem vert_le {k : ℕ} (F : Flow k) (x : ℕ) : vertical F x ≤ k := by
  unfold vertical
  split
  · exact F.west_le
  split
  · exact F.east_le
  · omega

private theorem flatV {k : ℕ} (F : Flow k) (x y : ℕ) (hy : bandCases k y) :
    (2*(V F x y : ℤ)) % 3 = 0 := by
  have := vert_le F x
  exact ramp_int _ _ _ (ramp_skips _ _ _ (by unfold bandCases at hy; omega))

private theorem flatH {k : ℕ} (F : Flow k) (x y : ℕ) (hx : bandCases k x) :
    (2*(H F x y : ℤ)) % 3 = 0 := by
  have hL := F.southL_le
  have hR := F.southR_le
  have he : (2*(ramp k F.southL x : ℤ)) % 3 = 0 :=
    ramp_int _ _ _ (ramp_skips _ _ _ (by unfold bandCases at hx; omega))
  have hf : (2*(ramp (5*k) F.southR x : ℤ)) % 3 = 0 :=
    ramp_int _ _ _ (ramp_skips _ _ _ (by unfold bandCases at hx; omega))
  unfold H
  split <;> push_cast <;> omega

private theorem deltaH {k : ℕ} (F : Flow k) (x y : ℕ) :
    (H F (x+1) y : ℤ) - H F x y = if dropH F x y then 1 else 0 := by
  have hL := F.southL_le
  have h₀ := ramp_diff k F.southL x
  have h₁ := ramp_diff (5*k) F.southR x
  by_cases hy : mid k y
  · by_cases hx : k ≤ x ∧ x < k+3*F.southL <;>
      by_cases hx' : 5*k ≤ x ∧ x < 5*k+3*F.southR <;>
      simp only [H,dropH,hy,hx,hx',ite_true,ite_false,true_and,true_or,false_or] at h₀ h₁ ⊢ <;>
      push_cast <;> omega
  · simp [H,dropH,hy]

private theorem deltaV {k : ℕ} (F : Flow k) (x y : ℕ) :
    (V F x (y+1) : ℤ) - V F x y = if dropV F x y then 1 else 0 :=
  ramp_diff _ _ _

private theorem decorated (p : Prop) [Decidable p] (b : ℤ) (a₀ a₁ c₀ c₁ : ℕ)
    (hd : (a₁:ℤ) - a₀ = if p then 1 else 0) (hc : (2*(c₀:ℤ))%3 = (2*(c₁:ℤ))%3) :
    color (b-2*(a₀:ℤ)-2*(c₀:ℤ)) ≠ color (b+1-2*(a₁:ℤ)-2*(c₁:ℤ)) ∧
    step (color (b-2*(a₀:ℤ)-2*(c₀:ℤ))) (color (b+1-2*(a₁:ℤ)-2*(c₁:ℤ))) =
      1-2*(if p then 1 else 0) := by
  let u := b-2*(a₀:ℤ)-2*(c₀:ℤ)
  let v := b+1-2*(a₁:ℤ)-2*(c₁:ℤ)
  let v' := b+1-2*(a₁:ℤ)-2*(c₀:ℤ)
  have he : v % 3 = v' % 3 := by dsimp [v,v']; omega
  have hv : v'-u = 1-2*(if p then 1 else 0) := by dsimp [v',u]; omega
  have h := color_cast u v u v' rfl he (by rw [hv]; split <;> norm_num)
  exact ⟨h.1,h.2.trans hv⟩

private theorem alongH {k : ℕ} (F : Flow k) (hk : 0 < k) (x y : ℕ)
    (hx : x < 9*k) (hy : y ≤ 9*k)
    (h₀ : band k x ∨ band k y) (h₁ : band k (x+1) ∨ band k y) :
    route F x y ≠ route F (x+1) y ∧ che (route F) x y = 1-2*(if dropH F x y then 1 else 0) := by
  have hm : (2*(V F x y : ℤ))%3 = (2*(V F (x+1) y : ℤ))%3 := by
    by_cases hb : band k y
    · rw [flatV F _ _ ((band_eq k y hk hy).mp hb),flatV F _ _ ((band_eq k y hk hy).mp hb)]
    · have hL := (band_eq k x hk (by omega)).mp (h₀.resolve_right hb)
      have hR := (band_eq k (x+1) hk (by omega)).mp (h₁.resolve_right hb)
      unfold bandCases at hL hR
      have he : x ≤ k ↔ x+1 ≤ k := by omega
      have he' : mid k x ↔ mid k (x+1) := by unfold mid; omega
      simp only [V,vertical,he,he']
  have he := decorated (dropH F x y) ((x:ℤ)+y) _ _ _ _ (deltaH F x y) hm
  simpa only [route,level,che,Nat.cast_add,Nat.cast_one,add_right_comm (x:ℤ) 1] using he

private theorem alongV {k : ℕ} (F : Flow k) (hk : 0 < k) (x y : ℕ)
    (hx : x ≤ 9*k) (hy : y < 9*k)
    (h₀ : band k x ∨ band k y) (h₁ : band k x ∨ band k (y+1)) :
    route F x y ≠ route F x (y+1) ∧ cve (route F) x y = 1-2*(if dropV F x y then 1 else 0) := by
  have hm : (2*(H F x y : ℤ))%3 = (2*(H F x (y+1) : ℤ))%3 := by
    by_cases hb : band k x
    · rw [flatH F _ _ ((band_eq k x hk hx).mp hb),flatH F _ _ ((band_eq k x hk hx).mp hb)]
    · have hL := (band_eq k y hk (by omega)).mp (h₀.resolve_left hb)
      have hR := (band_eq k (y+1) hk (by omega)).mp (h₁.resolve_left hb)
      unfold bandCases at hL hR
      have he : mid k y ↔ mid k (y+1) := by unfold mid; omega
      simp only [H,he]
  have he := decorated (dropV F x y) ((x:ℤ)+y) _ _ _ _ (deltaV F x y) hm
  simpa only [route,level,cve,Nat.cast_add,Nat.cast_one,← add_assoc,sub_right_comm] using he

private theorem route_legal {k : ℕ} (F : Flow k) (hk : 0 < k) : legal (route F) k := by
  intro x hx y hy h
  exact ⟨fun a b => (alongH F hk x y a hy h b).1,fun a b => (alongV F hk x y hx a h b).1⟩

private theorem route_outer {k a : ℕ} (F : Flow k) (hk : 0 < k)
    (hs : (a = 0 ∧ F.west = 0) ∨ (a = 3 ∧ F.west = k)) : outer (route F) k a := by
  apply (outer_trans _ _ _ hk (route_legal F hk)).mpr
  intro i hi
  have h0 := b0 k hk
  have h9 := b9 k hk
  have hx (y : ℕ) (hy : band k y) (hy' : y ≤ 9*k) :=
    (alongH F hk i y hi hy' (Or.inr hy) (Or.inr hy)).2
  have hv (x j : ℕ) (hx : band k x) (hx' : x ≤ 9*k) (hj : j < 9*k) :=
    (alongV F hk x j hx' hj (Or.inl hx) (Or.inl hx)).2
  refine ⟨?_,?_,?_,?_⟩
  · simpa [dropH,mid,show ¬ 4*k ≤ 0 by omega] using hx 0 h0 (by omega)
  · have hz : vertical F (9*k) = 0 := by
      simp only [vertical,ite_eq_right (show ¬ 9*k ≤ k by omega),
        ite_eq_right (show ¬ mid k (9*k) by unfold mid; omega)]
    have hn : ¬ dropV F (9*k) i := by unfold dropV; rw [hz]; omega
    simpa only [ite_eq_right hn,mul_zero,sub_zero] using hv (9*k) i h9 le_rfl hi
  · simpa [dropH,mid,show ¬ 9*k ≤ 5*k by omega] using hx (9*k) h9 le_rfl
  · have he := hv 0 (9*k-(i+1)) h0 (by omega) (by omega)
    rcases hs with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · have hvz : vertical F 0 = 0 := by simp [vertical,h]
      have hn : ¬ dropV F 0 (9*k-(i+1)) := by unfold dropV; rw [hvz]; omega
      rw [he,ite_eq_right hn,ite_eq_right (show ¬(28 ≤ 27+i/k ∧ 27+i/k < 28+0) by omega)]
    · have hh := seed_sign i k 3 hk hi (Or.inr rfl)
      rw [he]
      simp only [dropV,vertical,Nat.zero_le,ite_true,h]
      exact congrArg (fun d : ℤ => 1-2*d) (by simpa using (ite_congr (by simpa using hh.symm) (fun _ => rfl) (fun _ => rfl)))

private def hs (f : Color) (x y w : ℕ) := ∑ i ∈ Finset.range w, che f (x+i) y
private def vs (f : Color) (x y h : ℕ) := ∑ i ∈ Finset.range h, cve f x (y+i)

private theorem rect_sides (f : Color) (x y w h : ℕ) :
    rect f x y w h = hs f x y w - hs f x (y+h) w + vs f (x+w) y h - vs f x y h := by
  simp only [rect,hs,vs,Finset.sum_sub_distrib]
  ring

private theorem hs_const {f : Color} {x y w : ℕ}
    (h : ∀ i < w, che f (x+i) y = 1) : hs f x y w = w := by
  unfold hs
  rw [Finset.sum_congr rfl (fun i hi => h i (Finset.mem_range.mp hi))]
  simp

private theorem vs_const {f : Color} {x y w : ℕ}
    (h : ∀ i < w, cve f x (y+i) = 1) : vs f x y w = w := by
  unfold vs
  rw [Finset.sum_congr rfl (fun i hi => h i (Finset.mem_range.mp hi))]
  simp

private theorem hs_route {k : ℕ} (F : Flow k) (hk : 0 < k) {x y : ℕ}
    (hx : x = k ∨ x = 5*k) (hy : y = k ∨ y = 4*k ∨ y = 5*k ∨ y = 8*k) :
    hs (route F) x y (3*k) =
      (3*k:ℤ) - 6*(if mid k y then (if x=k then F.southL else F.southR) else 0 : ℕ) := by
  have hb := bx k hk y hy
  have hy' : y ≤ 9*k := by rcases hy with h|h|h|h <;> omega
  have he (i : ℕ) (hi : i ∈ Finset.range (3*k)) :
      che (route F) (x+i) y = 1-2*(if dropH F (x+i) y then 1 else 0) :=
    (alongH F hk (x+i) y (by have := Finset.mem_range.mp hi; rcases hx with h|h <;> omega)
      hy' (Or.inr hb) (Or.inr hb)).2
  have hL := F.southL_le
  have hR := F.southR_le
  by_cases hyM : mid k y
  · rcases hx with hx | hx <;> subst x
    · have hEq (i : ℕ) (hi : i ∈ Finset.range (3*k)) :
          che (route F) (k+i) y = 1-2*(if k ≤ k+i ∧ k+i < k+3*F.southL then 1 else 0) := by
        have hn : ¬ 5*k ≤ k+i := by have := Finset.mem_range.mp hi; omega
        simpa [dropH,hyM,hn] using he i hi
      unfold hs
      rw [Finset.sum_congr rfl hEq,Finset.sum_sub_distrib,← Finset.mul_sum,ramp_count _ _ _ _ le_rfl (by omega)]
      simp [hyM]
      push_cast
      ring
    · have hEq (i : ℕ) (hi : i ∈ Finset.range (3*k)) :
          che (route F) (5*k+i) y = 1-2*(if 5*k ≤ 5*k+i ∧ 5*k+i < 5*k+3*F.southR then 1 else 0) := by
        have hn : ¬ 5*k+i < k+3*F.southL := by omega
        simpa [dropH,hyM,hn] using he i hi
      unfold hs
      rw [Finset.sum_congr rfl hEq,Finset.sum_sub_distrib,← Finset.mul_sum,ramp_count _ _ _ _ le_rfl (by omega)]
      simp [hyM,show 5*k ≠ k by omega]
      push_cast
      ring
  · rw [hs_const (fun i hi => by simpa [dropH,hyM] using he i (Finset.mem_range.mpr hi))]
    simp [hyM]

private theorem vs_route {k : ℕ} (F : Flow k) (hk : 0 < k) {x y : ℕ}
    (hx : x = k ∨ x = 4*k ∨ x = 5*k ∨ x = 8*k) (hy : y = k ∨ y = 5*k) :
    vs (route F) x y (3*k) = (3*k:ℤ) - 6*(if y=5*k then vertical F x else 0 : ℕ) := by
  have hL := vert_le F x
  have hb := bx k hk x hx
  have hx' : x ≤ 9*k := by rcases hx with h|h|h|h <;> omega
  have he (i : ℕ) (hi : i ∈ Finset.range (3*k)) :
      cve (route F) x (y+i) = 1-2*(if 5*k ≤ y+i ∧ y+i < 5*k+3*vertical F x then 1 else 0) :=
    (alongV F hk x (y+i) hx' (by have := Finset.mem_range.mp hi; rcases hy with h|h <;> omega)
      (Or.inl hb) (Or.inl hb)).2
  rcases hy with hy | hy <;> subst y
  · have h : vs (route F) x k (3*k) = ((3*k : ℕ) : ℤ) := vs_const (fun i hi => by
      simpa only [ite_eq_right (show ¬(5*k ≤ k+i ∧ k+i < 5*k+3*vertical F x) by omega),
        mul_zero,sub_zero] using he i (Finset.mem_range.mpr hi))
    rw [h]
    simp [show k ≠ 5*k by omega]
  · unfold vs
    rw [Finset.sum_congr rfl he,Finset.sum_sub_distrib,← Finset.mul_sum,ramp_count _ _ _ _ le_rfl (by omega)]
    simp
    push_cast
    ring

private theorem route_holes {k : ℕ} (F : Flow k) (hk : 0 < k) :
    rawRect (route F) k k (3*k) = 6*F.southL ∧
    rawRect (route F) k (5*k) (3*k) = 6*((F.west:ℤ)-F.southL-F.east) ∧
    rawRect (route F) (5*k) k (3*k) = 6*F.southR ∧
    rawRect (route F) (5*k) (5*k) (3*k) = 6*((F.east:ℤ)-F.southR) := by
  have h4 : k+3*k=4*k := by omega
  have h8 : 5*k+3*k=8*k := by omega
  simp only [raw_eq,rect_sides,h4,h8]
  rw [hs_route F hk (Or.inl rfl) (by simp), hs_route F hk (Or.inl rfl) (by simp),
    hs_route F hk (Or.inl rfl) (by simp), hs_route F hk (Or.inl rfl) (by simp),
    hs_route F hk (Or.inr rfl) (by simp), hs_route F hk (Or.inr rfl) (by simp),
    hs_route F hk (Or.inr rfl) (by simp), hs_route F hk (Or.inr rfl) (by simp)]
  rw [vs_route F hk (by simp) (Or.inl rfl), vs_route F hk (by simp) (Or.inl rfl),
    vs_route F hk (by simp) (Or.inr rfl), vs_route F hk (by simp) (Or.inr rfl),
    vs_route F hk (by simp) (Or.inl rfl), vs_route F hk (by simp) (Or.inl rfl),
    vs_route F hk (by simp) (Or.inr rfl), vs_route F hk (by simp) (Or.inr rfl)]
  simp [mid,vertical,show ¬4*k ≤ k by omega,show ¬5*k ≤ k by omega,
    show ¬8*k ≤ k by omega,show ¬4*k ≤ k by omega,show ¬8*k ≤ 5*k by omega,
    show 4*k ≤ 5*k by omega,show k ≠ 5*k by omega,show 5*k ≠ k by omega]
  push_cast
  repeat' first | ring | constructor

private def flowProfile {k : ℕ} (F : Flow k) (q : Fin 2 × Fin 2) : ℤ :=
  if q = (0,1) then (F.west:ℤ)-F.southL-F.east
    else if q = (1,1) then (F.east:ℤ)-F.southR else if q = (0,0) then F.southL else F.southR

private theorem route_simple {k a : ℕ} (F : Flow k) (hk : 0 < k)
    (sa : (a=0 ∧ F.west=0) ∨ (a=3 ∧ F.west=k)) :
    simple k a (flowProfile F) := by
  refine ⟨route F,?_,route_legal F hk,route_outer F hk sa,?_⟩
  · simp [route,level,H,V,ramp,mid,color_zero,show ¬4*k ≤ 0 by omega]
  · rintro ⟨i,j⟩
    have h := route_holes F hk
    have h5 : 4*k+k=5*k := by omega
    fin_cases i <;> fin_cases j <;> simp [h5,flowProfile] <;>
      first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2

private theorem band_strip (k x : ℕ) (hk : 0 < k) (hx : x=0 ∨ x=4*k ∨ x=8*k) :
    ∀ i ≤ k, band k (x+i) := by
  intro i hi
  apply (band_eq k _ hk (by rcases hx with h|h|h <;> omega)).mpr
  unfold bandCases
  rcases hx with h|h|h <;> omega

private theorem lower_holes (f : Color) (k : ℕ) (hk : 0 < k) (hf : legal f k) :
    rect f 0 0 (9*k) (5*k) = rawRect f k k (3*k) + rawRect f (5*k) k (3*k) := by
  have hx (x : ℕ) (h : x=0 ∨ x=4*k ∨ x=8*k) : rect f x 0 k (5*k) = 0 :=
    filled_of_band k f hf x 0 k (5*k) (by rcases h with h|h|h <;> omega) (by omega)
      (Or.inl (band_strip k x hk h))
  have hy (x : ℕ) (h : x=k ∨ x=5*k) : rect f x 0 (3*k) (5*k) = rawRect f x k (3*k) := by
    have h₀ := filled_of_band k f hf x 0 (3*k) k (by rcases h with h|h <;> omega) (by omega)
      (Or.inr (band_strip k 0 hk (Or.inl rfl)))
    have h₄ := filled_of_band k f hf x (4*k) (3*k) k (by rcases h with h|h <;> omega) (by omega)
      (Or.inr (band_strip k (4*k) hk (Or.inr (Or.inl rfl))))
    rw [show 5*k=k+(3*k+k) by omega,rect_v,zero_add,h₀,zero_add,rect_v,
      show k+3*k=4*k by omega,h₄,add_zero,raw_eq]
  rw [row_split,hx 0 (by simp),hx (4*k) (by simp),hx (8*k) (by simp),
    hy k (Or.inl rfl),hy (5*k) (Or.inr rfl)]
  ring

private theorem saturated {g : ℕ → ℤ} {w : ℕ} (hu : ∀ i, g i ≤ 1)
    (h : (∑ i ∈ Finset.range w, g i) = w) : ∀ i < w, g i = 1 := by
  intro i hi
  by_contra hn
  have hh := Finset.sum_lt_sum (g := fun _ => (1:ℤ)) (s := Finset.range w)
    (fun j _ => hu j) ⟨i,Finset.mem_range.mpr hi,lt_of_le_of_ne (hu i) hn⟩
  simpa [h] using hh

private theorem wire_bound {f : Color} {k : ℕ} {u : ℤ} (hk : 0 < k) (hf : legal f k)
    (ho : outer f k 0) (hbL : rawRect f k k (3*k) = 0) (hbR : rawRect f (5*k) k (3*k) = 0)
    (htL : rawRect f k (5*k) (3*k) = -6*u) : 0 ≤ u ∧ u ≤ k := by
  have haz := (outer_trans f k 0 hk hf).mp ho
  have wallL (j : ℕ) (hj : j < 9*k) : cve f 0 j = 1 := by
    have e := (haz (9*k-(j+1)) (by omega)).2.2.2
    rw [show 9*k-(9*k-(j+1)+1) = j by omega] at e
    simpa only [ite_eq_right (show ¬ (28 ≤ 27+(9*k-(j+1))/k ∧ 27+(9*k-(j+1))/k < 28+0) by omega),
      mul_zero,sub_zero] using e
  have wallR (j : ℕ) (hj : j < 9*k) : cve f (9*k) j = 1 := (haz j hj).2.1
  have top (j : ℕ) (hj : j < 9*k) : che f j (9*k) = 1 := (haz j hj).2.2.1
  have bu (x y : ℕ) : che f x y ≤ 1 := by unfold che step; split <;> omega
  have hl (x y : ℕ) : -1 ≤ cve f x y := by unfold cve step; split <;> omega
  have hv (x y : ℕ) : cve f x y ≤ 1 := by unfold cve step; split <;> omega
  have hlow : hs f 0 (5*k) (9*k) = 9*k := by
    have e := lower_holes f k hk hf
    rw [hbL,hbR,rect_sides,Nat.zero_add,Nat.zero_add,
      hs_const (fun i hi => by simpa using (haz i hi).1),
      vs_const (fun i hi => by simpa using wallR i (by omega)),
      vs_const (fun i hi => by simpa using wallL i (by omega))] at e
    push_cast at e ⊢
    omega
  have hhigh : hs f 0 (8*k) (9*k) = 9*k := by
    have e := filled_of_band k f hf 0 (8*k) (9*k) k (by omega) (by omega)
      (Or.inr (band_strip k (8*k) hk (Or.inr (Or.inr rfl))))
    have hT : hs f 0 (9*k) (9*k) = ((9*k:ℕ):ℤ) := hs_const (fun i hi => by simpa using top i hi)
    have hR : vs f (9*k) (8*k) k = k := vs_const (fun i hi => wallR _ (by omega))
    have hL : vs f 0 (8*k) k = k := vs_const (fun i hi => wallL _ (by omega))
    rw [rect_sides,Nat.zero_add,show 8*k+k=9*k by omega,hT,hR,hL] at e
    push_cast at e ⊢
    omega
  have low1 : ∀ i < 9*k, che f i (5*k) = 1 :=
    saturated (fun i => bu i _) (by simpa [hs] using hlow)
  have high1 : ∀ i < 9*k, che f i (8*k) = 1 :=
    saturated (fun i => bu i _) (by simpa [hs] using hhigh)
  have hleft : vs f k (5*k) (3*k) = 3*k := by
    have e := filled_of_band k f hf 0 (5*k) k (3*k) (by omega) (by omega)
      (Or.inl (band_strip k 0 hk (Or.inl rfl)))
    rw [rect_sides,Nat.zero_add,show 5*k+3*k=8*k by omega,
      hs_const (fun i hi => by simpa using low1 i (by omega)),
      hs_const (fun i hi => by simpa using high1 i (by omega)),
      vs_const (fun i hi => wallL _ (by omega))] at e
    push_cast at e ⊢
    omega
  rw [raw_eq,rect_sides,show 5*k+3*k=8*k by omega,show k+3*k=4*k by omega,
    hs_const (fun i hi => low1 _ (by omega)),hs_const (fun i hi => high1 _ (by omega)),hleft] at htL
  have hLo : ∑ i ∈ Finset.range (3*k), (-1:ℤ) ≤ vs f (4*k) (5*k) (3*k) :=
    Finset.sum_le_sum fun i _ => hl _ _
  have hHi : vs f (4*k) (5*k) (3*k) ≤ ∑ i ∈ Finset.range (3*k), (1:ℤ) :=
    Finset.sum_le_sum fun i _ => hv _ _
  simp at hLo hHi
  push_cast at htL hLo hHi
  omega

private def wireProfile (x y : ℤ) (q : Fin 2 × Fin 2) : ℤ :=
  if q = (0,1) then -x else if q = (1,1) then y else 0

private def tripleProfile (a b c : ℤ) (q : Fin 2 × Fin 2) : ℤ :=
  if q = (0,1) then 0 else if q = (1,1) then a else if q = (0,0) then b else c

private theorem wire_iff {k : ℕ} (hk : 0 < k) (x y : ℤ) :
    simple k 0 (wireProfile x y) ↔ x=y ∧ 0 ≤ x ∧ x ≤ k := by
  constructor
  · intro h
    have hSum := simple_total k 0 hk (by decide) _ h
    obtain ⟨f,_,hf,ho,hh⟩ := h
    have ha := hh (0,0)
    have hb := hh (1,0)
    have hc := hh (0,1)
    simp [wireProfile,show 4*k+k=5*k by omega] at ha hb hc
    have ho' := wire_bound hk hf ho (by simpa using ha) (by simpa using hb) (by simpa [mul_neg] using hc)
    simp [wireProfile] at hSum
    exact ⟨by omega,ho'⟩
  · rintro ⟨rfl,hx,hxk⟩
    let F : Flow k := ⟨0,x.toNat,0,0,by omega,by omega,by omega,by omega⟩
    have h := route_simple F hk (a:=0) (Or.inl ⟨rfl,rfl⟩)
    have he : flowProfile F = wireProfile x x := by
      funext q
      obtain ⟨i,j⟩ := q
      fin_cases i <;> fin_cases j <;> simp [F,wireProfile,flowProfile,Int.toNat_of_nonneg hx]
    exact he ▸ h

private theorem triple_sum {k : ℕ} (hk : 0 < k) {a b c : ℤ} (h : simple k 3 (tripleProfile a b c)) :
    a+b+c = k := by
  have hS := simple_total k 3 hk le_rfl _ h
  simp [tripleProfile] at hS
  push_cast at hS
  omega

private theorem triple_real {k : ℕ} (hk : 0 < k) {a b c : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hh : a+b+c = k) :
    simple k 3 (tripleProfile a b c) := by
  let F : Flow k := ⟨k,(a+c).toNat,b.toNat,c.toNat,le_rfl,by omega,by omega,by omega⟩
  have h := route_simple F hk (a:=3) (Or.inr ⟨rfl,rfl⟩)
  have he : flowProfile F = tripleProfile a b c := by
    funext q
    obtain ⟨i,j⟩ := q
    have hAC : 0 ≤ a+c := by omega
    fin_cases i <;> fin_cases j <;>
      simp [F,tripleProfile,flowProfile,Int.toNat_of_nonneg hAC,Int.toNat_of_nonneg hb,Int.toNat_of_nonneg hc] <;> omega
  exact he ▸ h

private theorem rotate_reach {n : ℕ} (a b : Fin n) :
    ∃ t : ℕ, ((finRotate n : Fin n → Fin n)^[t]) a = b := by
  letI := a.neZero
  refine ⟨(b-a).val,?_⟩
  rw [← finCycle_eq_finRotate_iterate]
  change a + (b-a) = b
  abel

private theorem fibre_cycle {A B : Type} [Fintype A] (key : A → B) :
    ∃ next : Equiv.Perm A, ∀ i j, key i = key j ↔ ∃ t : ℕ, (((next : A → A)^[t]) i) = j := by
  classical
  let S (b : B) := {i : A // key i = b}
  let T (b : B) := Fintype.card (S b)
  let e (b : B) : S b ≃ Fin (T b) := Fintype.equivFin _
  let p (b : B) : Equiv.Perm (S b) := (e b).trans ((finRotate (T b)).trans (e b).symm)
  let E := Equiv.sigmaFiberEquiv key
  let P := Equiv.sigmaCongrRight p
  let next := E.symm.trans (P.trans E)
  have step_on (b : B) (u : S b) : next (E ⟨b,u⟩) = E ⟨b,p b u⟩ := by
    simp [next,P]
  have iter_on (t : ℕ) (b : B) (u : S b) :
      ((next : A → A)^[t]) (E ⟨b,u⟩) = E ⟨b,((p b : S b → S b)^[t]) u⟩ := by
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [Function.iterate_succ_apply',ih,step_on]
  have iter_eq (t : ℕ) (b : B) (u : S b) :
      e b (((p b : S b → S b)^[t]) u) = ((finRotate (T b) : Fin (T b) → Fin (T b))^[t]) (e b u) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [Function.iterate_succ_apply',p,Equiv.trans_apply,Equiv.apply_symm_apply,ih]
  refine ⟨next,fun i j => ?_⟩
  constructor
  · intro h
    let u : S (key i) := ⟨i,rfl⟩
    let v : S (key i) := ⟨j,h.symm⟩
    obtain ⟨t,ht⟩ := rotate_reach (e (key i) u) (e (key i) v)
    refine ⟨t,?_⟩
    have hh := (e (key i)).injective ((iter_eq t _ u).trans ht)
    have hN := iter_on t _ u
    rw [hh] at hN
    exact hN
  · rintro ⟨t,ht⟩
    have he := iter_on t (key i) (⟨i,rfl⟩ : S (key i))
    change ((next : A → A)^[t]) i = _ at he
    rw [ht] at he
    exact (((p (key i) : S (key i) → S (key i))^[t]) ⟨i,rfl⟩).2 ▸
      congrArg key he.symm

end PEqualNP.Outside.L_lib_2279_aux

theorem PEqualNP.Outside.L_lib_2279 :
      letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let F := Fin 2 × Fin 2
  let attainable := fun (seed : Bool) (k : Nat) (w : F → Int) =>
    let C := Nat → Nat → Fin 3
    let step := fun (u v : Fin 3) => if (u.val+1) % 3 = v.val then (1 : Int) else -1
    let sign := fun (i : Nat) => if i < 18 ∨ (seed = true ∧ 28 ≤ i ∧ i < 31) then (1 : Int) else -1
    let B := k
    let L := 3*k
    let p := B+L
    let D := 9*k
    let mesh := fun (x y : Nat) => x % p ≤ B ∨ y % p ≤ B
    ∃ f : C, (f 0 0).val = 0 ∧
      (∀ x ≤ D, ∀ y ≤ D, mesh x y →
        (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
        (y < D → mesh x (y+1) → f x y ≠ f x (y+1))) ∧
      (∀ i < D,
        step (f i 0) (f (i+1) 0) = sign (i/k) ∧
        step (f D i) (f D (i+1)) = sign (9+i/k) ∧
        step (f (D-i) D) (f (D-(i+1)) D) = sign (18+i/k) ∧
        step (f 0 (D-i)) (f 0 (D-(i+1))) = sign (27+i/k)) ∧
      ∀ q : F,
        let x := q.1.val*p+B
        let y := q.2.val*p+B
        (∑ i ∈ Finset.range L,
          (step (f (x+i) y) (f (x+i+1) y) + step (f (x+L) (y+i)) (f (x+L) (y+i+1)) -
          step (f (x+i) (y+L)) (f (x+i+1) (y+L)) - step (f x (y+i)) (f x (y+i+1)))) = 6*w q
  let wire := fun k (x y : Int) => attainable false k (fun q =>
    if q = (0,1) then -x else if q = (1,1) then y else 0)
  let triple := fun k (a b c : Int) => attainable true k (fun q =>
    if q = (0,1) then 0 else if q = (1,1) then a else if q = (0,0) then b else c)
  ∀ v e : Nat, ∀ ends : Fin e → Fin v × Fin v,
  let C := Sum (Fin v) (Fin e × Fin 3)
  let I := C × Fin 3
  let Key := Sum (Fin v × Fin 3) (Fin e × Fin 3)
  let key := fun i : I => Sum.elim
    (fun u : Fin v => (Sum.inl (u,i.2) : Key))
    (fun ec : Fin e × Fin 3 => if i.2 = 0 then Sum.inl ((ends ec.1).1,ec.2)
      else if i.2 = 1 then Sum.inl ((ends ec.1).2,ec.2) else Sum.inr ec) i.1
  let read := fun (x : I → Int) (u : Fin v) (c : Fin 3) => x (Sum.inl u,c)
  let good := fun (k : Nat) (w : Fin v → Fin 3 → Int) =>
    (∀ u c, 0 ≤ w u c) ∧ (∀ u, (∑ c, w u c) = (k : Int)) ∧
    ∀ j c, w (ends j).1 c + w (ends j).2 c ≤ (k : Int)
  ∃ next : Equiv.Perm I,
    (∀ i j : I, key i = key j ↔ ∃ t : Nat, (next^[t]) i = j) ∧
    let fits := fun (k : Nat) (x : I → Int) =>
      (∀ c : C, triple k (x (c,0)) (x (c,1)) (x (c,2))) ∧
      ∀ i : I, wire k (x i) (x (next i))
    (∀ k : Nat, 0 < k →
      (∀ x, fits k x → good k (read x)) ∧
      ∀ w, good k w → ∃! x, fits k x ∧ read x = w) ∧
    ((∃ x, fits 1 x) ↔ ∃ col : Fin v → Fin 3, ∀ j, col (ends j).1 ≠ col (ends j).2) ∧
    (∀ k : Nat, 2 ≤ k → ∃ x, fits k x) := by
  intro F attainable wire triple v e ends C I Key key read good
  classical
  have displayed (s : Bool) (k : ℕ) (w : F → ℤ) :
      attainable s k w ↔ L_lib_2279_aux.simple k (if s then 3 else 0) w := by
    have hp : k+3*k=4*k := by omega
    have hsign (i : ℕ) :
        (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
          if i < 18 ∨ (s = true ∧ 28 ≤ i ∧ i < 31) then (1:ℤ) else -1) =
        L_lib_2279_aux.outputSign (if s then 3 else 0) i := by
      unfold L_lib_2279_aux.outputSign L_lib_2279_aux.familyWord
      cases s
      · simp [show ¬(28 ≤ i ∧ i < 28) by omega]
      · simp
    unfold attainable L_lib_2279_aux.simple
    dsimp only
    simp only [hp,L_lib_2279_aux.legal,L_lib_2279_aux.band,L_lib_2279_aux.outer,
      L_lib_2279_aux.che,L_lib_2279_aux.cve,L_lib_2279_aux.rawRect,L_lib_2279_aux.step_bridge,
      hsign]
    apply exists_congr
    intro f
    have h0 : (f 0 0).val = 0 ↔ f 0 0 = 0 := ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
    simp only [h0] <;> rfl
  have wEq (k : ℕ) (hk : 0 < k) (x y : ℤ) : wire k x y ↔ x=y ∧ 0 ≤ x ∧ x ≤ k := by
    have he :
        (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
          fun q : Fin 2 × Fin 2 => if q = (0,1) then -x else if q = (1,1) then y else 0) =
        L_lib_2279_aux.wireProfile x y := by
      funext q
      simp only [L_lib_2279_aux.wireProfile]
      split_ifs <;> rfl
    unfold wire
    rw [displayed,ite_eq_right (by decide : false ≠ true)]
    rw [show _ = L_lib_2279_aux.wireProfile x y from he]
    exact L_lib_2279_aux.wire_iff hk x y
  have tEq (k : ℕ) (a b c : ℤ) : triple k a b c ↔ L_lib_2279_aux.simple k 3 (L_lib_2279_aux.tripleProfile a b c) := by
    have he :
        (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
          fun q : Fin 2 × Fin 2 => if q = (0,1) then 0 else if q = (1,1) then a else if q = (0,0) then b else c) =
        L_lib_2279_aux.tripleProfile a b c := by
      funext q
      simp only [L_lib_2279_aux.tripleProfile]
      split_ifs <;> rfl
    unfold triple
    rw [displayed,ite_eq_left (rfl : true = true)]
    rw [show _ = L_lib_2279_aux.tripleProfile a b c from he]
  obtain ⟨next,hNext⟩ := L_lib_2279_aux.fibre_cycle key
  refine ⟨next,hNext,?_⟩
  intro fits
  have fit_arith (k : ℕ) (hk : 0 < k) (x : I → ℤ) :
      fits k x ↔ (∀ c : C, x (c,0)+x (c,1)+x (c,2)=k) ∧
        ∀ i : I, x i=x (next i) ∧ 0 ≤ x i ∧ x i ≤ k := by
    constructor
    · rintro ⟨ht,hw⟩
      exact ⟨fun c => L_lib_2279_aux.triple_sum hk ((tEq _ _ _ _).mp (ht c)),
        fun i => (wEq _ hk _ _).mp (hw i)⟩
    · rintro ⟨ht,hw⟩
      exact ⟨fun c => (tEq _ _ _ _).mpr (L_lib_2279_aux.triple_real hk
        (hw (c,0)).2.1 (hw (c,1)).2.1 (hw (c,2)).2.1 (ht c)),
        fun i => (wEq _ hk _ _).mpr (hw i)⟩
  have follows {k : ℕ} (hk : 0 < k) {x : I → ℤ} (h : fits k x)
      (i j : I) (hij : key i = key j) : x i = x j := by
    have e (t : ℕ) : x i = x ((next^[t]) i) := by
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans (((fit_arith _ hk _).mp h).2 _).1
    obtain ⟨t,ht⟩ := (hNext i j).mp hij
    exact (e t).trans (congrArg x ht)
  have keyL (j : Fin e) (c : Fin 3) :
      key (Sum.inr (j,c),0) = key (Sum.inl (ends j).1,c) := by simp [key]
  have keyR (j : Fin e) (c : Fin 3) :
      key (Sum.inr (j,c),1) = key (Sum.inl (ends j).2,c) := by simp [key,show (1:Fin 3) ≠ 0 by decide]
  have keyS (j : Fin e) (c : Fin 3) :
      key (Sum.inr (j,c),2) = Sum.inr (j,c) := by
    simp [key,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide]
  have portL {k : ℕ} (hk : 0 < k) {x : I → ℤ} (h : fits k x) (j : Fin e) (c : Fin 3) :
      x (Sum.inr (j,c),0) = read x (ends j).1 c := follows hk h _ _ (keyL j c)
  have portR {k : ℕ} (hk : 0 < k) {x : I → ℤ} (h : fits k x) (j : Fin e) (c : Fin 3) :
      x (Sum.inr (j,c),1) = read x (ends j).2 c := follows hk h _ _ (keyR j c)
  have good_cast {k : ℕ} {w : Fin v → Fin 3 → ℤ} (h : good k w) (u : Fin v) (c : Fin 3) :
      w u c ≤ k := by
    have hs : w u 0 + w u 1 + w u 2 = k := by simpa [Fin.sum_univ_three] using h.2.1 u
    have h0 := h.1 u 0
    have h1 := h.1 u 1
    have h2 := h.1 u 2
    fin_cases c
    · change w u 0 ≤ k; omega
    · change w u 1 ≤ k; omega
    · change w u 2 ≤ k; omega
  have to_good {k : ℕ} (hk : 0 < k) (x : I → ℤ) (h : fits k x) : good k (read x) := by
    obtain ⟨ht,hw⟩ := (fit_arith _ hk _).mp h
    refine ⟨fun u c => (hw (Sum.inl u,c)).2.1,fun u => ?_,fun j c => ?_⟩
    · simpa [Fin.sum_univ_three,read] using ht (Sum.inl u)
    · have hs := ht (Sum.inr (j,c))
      rw [portL hk h j c,portR hk h j c] at hs
      have hn := (hw (Sum.inr (j,c),2)).2.1
      omega
  have from_good {k : ℕ} (hk : 0 < k) (w : Fin v → Fin 3 → ℤ) (h : good k w) :
      ∃! x, fits k x ∧ read x = w := by
    let a : Key → ℤ := Sum.elim (fun p => w p.1 p.2)
      (fun p => (k:ℤ)-w (ends p.1).1 p.2-w (ends p.1).2 p.2)
    let x : I → ℤ := fun i => a (key i)
    have hRead : read x = w := rfl
    have addL (j : Fin e) (c : Fin 3) : x (Sum.inr (j,c),0) = w (ends j).1 c :=
      congrArg a (keyL j c)
    have addR (j : Fin e) (c : Fin 3) : x (Sum.inr (j,c),1) = w (ends j).2 c :=
      congrArg a (keyR j c)
    have addS (j : Fin e) (c : Fin 3) :
        x (Sum.inr (j,c),2) = (k:ℤ)-w (ends j).1 c-w (ends j).2 c :=
      congrArg a (keyS j c)
    refine ⟨x,⟨(fit_arith _ hk _).mpr ⟨?_,?_⟩,hRead⟩,?_⟩
    · intro c
      rcases c with u | ⟨j,d⟩
      · simpa [Fin.sum_univ_three,x,a,key] using h.2.1 u
      · rw [addL j d,addR j d,addS j d]
        ring
    · intro i
      have hn : key i = key (next i) := (hNext i (next i)).mpr ⟨1,by simp⟩
      refine ⟨congrArg a hn,?_⟩
      change 0 ≤ a (key i) ∧ a (key i) ≤ k
      cases key i with
      | inl p => exact ⟨h.1 p.1 p.2,good_cast h p.1 p.2⟩
      | inr p =>
        have h0 := h.1 (ends p.1).1 p.2
        have h1 := h.1 (ends p.1).2 p.2
        have h2 := h.2.2 p.1 p.2
        dsimp only [a,Sum.elim_inr]
        omega
    · intro y hy
      have readY (u : Fin v) (c : Fin 3) : read y u c = w u c :=
        congrFun (congrFun hy.2 u) c
      funext i
      rcases i with ⟨u | ⟨j,c⟩,t⟩
      · exact readY u t
      · have hL := (portL hk hy.1 j c).trans (readY _ _)
        have hR := (portR hk hy.1 j c).trans (readY _ _)
        have hs := ((fit_arith _ hk _).mp hy.1).1 (Sum.inr (j,c))
        rw [hL,hR] at hs
        fin_cases t
        · exact hL.trans (addL j c).symm
        · exact hR.trans (addR j c).symm
        · change y (Sum.inr (j,c),2) = x (Sum.inr (j,c),2)
          rw [addS j c]
          omega
  refine ⟨fun k hk => ⟨to_good hk,from_good hk⟩,?_,?_⟩
  · constructor
    · rintro ⟨x,hx⟩
      let w := read x
      have h := to_good (by decide : 0 < 1) x hx
      have he (u : Fin v) : ∃ c : Fin 3, w u c = 1 := by
        by_contra! hn
        have hz (c : Fin 3) : w u c = 0 := by
          have h0 := h.1 u c
          have h1 := good_cast h u c
          have h2 := hn c
          change 0 ≤ w u c at h0
          change w u c ≤ 1 at h1
          omega
        have hs := h.2.1 u
        change ∑ c, w u c = 1 at hs
        simp [hz] at hs
      choose col hcol using he
      refine ⟨col,fun j hj => ?_⟩
      have hb := h.2.2 j (col (ends j).1)
      change w (ends j).1 (col (ends j).1) + w (ends j).2 (col (ends j).1) ≤ 1 at hb
      have hR := hcol (ends j).2
      rw [← hj] at hR
      rw [hcol,hR] at hb
      omega
    · rintro ⟨col,hcol⟩
      let w (u : Fin v) (c : Fin 3) : ℤ := if c = col u then 1 else 0
      have hw : good 1 w := by
        refine ⟨fun u c => by unfold w; split <;> omega,fun u => by simp [w],fun j c => ?_⟩
        change w (ends j).1 c + w (ends j).2 c ≤ 1
        by_cases hL : c = col (ends j).1 <;> by_cases hR : c = col (ends j).2
        · exact (hcol j (hL.symm.trans hR)).elim
        all_goals norm_num [w,hL,hR,hcol j,(hcol j).symm]
      obtain ⟨x,hx,_⟩ := from_good (by decide : 0 < 1) w hw
      exact ⟨x,hx.1⟩
  · intro k hk
    let a : ℤ := (k/2 : ℕ)
    let w (_ : Fin v) (c : Fin 3) : ℤ := if c=2 then (k:ℤ)-2*a else a
    have hm : 0 ≤ a ∧ 2*a ≤ k ∧ (k:ℤ)-2*a ≤ a := by dsimp [a]; omega
    have hb (u : Fin v) (c : Fin 3) : 0 ≤ w u c ∧ w u c ≤ a := by unfold w; split <;> omega
    have hw : good k w := by
      refine ⟨fun u c => (hb u c).1,fun u => ?_,fun j c => ?_⟩
      · rw [Fin.sum_univ_three]
        simp [w,show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide]
        omega
      · have hL := (hb (ends j).1 c).2
        have hR := (hb (ends j).2 c).2
        omega
    obtain ⟨x,hx,_⟩ := from_good (by omega) w hw
    exact ⟨x,hx.1⟩
