import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_617_aux.Initial

private def shade (a p t : ℕ) : Fin 3 :=
  ⟨(a + min t p + 2*(t-p)) % 3, Nat.mod_lt _ (by decide)⟩

private theorem forward (a p t : ℕ) :
    ((shade a p (t+1)).val == ((shade a p t).val + 1) % 3) = decide (t < p) := by
  by_cases h : t < p
  · have h' : t+1 ≤ p := by omega
    simp [shade, Nat.min_eq_left h', Nat.min_eq_left (Nat.le_of_lt h), h,
      Nat.sub_eq_zero_of_le h', Nat.sub_eq_zero_of_le (Nat.le_of_lt h)]
    omega
  · have h' : p ≤ t := by omega
    simp [shade, Nat.min_eq_right h', Nat.min_eq_right (show p ≤ t+1 by omega), h]
    omega

private theorem changes (a p t : ℕ) : shade a p t ≠ shade a p (t+1) := by
  intro he
  have hh := congrArg Fin.val he
  by_cases h : t < p
  · have h' : t+1 ≤ p := by omega
    simp [shade, Nat.min_eq_left h', Nat.min_eq_left (Nat.le_of_lt h)] at hh
    omega
  · have h' : p ≤ t := by omega
    simp [shade, Nat.min_eq_right h', Nat.min_eq_right (show p ≤ t+1 by omega)] at hh
    omega

private theorem countPrefix (n p : ℕ) :
    (List.range n).countP (fun t => decide (t < p)) = min n p := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : n < p
    · simp [List.range_succ, List.countP_append, ih, h, Nat.min_eq_left (Nat.le_of_lt h),
        Nat.min_eq_left (show n+1 ≤ p by omega)]
    · simp [List.range_succ, List.countP_append, ih, h, Nat.min_eq_right (Nat.le_of_not_gt h),
        Nat.min_eq_right (show p ≤ n+1 by omega)]

private theorem blockUnique {d i j a b : ℕ} (ha : a < d) (hb : b < d)
    (h : i*d+a = j*d+b) : i = j ∧ a = b := by
  have hi : i = j := by
    rcases lt_trichotomy i j with hij | hij | hji
    · have z := Nat.mul_le_mul_right d (show i+1 ≤ j by omega)
      rw [Nat.add_mul, one_mul] at z
      omega
    · exact hij
    · have z := Nat.mul_le_mul_right d (show j+1 ≤ i by omega)
      rw [Nat.add_mul, one_mul] at z
      omega
  subst j
  exact ⟨rfl, by omega⟩

theorem realize (k m s : ℕ) (hs : 0 < s) (src dst : Fin m → Fin k)
    (start : Fin k → Fin 3) (p : Fin m → Fin (s+1))
    (allowed : ∀ e, ((start (src e)).val + (p e).val + 2*(s-(p e).val)) % 3 =
      (start (dst e)).val) :
    let n := k+m*(s-1)
    let v := fun (e : Fin m) (t : ℕ) =>
      if t = 0 then (src e).val else if t = s then (dst e).val else k+e.val*(s-1)+(t-1)
    let proper := fun g : ℕ → Fin 3 => ∀ e t, t < s → g (v e t) ≠ g (v e (t+1))
    ∃ f : List (Fin 3), f.length = n ∧ (∀ i : Fin k, f.getD i.val 0 = start i) ∧
      proper (fun a => f.getD a 0) ∧ ∀ e : Fin m, (List.range s).countP (fun t =>
        (f.getD (v e (t+1)) 0).val == ((f.getD (v e t) 0).val + 1) % 3) = (p e).val := by
  classical
  dsimp only
  let d := s-1
  let n := k+m*d
  let point := fun (e : Fin m) (t : ℕ) =>
    if t = 0 then (src e).val else if t = s then (dst e).val else k+e.val*d+(t-1)
  let decodes := fun (x : ℕ) (z : Fin m × ℕ) =>
    0 < z.2 ∧ z.2 < s ∧ x = k+z.1.val*d+(z.2-1)
  let color := fun x : ℕ => if h : x < k then start ⟨x,h⟩ else
    if h' : ∃ z, decodes x z then
      let z := Classical.choose h'
      shade (start (src z.1)).val (p z.1).val z.2
    else 0
  let f := List.ofFn (fun i : Fin n => color i.val)
  have get (x : ℕ) (h : x < n) : f.getD x 0 = color x := by
    have hx : x < f.length := by simpa [f] using h
    rw [List.getD_eq_getElem _ _ hx]
    simp [f]
  have hk : k ≤ n := Nat.le_add_right _ _
  have term (i : Fin k) : f.getD i.val 0 = start i := by
    rw [get i.val (by have := i.isLt; omega)]
    simp [color, i.isLt]
  have path (e : Fin m) (t : ℕ) (ht : t ≤ s) :
      f.getD (point e t) 0 = shade (start (src e)).val (p e).val t := by
    by_cases h0 : t = 0
    · subst t
      simpa [point,shade, Nat.mod_eq_of_lt (start (src e)).isLt] using term (src e)
    by_cases he : t = s
    · subst t
      have hp : (p e).val ≤ s := by have := (p e).isLt; omega
      rw [show point e s = (dst e).val by simp [point,h0], term]
      apply Fin.ext
      simpa [shade,Nat.min_eq_right hp] using (allowed e).symm
    let x := k+e.val*d+(t-1)
    have hd : t-1 < d := by dsimp [d]; omega
    have hx : x < n := by
      have z := Nat.mul_le_mul_right d (show e.val+1 ≤ m from e.isLt)
      rw [Nat.add_mul,one_mul] at z
      dsimp [n,x]
      omega
    have hl : ¬x < k := by dsimp [x]; omega
    have pre : ∃ z, decodes x z := ⟨(e,t), by dsimp [decodes,x]; exact ⟨by omega,by omega,rfl⟩⟩
    let z := Classical.choose pre
    have spec : decodes x z := Classical.choose_spec pre
    obtain ⟨hz0,hzs,hze⟩ := spec
    have bz : z.2-1 < d := by dsimp [d]; omega
    have hn : e.val*d+(t-1) = z.1.val*d+(z.2-1) := by dsimp [x] at hze; omega
    obtain ⟨hi, hj⟩ := blockUnique hd bz hn
    have h1 : z.1 = e := Fin.ext hi.symm
    have h2 : z.2 = t := by omega
    rw [show point e t = x by simp [point,h0,he,x], get _ hx]
    simpa only [color, dif_neg hl, dif_pos pre] using
      (show shade (start (src z.1)).val (p z.1).val z.2 = _ by rw [h1,h2])
  refine ⟨f, by simp [f,n,d], term, ?_, ?_⟩
  · intro e t ht
    change f.getD (point e t) 0 ≠ f.getD (point e (t+1)) 0
    rw [path _ _ (by omega), path _ _ (by omega)]
    exact changes _ _ _
  · intro e
    change (List.range s).countP (fun t =>
      (f.getD (point e (t+1)) 0).val == ((f.getD (point e t) 0).val + 1) % 3) = (p e).val
    calc
      _ = (List.range s).countP (fun t => decide (t < (p e).val)) := by
        apply List.countP_congr
        intro t ht
        have ht' := List.mem_range.mp ht
        rw [path _ _ (by omega),path _ _ (by omega)]
        exact forward _ _ _
      _ = _ := by rw [countPrefix,Nat.min_eq_right (by have := (p e).isLt; omega)]
end PEqualNP.Outside.L_pcx_617_aux.Initial
