import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24615_aux

open PEqualNP.UniformTemplate

theorem testBit_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hp : p N = true
    · simp only [hp, ↓reduceIte]
      rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have h2 : ¬ N = t := by omega
        have h3 : t < N + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : N = t
        · subst h2
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h2, h3]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      by_cases h1 : t < N
      · have h3 : t < N + 1 := by omega
        simp [h1, h3]
      · by_cases h2 : N = t
        · subst h2
          simp at hp
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h3]

theorem maskOf_congr (N : Nat) (p q : Nat → Bool) (h : ∀ t, t < N → p t = q t) :
    maskOf N p = maskOf N q := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [testBit_maskOf, testBit_maskOf]
  by_cases ht : t < N
  · rw [h t ht]
  · simp [ht]

theorem maskOf_and (N : Nat) (p q : Nat → Bool) :
    maskOf N p &&& maskOf N q = maskOf N (fun t => p t && q t) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and, testBit_maskOf, testBit_maskOf, testBit_maskOf]
  generalize decide (t < N) = a
  generalize p t = b
  generalize q t = c
  cases a <;> cases b <;> cases c <;> rfl

theorem maskOf_or (N : Nat) (p q : Nat → Bool) :
    maskOf N p ||| maskOf N q = maskOf N (fun t => p t || q t) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_or, testBit_maskOf, testBit_maskOf, testBit_maskOf]
  generalize decide (t < N) = a
  generalize p t = b
  generalize q t = c
  cases a <;> cases b <;> cases c <;> rfl

theorem maskOf_not (N : Nat) (p : Nat → Bool) :
    (2 ^ N - 1) ^^^ maskOf N p = maskOf N (fun t => !p t) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_maskOf, testBit_maskOf]
  generalize decide (t < N) = a
  generalize p t = b
  cases a <;> cases b <;> rfl

theorem maskOf_full (N : Nat) (p : Nat → Bool) :
    (maskOf N p == 2 ^ N - 1) = true ↔ ∀ t, t < N → p t = true := by
  rw [beq_iff_eq]
  constructor
  · intro h t ht
    have h1 : (maskOf N p).testBit t = (2 ^ N - 1).testBit t := by rw [h]
    rw [testBit_maskOf, Nat.testBit_two_pow_sub_one] at h1
    simpa [ht] using h1
  · intro h
    apply Nat.eq_of_testBit_eq
    intro t
    rw [testBit_maskOf, Nat.testBit_two_pow_sub_one]
    by_cases ht : t < N
    · simp [ht, h t ht]
    · simp [ht]

theorem any_range_congr (n : Nat) (f g : Nat → Bool) (h : ∀ v, v < n → f v = g v) :
    (List.range n).any f = (List.range n).any g := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨v, hv, hf⟩
    exact ⟨v, hv, by rw [← h v (List.mem_range.mp hv)]; exact hf⟩
  · rintro ⟨v, hv, hf⟩
    exact ⟨v, hv, by rw [h v (List.mem_range.mp hv)]; exact hf⟩

def enc (n d1 d2 d3 d4 : Nat) : Nat := d1 + n * (d2 + n * (d3 + n * d4))

theorem low (n d X : Nat) (h : d < n) : (d + n * X) % n = d := by
  rw [Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt h

theorem high (n d X : Nat) (h : d < n) : (d + n * X) / n = X := by
  have hn : 0 < n := by omega
  rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt h, Nat.zero_add]

theorem dig_lt (n t a : Nat) (hn : 0 < n) : dig n t a < n := by
  unfold dig
  exact Nat.mod_lt _ hn

theorem dig1 (n t : Nat) : dig n t 1 = t % n := by
  unfold dig
  simp

theorem dig2 (n t : Nat) : dig n t 2 = t / n % n := by
  unfold dig
  simp

theorem dig3 (n t : Nat) : dig n t 3 = t / n / n % n := by
  show t / n ^ 2 % n = _
  rw [Nat.div_div_eq_div_mul, Nat.pow_two]

theorem dig4 (n t : Nat) : dig n t 4 = t / n / n / n % n := by
  have e : n ^ 3 = n * (n * n) := by ring
  show t / n ^ 3 % n = _
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, e]

theorem dig_enc1 (n d1 d2 d3 d4 : Nat) (h1 : d1 < n) : dig n (enc n d1 d2 d3 d4) 1 = d1 := by
  rw [dig1]
  exact low n d1 _ h1

theorem dig_enc2 (n d1 d2 d3 d4 : Nat) (h1 : d1 < n) (h2 : d2 < n) : dig n (enc n d1 d2 d3 d4) 2 = d2 := by
  rw [dig2]
  unfold enc
  rw [high n d1 _ h1]
  exact low n d2 _ h2

theorem dig_enc3 (n d1 d2 d3 d4 : Nat) (h1 : d1 < n) (h2 : d2 < n) (h3 : d3 < n) :
    dig n (enc n d1 d2 d3 d4) 3 = d3 := by
  rw [dig3]
  unfold enc
  rw [high n d1 _ h1, high n d2 _ h2]
  exact low n d3 _ h3

theorem dig_enc4 (n d1 d2 d3 d4 : Nat) (h1 : d1 < n) (h2 : d2 < n) (h3 : d3 < n) (h4 : d4 < n) :
    dig n (enc n d1 d2 d3 d4) 4 = d4 := by
  rw [dig4]
  unfold enc
  rw [high n d1 _ h1, high n d2 _ h2, high n d3 _ h3]
  exact Nat.mod_eq_of_lt h4

theorem setDig_enc1 (n d1 d2 d3 d4 v : Nat) (h1 : d1 < n) :
    setDig n (enc n d1 d2 d3 d4) 1 v = enc n v d2 d3 d4 := by
  have e1 : enc n d1 d2 d3 d4 = enc n 0 d2 d3 d4 + d1 * n ^ 0 := by unfold enc; ring
  have e2 : enc n v d2 d3 d4 = enc n 0 d2 d3 d4 + v * n ^ 0 := by unfold enc; ring
  show enc n d1 d2 d3 d4 - dig n (enc n d1 d2 d3 d4) 1 * n ^ 0 + v * n ^ 0 = _
  rw [dig_enc1 n d1 d2 d3 d4 h1, e1, Nat.add_sub_cancel]
  exact e2.symm

theorem setDig_enc2 (n d1 d2 d3 d4 v : Nat) (h1 : d1 < n) (h2 : d2 < n) :
    setDig n (enc n d1 d2 d3 d4) 2 v = enc n d1 v d3 d4 := by
  have e1 : enc n d1 d2 d3 d4 = enc n d1 0 d3 d4 + d2 * n ^ 1 := by unfold enc; ring
  have e2 : enc n d1 v d3 d4 = enc n d1 0 d3 d4 + v * n ^ 1 := by unfold enc; ring
  show enc n d1 d2 d3 d4 - dig n (enc n d1 d2 d3 d4) 2 * n ^ 1 + v * n ^ 1 = _
  rw [dig_enc2 n d1 d2 d3 d4 h1 h2, e1, Nat.add_sub_cancel]
  exact e2.symm

theorem setDig_enc3 (n d1 d2 d3 d4 v : Nat) (h1 : d1 < n) (h2 : d2 < n) (h3 : d3 < n) :
    setDig n (enc n d1 d2 d3 d4) 3 v = enc n d1 d2 v d4 := by
  have e1 : enc n d1 d2 d3 d4 = enc n d1 d2 0 d4 + d3 * n ^ 2 := by unfold enc; ring
  have e2 : enc n d1 d2 v d4 = enc n d1 d2 0 d4 + v * n ^ 2 := by unfold enc; ring
  show enc n d1 d2 d3 d4 - dig n (enc n d1 d2 d3 d4) 3 * n ^ 2 + v * n ^ 2 = _
  rw [dig_enc3 n d1 d2 d3 d4 h1 h2 h3, e1, Nat.add_sub_cancel]
  exact e2.symm

theorem iter_succ (n r m : Nat) (rs : List Rule) : ∀ (k : Nat) (s : List Nat),
    iter n r m rs (k + 1) s = PEqualNP.UniformTemplate.round n r m rs (iter n r m rs k s) := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih =>
    intro s
    show iter n r m rs (k + 1) (PEqualNP.UniformTemplate.round n r m rs s) = _
    rw [ih]
    rfl


def mk3 (n r : Nat) (f : Nat → Nat → Nat → Bool) :=
  maskOf (n^r) (fun t => f (dig n t 1) (dig n t 2) (dig n t 3))

theorem enc_bound (n r x y z h : Nat) (hr : 3 ≤ r) (hx : x<n) (hy : y<n) (hz : z<n)
    (hh : h<n^(r-3)) : enc n x y z h<n^r := by
  have pow : n^r = n*(n*(n*n^(r-3))) := by
    calc
      n^r = n^(3+(r-3)) := by congr 1 <;> omega
      _ = _ := by rw [pow_add]; ring
  rw [pow]
  unfold enc
  have grow (a b c : Nat) (ha : a<n) (hb : b<c) : a+n*b<n*c := by
    have h := Nat.mul_le_mul_left n hb
    rw [Nat.mul_succ] at h
    omega
  exact grow _ _ _ hx (grow _ _ _ hy (grow _ _ _ hz hh))

theorem enc_cover (n r t : Nat) (hn : 0<n) (hr : 3≤r) (ht : t<n^r) :
    ∃ x y z h, x<n ∧ y<n ∧ z<n ∧ h<n^(r-3) ∧ t=enc n x y z h := by
  have pow : n^r = n*(n*(n*n^(r-3))) := by
    calc
      n^r = n^(3+(r-3)) := by congr 1 <;> omega
      _ = _ := by rw [pow_add]; ring
  rw [pow] at ht
  have h1 : t/n<n*(n*n^(r-3)) := Nat.div_lt_of_lt_mul ht
  have h2 : t/n/n<n*n^(r-3) := Nat.div_lt_of_lt_mul h1
  have h3 : t/n/n/n<n^(r-3) := Nat.div_lt_of_lt_mul h2
  refine ⟨_,_,_,_,Nat.mod_lt t hn,Nat.mod_lt (t/n) hn,Nat.mod_lt (t/n/n) hn,h3,?_⟩
  unfold enc
  rw [Nat.mod_add_div,Nat.mod_add_div,Nat.mod_add_div]

theorem mk3_and (n r : Nat) (f g : Nat → Nat → Nat → Bool) :
    mk3 n r f &&& mk3 n r g = mk3 n r (fun x y z => f x y z && g x y z) :=
  maskOf_and _ _ _

theorem mk3_or (n r : Nat) (f g : Nat → Nat → Nat → Bool) :
    mk3 n r f ||| mk3 n r g = mk3 n r (fun x y z => f x y z || g x y z) :=
  maskOf_or _ _ _

theorem mk3_const (n r : Nat) (hn : 0 < n) (b : Bool) : (mk3 n r (fun _ _ _ => b) == 2 ^ (n ^ r) - 1) = b := by
  unfold mk3
  cases b with
  | true => exact (maskOf_full _ _).mpr (fun _ _ => rfl)
  | false =>
    rw [Bool.eq_false_iff]
    intro h
    exact Bool.noConfusion ((maskOf_full _ _).mp h 0 (Nat.pow_pos hn))

theorem mk3_ex1 (n r : Nat) (hn : 0<n) (hr : 3≤r) (f : Nat → Nat → Nat → Bool) :
    maskOf (n^r) (fun t => (List.range n).any fun v => (mk3 n r f).testBit (setDig n t 1 v)) =
    mk3 n r (fun x y z => (List.range n).any fun v => f v y z) := by
  apply maskOf_congr
  intro t ht
  obtain ⟨x,y,z,h,hx,hy,hz,hh,rfl⟩ := enc_cover n r t hn hr ht
  apply any_range_congr
  intro v hv
  rw [setDig_enc1 n x y z h v hx]
  unfold mk3
  rw [testBit_maskOf]
  simp [enc_bound n r v y z h hr hv hy hz hh,dig_enc1,dig_enc2,dig_enc3,hx,hy,hz,hv]

theorem mk3_ex2 (n r : Nat) (hn : 0<n) (hr : 3≤r) (f : Nat → Nat → Nat → Bool) :
    maskOf (n^r) (fun t => (List.range n).any fun v => (mk3 n r f).testBit (setDig n t 2 v)) =
    mk3 n r (fun x y z => (List.range n).any fun v => f x v z) := by
  apply maskOf_congr
  intro t ht
  obtain ⟨x,y,z,h,hx,hy,hz,hh,rfl⟩ := enc_cover n r t hn hr ht
  apply any_range_congr
  intro v hv
  rw [setDig_enc2 n x y z h v hx hy]
  unfold mk3
  rw [testBit_maskOf]
  simp [enc_bound n r x v z h hr hx hv hz hh,dig_enc1,dig_enc2,dig_enc3,hx,hy,hz,hv]

theorem mk3_ex3 (n r : Nat) (hn : 0<n) (hr : 3≤r) (f : Nat → Nat → Nat → Bool) :
    maskOf (n^r) (fun t => (List.range n).any fun v => (mk3 n r f).testBit (setDig n t 3 v)) =
    mk3 n r (fun x y z => (List.range n).any fun v => f x y v) := by
  apply maskOf_congr
  intro t ht
  obtain ⟨x,y,z,h,hx,hy,hz,hh,rfl⟩ := enc_cover n r t hn hr ht
  apply any_range_congr
  intro v hv
  rw [setDig_enc3 n x y z h v hx hy hz]
  unfold mk3
  rw [testBit_maskOf]
  simp [enc_bound n r x y v h hr hx hy hv hh,dig_enc1,dig_enc2,dig_enc3,hx,hy,hz,hv]
def T : List Rule := [.prev 9,.eq 2 3,.and 1 2,.ex 2 3,.E 3 2,.and 4 5,.ex 3 6,.eq 1 2,.or 7 8]
def extend (n m : Nat) (S : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter (fun p => p.1=p.2 ∨ ∃ z : Fin n, (p.1,z) ∈ S ∧ adj m z p.2 = true)

theorem in_extend {n m} (S : Finset (Fin n × Fin n)) (x y : Fin n) :
    (x,y) ∈ extend n m S ↔ x=y ∨ ∃ z : Fin n, (x,z) ∈ S ∧ adj m z y = true := by
  classical
  simp [extend]

theorem extend_mono (n m : Nat) : Monotone (extend n m) := by
  intro S R h p hp
  obtain ⟨x,y⟩ := p
  rw [in_extend] at hp ⊢
  rcases hp with hxy | ⟨z,hz,e⟩
  · exact Or.inl hxy
  · exact Or.inr ⟨z,h hz,e⟩

def level (n m : Nat) : Nat → Finset (Fin n × Fin n)
  | 0 => ∅
  | k+1 => extend n m (level n m k)

def val {n} (S : Finset (Fin n × Fin n)) (x y : Nat) : Bool :=
  if hx : x<n then if hy : y<n then decide ((⟨x,hx⟩,⟨y,hy⟩) ∈ S) else false else false

theorem val_fin {n} (S : Finset (Fin n × Fin n)) (x y : Fin n) : val S x y = true ↔ (x,y) ∈ S := by
  simp [val,x.isLt,y.isLt]

theorem one_round (n r m : Nat) (hn : 0<n) (hr : 3≤r) (s : List Nat) (S : Finset (Fin n × Fin n))
    (hin : getRel s 9 = mk3 n r (fun x y _ => val S x y)) :
    getRel (round n r m T s) 9 = mk3 n r (fun x y _ => val (extend n m S) x y) := by
  let Q := fun (i w : Nat) => maskOf (n^r) (fun t => (List.range n).any fun v => w.testBit (setDig n t i v))
  change Q 3 ((Q 2 ((getRel s 9) &&& mk3 n r (fun _ y z => y == z))) &&& mk3 n r (fun _ y z => adj m z y)) ||| mk3 n r (fun x y _ => x==y) = _
  dsimp only [Q]
  rw [hin,mk3_and,mk3_ex2 n r hn hr,mk3_and,mk3_ex3 n r hn hr,mk3_or]
  apply maskOf_congr
  intro t ht
  let x : Fin n := ⟨dig n t 1,dig_lt _ _ _ hn⟩
  let y : Fin n := ⟨dig n t 2,dig_lt _ _ _ hn⟩
  change (((List.range n).any fun z => ((List.range n).any fun w => val S x w && w==z) && adj m z y) || (x.val==y.val)) = val (extend n m S) x y
  rw [Bool.eq_iff_iff,val_fin,in_extend]
  simp only [Bool.or_eq_true,List.any_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro (⟨z,hz,⟨w,hw,hm,hwz⟩,e⟩|he)
    · subst w
      exact Or.inr ⟨⟨z,hz⟩,(val_fin S x ⟨z,hz⟩).mp hm,e⟩
    · exact Or.inl (Fin.ext he)
  · rintro (he|⟨z,hz,e⟩)
    · exact Or.inr (congrArg Fin.val he)
    · exact Or.inl ⟨z,z.isLt,⟨z,z.isLt,(val_fin S x z).mpr hz,rfl⟩,e⟩

theorem rounds (n r m k : Nat) (hn : 0<n) (hr : 3≤r) :
    getRel (iter n r m T k (T.map fun _ => 0)) 9 = mk3 n r (fun x y _ => val (level n m k) x y) := by
  induction k with
  | zero =>
    change 0 = maskOf _ _
    apply Nat.eq_of_testBit_eq
    intro i
    simp [testBit_maskOf,val,level]
  | succ k ih => rw [iter_succ]; exact one_round _ _ _ hn hr _ _ ih

theorem full {n r} (hn : 0<n) (hr : 3≤r) (S : Finset (Fin n × Fin n)) :
    (mk3 n r (fun x y _ => val S x y) == 2^(n^r)-1) = true ↔ ∀ x y : Fin n,(x,y)∈S := by
  unfold mk3
  rw [maskOf_full]
  constructor
  · intro h x y
    have e := h (enc n x y 0 0) (enc_bound n r x y 0 0 hr x.isLt y.isLt hn (Nat.pow_pos hn))
    rw [dig_enc1 _ _ _ _ _ x.isLt,dig_enc2 _ _ _ _ _ x.isLt y.isLt] at e
    exact (val_fin S x y).mp e
  · intro h t ht
    let x : Fin n := ⟨dig n t 1,dig_lt _ _ _ hn⟩
    let y : Fin n := ⟨dig n t 2,dig_lt _ _ _ hn⟩
    exact (val_fin S x y).mpr (h x y)

def Conn (n m : Nat) : Prop :=
  ∀ S : Nat → Bool, (∃ u, u<n ∧ S u=true) →
    (∀ u v, u<n → v<n → S u=true → adj m u v=true → S v=true) →
    ∀ v, v<n → S v=true

theorem closed {n m} (S : Nat → Bool) (h : ∀ u v, u<n → v<n → S u=true → adj m u v=true → S v=true) :
    ∀ k (x y : Fin n), (x,y)∈level n m k → S x=true → S y=true := by
  intro k
  induction k with
  | zero => simp [level]
  | succ k ih =>
    intro x y e hx
    rcases (in_extend _ _ _).mp e with rfl|⟨z,hz,hedge⟩
    · exact hx
    · exact h z y z.isLt y.isLt (ih x z hz hx) hedge


theorem finset_iterate_stabilizes_from_empty {α : Type*} [Fintype α]
    (F : Finset α → Finset α) (hF : Monotone F) (S : ℕ → Finset α)
    (h0 : S 0 = ∅) (hs : ∀ i, S (i+1) = F (S i))
    (k : ℕ) (hk : Fintype.card α ≤ k) : S (k+1) = S k := by
  classical
  have grow (i : ℕ) : S i ≤ S (i+1) := by
    induction i with
    | zero => rw [h0]; exact Finset.empty_subset _
    | succ i ih => exact (hs i).symm ▸ (hs (i+1)).symm ▸ hF ih
  have strict (i : ℕ) (h : S (i+1) ≠ S i) : (S i).card < (S (i+1)).card :=
    Finset.card_lt_card (lt_of_le_of_ne (grow i) (Ne.symm h))
  have count (i : ℕ) (h : S (i+1) ≠ S i) : i+1 ≤ (S (i+1)).card := by
    induction i with
    | zero => have step := strict 0 h; omega
    | succ i ih =>
      have prev : S (i+1) ≠ S i := by
        intro eq
        apply h
        exact (hs (i+1)).trans ((congrArg F eq).trans (hs i).symm)
      have c := ih prev
      have step := strict (i+1) h
      omega
  by_contra ne
  have a := count k ne
  have b := Finset.card_le_univ (S (k+1))
  omega


theorem stable (n m k : Nat) (hk : n*n≤k) : extend n m (level n m k) = level n m k := by
  apply finset_iterate_stabilizes_from_empty (extend n m) (extend_mono ..) (level n m) rfl (fun _ => rfl) k
  simpa using hk

theorem complete {n m k} (hk : n*n≤k) : (∀ x y : Fin n,(x,y)∈level n m k) ↔ Conn n m := by
  constructor
  · intro all S ⟨u,hu,hs⟩ h v hv
    exact closed S h k ⟨u,hu⟩ ⟨v,hv⟩ (all ..) hs
  · intro conn x y
    let C := level n m k
    have hs : extend n m C = C := stable n m k hk
    let P := fun v => val C x v
    have root : P x = true := by
      apply (val_fin C x x).mpr
      rw [← hs]
      exact (in_extend C x x).mpr (Or.inl rfl)
    have extendP : ∀ u v, u<n → v<n → P u=true → adj m u v=true → P v=true := by
      intro u v hu hv hp he
      apply (val_fin C x ⟨v,hv⟩).mpr
      rw [← hs]
      exact (in_extend C x ⟨v,hv⟩).mpr (Or.inr ⟨⟨u,hu⟩,(val_fin C x ⟨u,hu⟩).mp hp,he⟩)
    exact (val_fin C x y).mp (conn P ⟨x,x.isLt,root⟩ extendP y y.isLt)

theorem main : ∀ r : ℕ, 3 ≤ r →
  ∃ rules : List PEqualNP.UniformTemplate.Rule,
    PEqualNP.UniformTemplate.WellFormed r false rules = true ∧ rules.length ≤ 12 ∧
    ∀ n m : ℕ, 1 ≤ n →
      (∀ k : ℕ, rules.length * n ^ r ≤ k →
        (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m rules k (rules.map fun _ => 0)) rules.length == 2 ^ (n ^ r) - 1) = PEqualNP.UniformTemplate.answer n r m rules) ∧
      (PEqualNP.UniformTemplate.answer n r m rules = true ↔
        ∀ S : ℕ → Bool, (∃ u : ℕ, u < n ∧ S u = true) →
          (∀ u v : ℕ, u < n → v < n → S u = true → PEqualNP.UniformTemplate.adj m u v = true → S v = true) →
          ∀ v : ℕ, v < n → S v = true) := by
  intro r hr
  refine ⟨T,?_,by decide,?_⟩
  · have h2 : 2≤r := by omega
    have h1 : 1≤r := by omega
    simp [T,WellFormed,wfAux,hr,h2,h1]
  intro n m hn
  have prod : n*n ≤ n^r := by
    rw [←pow_two]
    exact Nat.pow_le_pow_right hn (by omega)
  have clock : n*n ≤ T.length*n^r := prod.trans (Nat.le_mul_of_pos_left _ (by decide))
  have test (k : Nat) (hk : T.length*n^r ≤ k) :
      (getRel (iter n r m T k (T.map fun _ => 0)) T.length == 2^(n^r)-1) = true ↔ Conn n m := by
    change (getRel _ 9 == _) = true ↔ _
    rw [rounds n r m k hn hr,full hn hr,complete (clock.trans hk)]
  have ans : answer n r m T = true ↔ Conn n m := test _ le_rfl
  exact ⟨fun k hk => Bool.eq_iff_iff.mpr ((test k hk).trans ans.symm),ans⟩

end PEqualNP.Outside.L_lib_24615_aux
theorem PEqualNP.Outside.L_lib_24615 : ∀ r : ℕ, 3 ≤ r →
  ∃ rules : List PEqualNP.UniformTemplate.Rule,
    PEqualNP.UniformTemplate.WellFormed r false rules = true ∧ rules.length ≤ 12 ∧
    ∀ n m : ℕ, 1 ≤ n →
      (∀ k : ℕ, rules.length * n ^ r ≤ k →
        (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m rules k (rules.map fun _ => 0)) rules.length == 2 ^ (n ^ r) - 1) = PEqualNP.UniformTemplate.answer n r m rules) ∧
      (PEqualNP.UniformTemplate.answer n r m rules = true ↔
        ∀ S : ℕ → Bool, (∃ u : ℕ, u < n ∧ S u = true) →
          (∀ u v : ℕ, u < n → v < n → S u = true → PEqualNP.UniformTemplate.adj m u v = true → S v = true) →
          ∀ v : ℕ, v < n → S v = true) := by
  exact PEqualNP.Outside.L_lib_24615_aux.main
