import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25797_aux

private def Center (s cen : ℕ → ℤ) (f : ℕ → ℕ → ℕ → ℤ)
    (g i j : ℕ) : ℤ := s g * (f g i j - cen g)


private def step (a b : Fin 3) : ℤ := if (a.val + 1) % 3 = b.val then 1 else -1

private lemma step_unit (a b : Fin 3) : |step a b| = 1 := by
  unfold step
  split <;> norm_num

private lemma step_mod : ∀ a b : Fin 3, a ≠ b → ((a.val : ℤ) + step a b) % 3 = b.val := by decide

private lemma square : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → b ≠ d → c ≠ d →
    step a b + step b d = step a c + step c d := by decide

private def height (col : ℕ → ℕ → Fin 3) (i j : ℕ) : ℤ :=
  (col 0 0).val + (∑ k ∈ Finset.range i, step (col k 0) (col (k+1) 0)) +
    ∑ k ∈ Finset.range j, step (col i k) (col i (k+1))

private lemma horiz (col : ℕ → ℕ → Fin 3) (i j : ℕ) :
    height col i (j+1) = height col i j + step (col i j) (col i (j+1)) := by
  simp only [height,Finset.sum_range_succ]
  ring

private lemma vert0 (col : ℕ → ℕ → Fin 3) (i : ℕ) :
    height col (i+1) 0 = height col i 0 + step (col i 0) (col (i+1) 0) := by
  simp only [height,Finset.sum_range_zero,add_zero,Finset.sum_range_succ]
  ring

private lemma move_mod (u : ℤ) (a b : Fin 3) (h : u % 3 = a.val) (hne : a ≠ b) :
    (u + step a b) % 3 = b.val := by
  have hh := step_mod a b hne
  omega

private lemma lift_height (R C : ℕ) (col : ℕ → ℕ → Fin 3)
    (hr : ∀ i j : ℕ, i < R → j + 1 < C → col i j ≠ col i (j+1))
    (hc : ∀ i j : ℕ, i + 1 < R → j < C → col i j ≠ col (i+1) j) :
    (∀ i j, i < R → j < C → height col i j % 3 = ((col i j).val : ℤ)) ∧
    (∀ i j, i + 1 < R → j < C → height col (i+1) j = height col i j + step (col i j) (col (i+1) j)) := by
  constructor
  · intro i j hi hj
    have axis (i : ℕ) (hi : i < R) : height col i 0 % 3 = (col i 0).val := by
      induction i with
      | zero =>
        simp only [height,Finset.sum_range_zero,add_zero]
        have := (col 0 0).isLt
        omega
      | succ i ih =>
        rw [vert0]
        exact move_mod _ _ _ (ih (by omega)) (hc i 0 hi (by omega))
    induction j with
    | zero => exact axis i hi
    | succ j ih =>
      rw [horiz]
      exact move_mod _ _ _ (ih (by omega)) (hr i j hi hj)
  · intro i j hi hj
    induction j with
    | zero => exact vert0 col i
    | succ j ih =>
      rw [horiz,horiz col i j,ih (by omega)]
      have h := square (col i j) (col i (j+1)) (col (i+1) j) (col (i+1) (j+1))
        (hr i j (by omega) hj) (hc i j hi (by omega)) (hc i (j+1) hi hj) (hr (i+1) j hi hj)
      omega

private lemma unit_cases (z : ℤ) (h : |z| = 1) : z = 1 ∨ z = -1 := by
  rcases le_total 0 z with h₀ | h₀
  · left
    simpa only [abs_of_nonneg h₀] using h
  · right
    rw [abs_of_nonpos h₀] at h
    omega

private lemma cell_up {a b c z : ℤ}
    (hb : |b-a| = 1) (hc : |c-a| = 1) (hd : |z-b| = 1) (he : |z-c| = 1) (h : a ≠ z) :
    b = c ∧ a + z = 2*b ∧ |b-a| = 1 := by
  refine ⟨?_,?_,hb⟩ <;>
    rcases unit_cases _ hb with hb | hb <;> rcases unit_cases _ hc with hc | hc <;>
    rcases unit_cases _ hd with hd | hd <;> rcases unit_cases _ he with he | he <;> omega

private def D (i j k l : ℕ) : ℤ := (Nat.dist i k : ℤ) + (Nat.dist j l : ℤ)

private lemma D_symm (i j k l : ℕ) : D i j k l = D k l i j := by
  simp only [D,Nat.dist_comm i k,Nat.dist_comm j l]

private lemma D_triangle (i j k l p q : ℕ) : D i j p q ≤ D i j k l + D k l p q := by
  have a : (Nat.dist i p : ℤ) ≤ (Nat.dist i k : ℤ) + (Nat.dist k p : ℤ) := by
    exact_mod_cast Nat.dist.triangle_inequality i k p
  have b : (Nat.dist j q : ℤ) ≤ (Nat.dist j l : ℤ) + (Nat.dist l q : ℤ) := by
    exact_mod_cast Nat.dist.triangle_inequality j l q
  unfold D
  omega

private lemma unit_path (N : ℕ) (u : ℕ → ℤ) (h : ∀ i, i+1 < N → |u (i+1)-u i| = 1)
    (i k : ℕ) (hi : i < N) (hk : k < N) : |u i-u k| ≤ (Nat.dist i k : ℤ) := by
  have up (i k : ℕ) (hik : i ≤ k) (hk : k < N) : |u k-u i| ≤ (k:ℤ)-i := by
    induction k with
    | zero =>
      have e : i = 0 := by omega
      subst i
      simp
    | succ k ih =>
      by_cases he : i = k+1
      · subst i
        simp
      · have hv := h k hk
        have hh := ih (by omega) (by omega)
        calc
          |u (k+1)-u i| = |(u (k+1)-u k)+(u k-u i)| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
          _ ≤ _ := by rw [hv]; omega
  rcases le_total i k with h₀ | h₀
  · rw [Nat.dist_eq_sub_of_le h₀,abs_sub_comm]
    have h := up i k h₀ hk
    omega
  · rw [Nat.dist_eq_sub_of_le_right h₀]
    have h := up k i h₀ hi
    omega

private lemma grid_lip (R C : ℕ) (u : ℕ → ℕ → ℤ)
    (h : ∀ i j, i < R → j+1 < C → |u i (j+1)-u i j| = 1)
    (v : ∀ i j, i+1 < R → j < C → |u (i+1) j-u i j| = 1)
    (i j k l : ℕ) (hi : i < R) (hj : j < C) (hk : k < R) (hl : l < C) :
    |u i j-u k l| ≤ D i j k l := by
  have h₁ := unit_path C (u i) (fun t ht => h i t hi ht) j l hj hl
  have h₂ := unit_path R (fun t => u t l) (fun t ht => v t l ht hl) i k hi hk
  calc
    |u i j-u k l| = |(u i j-u i l)+(u i l-u k l)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by unfold D; omega

abbrev Pin := ℕ × ℕ × ℤ

private lemma extend (S : Set Pin)
    (pairwise : ∀ p ∈ S, ∀ q ∈ S, |p.2.2-q.2.2| ≤ D p.1 p.2.1 q.1 q.2.1) :
    ∃ u : ℕ → ℕ → ℤ, (∀ p ∈ S, u p.1 p.2.1 = p.2.2) ∧
      ∀ i j k l, |u i j-u k l| ≤ D i j k l := by
  classical
  by_cases hs : S.Nonempty
  · obtain ⟨r,hr⟩ := hs
    let F (i j : ℕ) : Set ℤ := {v | ∃ s ∈ S, v = s.2.2 + D i j s.1 s.2.1}
    have ne (i j : ℕ) : (F i j).Nonempty := ⟨_,r,hr,rfl⟩
    have below (i j : ℕ) : BddBelow (F i j) := by
      refine ⟨r.2.2-D i j r.1 r.2.1,?_⟩
      intro z hz
      obtain ⟨s,hₛ,rfl⟩ := hz
      have p := (le_abs_self (r.2.2-s.2.2)).trans (pairwise r hr s hₛ)
      rw [D_symm r.1 r.2.1 s.1 s.2.1] at p
      have t := D_triangle s.1 s.2.1 i j r.1 r.2.1
      rw [D_symm s.1 s.2.1 i j] at t
      omega
    let u (i j : ℕ) := sInf (F i j)
    have upper (i j : ℕ) (p : Pin) (hp : p ∈ S) : u i j ≤ p.2.2+D i j p.1 p.2.1 :=
      csInf_le (below ..) ⟨p,hp,rfl⟩
    have u_le (i j k l : ℕ) : u i j ≤ u k l+D i j k l := by
      obtain ⟨p,hp,e⟩ : u k l ∈ F k l := Int.csInf_mem (ne ..) (below ..)
      have h := upper i j p hp
      have t := D_triangle i j k l p.1 p.2.1
      omega
    refine ⟨u,?_,?_⟩
    · intro p hp
      refine le_antisymm ?_ (le_csInf (ne ..) ?_)
      · simpa [D] using upper p.1 p.2.1 p hp
      · intro z hz
        obtain ⟨q,hq,rfl⟩ := hz
        have h := (le_abs_self (p.2.2-q.2.2)).trans (pairwise p hp q hq)
        omega
    · intro i j k l
      have h := u_le i j k l
      have h' := u_le k l i j
      rw [D_symm k l i j] at h'
      rw [abs_le]
      omega
  · refine ⟨fun _ _ => 0, ?_, ?_⟩
    · intro p hp
      exact (hs ⟨p,hp⟩).elim
    · intro i j k l
      unfold D
      simp only [sub_self,abs_zero]
      positivity

-- Rounding to the checkerboard parity makes each grid step a unit step.
private def liftParity (z p : ℤ) : ℤ := z+(p-z)%2

private lemma parity_step (a b p : ℤ) (h : |b-a| ≤ 1) :
    liftParity a p % 3 ≠ liftParity b (p+1) % 3 := by
  rw [abs_le] at h
  unfold liftParity
  omega

private lemma parity_diag (a b p q : ℤ) (h : p%2 = q%2) (hd : b-a = 2 ∨ b-a = -2) :
    liftParity a p % 3 ≠ liftParity b q % 3 := by
  unfold liftParity
  omega

private def paint (z : ℤ) : Fin 3 := ⟨(z%3).toNat,by have := Int.emod_lt_of_pos z (by decide : (0:ℤ) < 3); omega⟩

private lemma paint_inj_mod {a b : ℤ} (h : a%3 ≠ b%3) : paint a ≠ paint b := by
  intro he
  have e := congrArg Fin.val he
  change (a%3).toNat = (b%3).toNat at e
  have ha := Int.emod_nonneg a (by decide : (3:ℤ) ≠ 0)
  have hb := Int.emod_nonneg b (by decide : (3:ℤ) ≠ 0)
  omega

private theorem height_iff :
    ∀ (R C : ℕ) (d : ℕ → ℕ → Fin 3) (grp : ℕ → ℕ → ℕ),
  ((∃ col : ℕ → ℕ → Fin 3,
      ((∀ i j : ℕ, i < R → j + 1 < C → col i j ≠ col i (j + 1)) ∧ (∀ i j : ℕ, i + 1 < R → j < C → col i j ≠ col (i + 1) j) ∧ (∀ i j : ℕ, i + 1 < R → j + 1 < C → (d i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧ (d i j = 2 → col i (j + 1) ≠ col (i + 1) j)))) ↔
   (∃ f : ℕ → ℕ → ℕ → ℤ,
      (∀ i j : ℕ, i + 1 < R → j + 1 < C →
       (d i j = 1 → (f (grp i j) i (j + 1) = f (grp i j) (i + 1) j ∧ f (grp i j) i j + f (grp i j) (i + 1) (j + 1) = 2 * f (grp i j) i (j + 1) ∧ |f (grp i j) i (j + 1) - f (grp i j) i j| = 1)) ∧
       (d i j = 2 → (f (grp i j) i j = f (grp i j) (i + 1) (j + 1) ∧ f (grp i j) i (j + 1) + f (grp i j) (i + 1) j = 2 * f (grp i j) i j ∧ |f (grp i j) i j - f (grp i j) i (j + 1)| = 1))) ∧
      (∀ i j k l : ℕ, i + 1 < R → j + 1 < C → k + 1 < R → l + 1 < C → d i j ≠ 0 → d k l ≠ 0 →
       ∀ a b p q : ℕ, a ≤ 1 → b ≤ 1 → p ≤ 1 → q ≤ 1 →
         |f (grp i j) (i + a) (j + b) - f (grp k l) (k + p) (l + q)| ≤ ((Nat.dist (i + a) (k + p) + Nat.dist (j + b) (l + q) : ℕ) : ℤ)))) := by
  intro R C d grp
  constructor
  · rintro ⟨col,hr,hc,hd⟩
    obtain ⟨hmod,hvert⟩ := lift_height R C col hr hc
    let u := height col
    have U (i j : ℕ) : |u i (j+1)-u i j| = 1 := by
      unfold u
      rw [horiz,add_sub_cancel_left]
      exact step_unit ..
    have V (i j : ℕ) (hi : i+1 < R) (hj : j < C) : |u (i+1) j-u i j| = 1 := by
      unfold u
      rw [hvert i j hi hj,add_sub_cancel_left]
      exact step_unit ..
    have colored (i j k l : ℕ) (hi : i < R) (hj : j < C) (hk : k < R) (hl : l < C)
        (h : col i j ≠ col k l) : u i j ≠ u k l := by
      intro eq
      apply h
      apply Fin.ext
      have he := congrArg (fun t : ℤ => t%3) eq
      change height col i j % 3 = height col k l % 3 at he
      rw [hmod i j hi hj,hmod k l hk hl] at he
      exact_mod_cast he
    refine ⟨fun _ => u,?_,?_⟩
    · intro i j hi hj
      have h₁ := U i j
      have h₂ := V i j hi (by omega)
      have h₃ := V i (j+1) hi hj
      have h₄ := U (i+1) j
      constructor
      · intro h
        exact cell_up h₁ h₂ h₃ h₄ (colored i j (i+1) (j+1) (by omega) (by omega) hi hj ((hd i j hi hj).1 h))
      · intro h
        have htop : |u i j-u i (j+1)| = 1 := by rwa [abs_sub_comm]
        have hbottom : |u (i+1) j-u (i+1) (j+1)| = 1 := by rwa [abs_sub_comm]
        have hA := cell_up htop h₃ h₂ hbottom
          (colored i (j+1) (i+1) j (by omega) hj hi (by omega) ((hd i j hi hj).2 h))
        exact hA
    · intro i j k l hi hj hk hl h₀ h₁ a b p q ha hb hp hq
      have h := grid_lip R C u (fun i j _ _ => U i j) V (i+a) (j+b) (k+p) (l+q)
        (by omega) (by omega) (by omega) (by omega)
      simpa [D,Nat.cast_add] using h
  · rintro ⟨f,hshape,hgap⟩
    let S : Set Pin := {s | ∃ i j a b : ℕ, i+1 < R ∧ j+1 < C ∧ d i j ≠ 0 ∧ a ≤ 1 ∧ b ≤ 1 ∧
      s = (i+a,j+b,f (grp i j) (i+a) (j+b))}
    obtain ⟨u,hu,hd⟩ := extend S (by
      intro p hp q hq
      obtain ⟨i,j,a,b,hi,hj,hd,ha,hb,rfl⟩ := hp
      obtain ⟨k,l,c,e,hk,hl,he,hc,hₑ,rfl⟩ := hq
      simpa [D,Nat.cast_add] using hgap i j k l hi hj hk hl hd he a b c e ha hb hc hₑ)
    have pin (i j a b : ℕ) (hi : i+1 < R) (hj : j+1 < C) (h : d i j ≠ 0) (ha : a ≤ 1) (hb : b ≤ 1) :
        u (i+a) (j+b) = f (grp i j) (i+a) (j+b) :=
      hu (i+a,j+b,_) ⟨i,j,a,b,hi,hj,h,ha,hb,rfl⟩
    have one (i : ℕ) : Nat.dist i (i+1) = 1 := by rw [Nat.dist_eq_sub_of_le (by omega)]; omega
    refine ⟨fun i j => paint (liftParity (u i j) ((i:ℤ)+j)),?_,?_,?_⟩
    · intro i j hi hj
      apply paint_inj_mod
      push_cast
      rw [← add_assoc]
      apply parity_step
      simpa [D,one,abs_sub_comm] using hd i j i (j+1)
    · intro i j hi hj
      apply paint_inj_mod
      push_cast
      rw [add_right_comm (i:ℤ) 1 (j:ℤ)]
      apply parity_step
      simpa [D,one,abs_sub_comm] using hd i j (i+1) j
    · intro i j hi hj
      have pins (h : d i j ≠ 0) :
          (u i j = f (grp i j) i j) ∧ (u i (j+1) = f (grp i j) i (j+1)) ∧
          (u (i+1) j = f (grp i j) (i+1) j) ∧ (u (i+1) (j+1) = f (grp i j) (i+1) (j+1)) :=
        ⟨pin i j 0 0 hi hj h (by decide) (by decide),
          pin i j 0 1 hi hj h (by decide) (by decide),
          pin i j 1 0 hi hj h (by decide) (by decide),
          pin i j 1 1 hi hj h (by decide) (by decide)⟩
      constructor
      · intro h
        have hz : d i j ≠ 0 := by rw [h]; decide
        obtain ⟨A,B,C,Z⟩ := pins hz
        rcases (hshape i j hi hj).1 h with ⟨_,he,hs⟩
        rw [← A,← B,← Z] at he
        rw [← A,← B] at hs
        apply paint_inj_mod
        apply parity_diag
        · push_cast; omega
        · rcases unit_cases _ hs with hr | hr <;> omega
      · intro h
        have hz : d i j ≠ 0 := by rw [h]; decide
        obtain ⟨A,B,C,Z⟩ := pins hz
        rcases (hshape i j hi hj).2 h with ⟨_,he,hs⟩
        rw [← A,← B,← C] at he
        rw [← A,← B] at hs
        apply paint_inj_mod
        apply parity_diag
        · push_cast; omega
        · rcases unit_cases _ hs with hr | hr <;> omega

private def Tilt (d : Fin 3) (i j : ℕ) (x : ℕ → ℕ → ℤ) : Prop :=
  (d = 1 → (x i (j+1) = x (i+1) j ∧ x i j + x (i+1) (j+1) = 2 * x i (j+1) ∧
    |x i (j+1) - x i j| = 1)) ∧
  (d = 2 → (x i j = x (i+1) (j+1) ∧ x i (j+1) + x (i+1) j = 2 * x i j ∧
    |x i j - x i (j+1)| = 1))

private def Affine (i j : ℕ) (x y : ℕ → ℕ → ℤ) (s t : ℤ) : Prop :=
  ∀ a b : ℕ, a ≤ 1 → b ≤ 1 → y (i+a) (j+b) = t + s * x (i+a) (j+b)

private def Coeff (d : Fin 3) (a b : ℕ) : ℤ :=
  if d = 1 then (a : ℤ) + (b : ℤ) else (b : ℤ) - (a : ℤ)

private theorem direction {d : Fin 3} (hd : d ≠ 0) : d = 1 ∨ d = 2 := by
  fin_cases d <;> simp_all

private theorem abs_one {z : ℤ} (h : |z| = 1) : z = 1 ∨ z = -1 := by
  by_cases hz : 0 ≤ z
  · exact Or.inl (by rwa [abs_of_nonneg hz] at h)
  · exact Or.inr (by rw [abs_of_neg (lt_of_not_ge hz)] at h; omega)

private theorem step_sign {d : Fin 3} {i j : ℕ} {x : ℕ → ℕ → ℤ}
    (hd : d ≠ 0) (h : Tilt d i j x) : x i (j+1) - x i j = 1 ∨ x i (j+1) - x i j = -1 := by
  rcases direction hd with h1 | h2
  · exact abs_one (h.1 h1).2.2
  · apply abs_one
    rw [abs_sub_comm]
    exact (h.2 h2).2.2

private theorem square_form {d : Fin 3} {i j : ℕ} {x : ℕ → ℕ → ℤ}
    (hd : d ≠ 0) (h : Tilt d i j x) (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) :
    x (i+a) (j+b) = x i j + (x i (j+1) - x i j) * Coeff d a b := by
  have a01 : a = 0 ∨ a = 1 := by omega
  have b01 : b = 0 ∨ b = 1 := by omega
  rcases direction hd with h1 | h2
  · obtain ⟨he,hf,_⟩ := h.1 h1
    rcases a01 with rfl | rfl <;> rcases b01 with rfl | rfl <;>
      norm_num [Coeff,h1,Nat.add_zero] <;> omega
  · obtain ⟨he,hf,_⟩ := h.2 h2
    have h21 : d ≠ 1 := by rw [h2]; decide
    rcases a01 with rfl | rfl <;> rcases b01 with rfl | rfl <;>
      norm_num [Coeff,h21,Nat.add_zero] <;> omega

private theorem square_affine {d : Fin 3} {i j : ℕ} {x y : ℕ → ℕ → ℤ}
    (hd : d ≠ 0) (hx : Tilt d i j x) (hy : Tilt d i j y) :
    ∃ s t : ℤ, (s = 1 ∨ s = -1) ∧ Affine i j x y s t := by
  let u := x i (j+1) - x i j
  let v := y i (j+1) - y i j
  let s := v * u
  have hu : u = 1 ∨ u = -1 := step_sign hd hx
  have hv : v = 1 ∨ v = -1 := step_sign hd hy
  have hsign : s = 1 ∨ s = -1 := by
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> norm_num [s,hu,hv]
  have hs : s * u = v := by rcases hu with hu | hu <;> simp [s,hu]
  refine ⟨s, y i j - s * x i j, hsign, ?_⟩
  intro a b ha hb
  rw [square_form hd hx a b ha hb, square_form hd hy a b ha hb]
  change y i j + v * Coeff d a b = (y i j - s * x i j) + s * (x i j + u * Coeff d a b)
  rw [← hs]
  ring

private theorem edge_values {d : Fin 3} {i j : ℕ} {x : ℕ → ℕ → ℤ}
    (hd : d ≠ 0) (h : Tilt d i j x) :
    x i j ≠ x i (j+1) ∧ x (i+1) j ≠ x (i+1) (j+1) ∧
      x i j ≠ x (i+1) j ∧ x i (j+1) ≠ x (i+1) (j+1) := by
  have hn := step_sign hd h
  rcases direction hd with h1 | h2
  · obtain ⟨he,hf,_⟩ := h.1 h1
    refine ⟨?_,?_,?_,?_⟩ <;> omega
  · obtain ⟨he,hf,_⟩ := h.2 h2
    refine ⟨?_,?_,?_,?_⟩ <;> omega

private theorem affine_unique {u v p q s t s' t' : ℤ}
    (huv : u ≠ v) (hp : p = t + s*u) (hq : q = t + s*v)
    (hp' : p = t' + s'*u) (hq' : q = t' + s'*v) :
    s = s' ∧ t = t' := by
  have hz : (s-s')*(u-v) = 0 := by
    calc
      _ = ((t+s*u)-(t+s*v)) - ((t'+s'*u)-(t'+s'*v)) := by ring
      _ = 0 := by rw [← hp,← hq,← hp',← hq']; simp
  have hss : s = s' := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr huv))
  rw [hss,hp'] at hp
  exact ⟨hss,by omega⟩

private theorem match_neighbour {d : Fin 3} {i j k l : ℕ} {x y : ℕ → ℕ → ℤ} {s t s' t' : ℤ}
    (hd : d ≠ 0) (hTilt : Tilt d i j x) (h : Affine i j x y s t) (h' : Affine k l x y s' t')
    (hn : (k = i ∧ (l = j+1 ∨ j = l+1)) ∨ (l = j ∧ (k = i+1 ∨ i = k+1))) :
    s = s' ∧ t = t' := by
  obtain ⟨htop,hbot,hleft,hright⟩ := edge_values hd hTilt
  rcases hn with ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl | rfl⟩
  · exact affine_unique hright
      (by simpa using h 0 1 (by decide) (by decide)) (h 1 1 (by decide) (by decide))
      (by simpa using h' 0 0 (by decide) (by decide)) (by simpa using h' 1 0 (by decide) (by decide))
  · exact affine_unique hleft
      (by simpa using h 0 0 (by decide) (by decide)) (by simpa using h 1 0 (by decide) (by decide))
      (by simpa using h' 0 1 (by decide) (by decide)) (h' 1 1 (by decide) (by decide))
  · exact affine_unique hbot
      (by simpa using h 1 0 (by decide) (by decide)) (h 1 1 (by decide) (by decide))
      (by simpa using h' 0 0 (by decide) (by decide)) (by simpa using h' 0 1 (by decide) (by decide))
  · exact affine_unique htop
      (by simpa using h 0 0 (by decide) (by decide)) (by simpa using h 0 1 (by decide) (by decide))
      (by simpa using h' 1 0 (by decide) (by decide)) (h' 1 1 (by decide) (by decide))

private theorem group_affine :
    ∀ (R C : ℕ) (d : ℕ → ℕ → Fin 3) (grp rk : ℕ → ℕ → ℕ) (f h : ℕ → ℕ → ℕ → ℤ),
  (∀ i j : ℕ, i + 1 < R → j + 1 < C → d i j ≠ 0 → (rk i j = 0 ∨ (∃ k l : ℕ, k + 1 < R ∧ l + 1 < C ∧ d k l ≠ 0 ∧ grp k l = grp i j ∧ rk k l < rk i j ∧ ((k = i ∧ (l = j + 1 ∨ j = l + 1)) ∨ (l = j ∧ (k = i + 1 ∨ i = k + 1)))))) →
  (∀ i j k l : ℕ, i + 1 < R → j + 1 < C → k + 1 < R → l + 1 < C → d i j ≠ 0 → d k l ≠ 0 → grp i j = grp k l → rk i j = 0 → rk k l = 0 → (i = k ∧ j = l)) →
  (∀ i j : ℕ, i + 1 < R → j + 1 < C →
       (d i j = 1 → (f (grp i j) i (j + 1) = f (grp i j) (i + 1) j ∧ f (grp i j) i j + f (grp i j) (i + 1) (j + 1) = 2 * f (grp i j) i (j + 1) ∧ |f (grp i j) i (j + 1) - f (grp i j) i j| = 1)) ∧
       (d i j = 2 → (f (grp i j) i j = f (grp i j) (i + 1) (j + 1) ∧ f (grp i j) i (j + 1) + f (grp i j) (i + 1) j = 2 * f (grp i j) i j ∧ |f (grp i j) i j - f (grp i j) i (j + 1)| = 1))) →
  (∀ i j : ℕ, i + 1 < R → j + 1 < C →
       (d i j = 1 → (h (grp i j) i (j + 1) = h (grp i j) (i + 1) j ∧ h (grp i j) i j + h (grp i j) (i + 1) (j + 1) = 2 * h (grp i j) i (j + 1) ∧ |h (grp i j) i (j + 1) - h (grp i j) i j| = 1)) ∧
       (d i j = 2 → (h (grp i j) i j = h (grp i j) (i + 1) (j + 1) ∧ h (grp i j) i (j + 1) + h (grp i j) (i + 1) j = 2 * h (grp i j) i j ∧ |h (grp i j) i j - h (grp i j) i (j + 1)| = 1))) →
  ∃ s t : ℕ → ℤ, (∀ e : ℕ, s e = 1 ∨ s e = -1) ∧
    ∀ i j : ℕ, i + 1 < R → j + 1 < C → d i j ≠ 0 → ∀ a b : ℕ, a ≤ 1 → b ≤ 1 →
      h (grp i j) (i + a) (j + b) = t (grp i j) + s (grp i j) * f (grp i j) (i + a) (j + b) := by
  intro R C d grp rk f h hparent hroot hf hh
  let Base (e i j : ℕ) := i+1 < R ∧ j+1 < C ∧ d i j ≠ 0 ∧ grp i j = e ∧ rk i j = 0
  have root (e : ℕ) : ∃ s t : ℤ, (s = 1 ∨ s = -1) ∧ ∀ i j, Base e i j → Affine i j (f e) (h e) s t := by
    classical
    by_cases he : ∃ i j, Base e i j
    · obtain ⟨i,j,hi,hj,hd,hg,hr⟩ := he
      obtain ⟨s,t,hs,ha⟩ := square_affine hd (hf i j hi hj) (hh i j hi hj)
      refine ⟨s,t,hs,fun k l ⟨hk,hl,hd',hg',hr'⟩ => ?_⟩
      obtain ⟨rfl,rfl⟩ := hroot i j k l hi hj hk hl hd hd' (hg.trans hg'.symm) hr hr'
      simpa only [hg] using ha
    · exact ⟨1,0,Or.inl rfl,fun i j hij => (he ⟨i,j,hij⟩).elim⟩
  choose s t hs hb using root
  have propagate (a : ℕ) : ∀ i j, rk i j = a → i+1 < R → j+1 < C → d i j ≠ 0 →
      Affine i j (f (grp i j)) (h (grp i j)) (s (grp i j)) (t (grp i j)) := by
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      intro i j hr hi hj hd
      rcases hparent i j hi hj hd with h0 | ⟨k,l,hk,hl,hd',hg,hlt,hn⟩
      · exact hb (grp i j) i j ⟨hi,hj,hd,rfl,h0⟩
      · have hprev := ih (rk k l) (hr ▸ hlt) k l rfl hk hl hd'
        rw [hg] at hprev
        obtain ⟨s',t',_,hthis⟩ := square_affine hd (hf i j hi hj) (hh i j hi hj)
        obtain ⟨hS,hT⟩ := match_neighbour hd (hf i j hi hj) hthis hprev hn
        rwa [hS,hT] at hthis
  exact ⟨s,t,hs,fun i j hi hj hd => propagate (rk i j) i j rfl hi hj hd⟩

end PEqualNP.Outside.L_lib_25797_aux

theorem PEqualNP.Outside.L_lib_25797 :
    ∀ (R C : ℕ) (d : ℕ → ℕ → Fin 3) (grp rk : ℕ → ℕ → ℕ) (f : ℕ → ℕ → ℕ → ℤ) (cen : ℕ → ℤ),
  (∀ i j : ℕ, i + 1 < R → j + 1 < C → d i j ≠ 0 → (rk i j = 0 ∨ (∃ k l : ℕ, k + 1 < R ∧ l + 1 < C ∧ d k l ≠ 0 ∧ grp k l = grp i j ∧ rk k l < rk i j ∧ ((k = i ∧ (l = j + 1 ∨ j = l + 1)) ∨ (l = j ∧ (k = i + 1 ∨ i = k + 1)))))) →
  (∀ i j k l : ℕ, i + 1 < R → j + 1 < C → k + 1 < R → l + 1 < C → d i j ≠ 0 → d k l ≠ 0 → grp i j = grp k l → rk i j = 0 → rk k l = 0 → (i = k ∧ j = l)) →
  (∀ i j : ℕ, i + 1 < R → j + 1 < C →
       (d i j = 1 → (f (grp i j) i (j + 1) = f (grp i j) (i + 1) j ∧ f (grp i j) i j + f (grp i j) (i + 1) (j + 1) = 2 * f (grp i j) i (j + 1) ∧ |f (grp i j) i (j + 1) - f (grp i j) i j| = 1)) ∧
       (d i j = 2 → (f (grp i j) i j = f (grp i j) (i + 1) (j + 1) ∧ f (grp i j) i (j + 1) + f (grp i j) (i + 1) j = 2 * f (grp i j) i j ∧ |f (grp i j) i j - f (grp i j) i (j + 1)| = 1))) →
  (∀ s : ℕ → ℤ, (∀ e : ℕ, s e = 1 ∨ s e = -1) →
     (∀ g e : ℕ, ∃ u : ℤ,
       ∀ i j k l : ℕ, i + 1 < R → j + 1 < C → k + 1 < R → l + 1 < C → d i j ≠ 0 → d k l ≠ 0 → grp i j = g → grp k l = e →
       ∀ a b p q : ℕ, a ≤ 1 → b ≤ 1 → p ≤ 1 → q ≤ 1 →
         |s g * f g (i + a) (j + b) - s e * f e (k + p) (l + q) - u| ≤ ((Nat.dist (i + a) (k + p) + Nat.dist (j + b) (l + q) : ℕ) : ℤ)) →
     (∀ i j k l : ℕ, i + 1 < R → j + 1 < C → k + 1 < R → l + 1 < C → d i j ≠ 0 → d k l ≠ 0 →
       ∀ a b p q : ℕ, a ≤ 1 → b ≤ 1 → p ≤ 1 → q ≤ 1 →
         |s (grp i j) * (f (grp i j) (i + a) (j + b) - cen (grp i j)) - s (grp k l) * (f (grp k l) (k + p) (l + q) - cen (grp k l))| ≤ ((Nat.dist (i + a) (k + p) + Nat.dist (j + b) (l + q) : ℕ) : ℤ))) →
  ((∃ col : ℕ → ℕ → Fin 3,
      ((∀ i j : ℕ, i < R → j + 1 < C → col i j ≠ col i (j + 1)) ∧ (∀ i j : ℕ, i + 1 < R → j < C → col i j ≠ col (i + 1) j) ∧ (∀ i j : ℕ, i + 1 < R → j + 1 < C → (d i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧ (d i j = 2 → col i (j + 1) ≠ col (i + 1) j)))) ↔
   (∃ s : ℕ → ℤ, (∀ e : ℕ, s e = 1 ∨ s e = -1) ∧
      (∀ g e : ℕ, ∃ u : ℤ,
       ∀ i j k l : ℕ, i + 1 < R → j + 1 < C → k + 1 < R → l + 1 < C → d i j ≠ 0 → d k l ≠ 0 → grp i j = g → grp k l = e →
       ∀ a b p q : ℕ, a ≤ 1 → b ≤ 1 → p ≤ 1 → q ≤ 1 →
         |s g * f g (i + a) (j + b) - s e * f e (k + p) (l + q) - u| ≤ ((Nat.dist (i + a) (k + p) + Nat.dist (j + b) (l + q) : ℕ) : ℤ)))) := by
  open L_lib_25797_aux in
  intro R C d grp rk f cen hparent hroot hf hcenter
  constructor
  · intro hcol
    obtain ⟨h,hh,hgap⟩ := height_iff R C d grp |>.mp hcol
    obtain ⟨s,t,hs,ht⟩ := group_affine R C d grp rk f h hparent hroot hf hh
    refine ⟨s,hs,fun g e => ⟨t e-t g,?_⟩⟩
    intro i j k l hi hj hk hl hdi hdk hg he a b p q ha hb hp hq
    have gap := hgap i j k l hi hj hk hl hdi hdk a b p q ha hb hp hq
    rw [ht i j hi hj hdi a b ha hb,ht k l hk hl hdk p q hp hq,hg,he] at gap
    convert gap using 2 <;> ring
  · rintro ⟨s,hs,hpair⟩
    apply (height_iff R C d grp).mpr
    refine ⟨Center s cen f,?_,hcenter s hs hpair⟩
    intro i j hi hj
    obtain ⟨h₁,h₂⟩ := hf i j hi hj
    rcases hs (grp i j) with hP | hN
    · simp only [Center,hP,one_mul]
      constructor
      · intro hd
        obtain ⟨eq,lin,gap⟩ := h₁ hd
        exact ⟨by rw [eq],by omega,by convert gap using 2; ring⟩
      · intro hd
        obtain ⟨eq,lin,gap⟩ := h₂ hd
        exact ⟨by rw [eq],by omega,by convert gap using 2; ring⟩
    · simp only [Center,hN,neg_mul,one_mul]
      constructor
      · intro hd
        obtain ⟨eq,lin,gap⟩ := h₁ hd
        rw [abs_sub_comm] at gap
        exact ⟨by rw [eq],by omega,by convert gap using 2; ring⟩
      · intro hd
        obtain ⟨eq,lin,gap⟩ := h₂ hd
        rw [abs_sub_comm] at gap
        exact ⟨by rw [eq],by omega,by convert gap using 2; ring⟩
