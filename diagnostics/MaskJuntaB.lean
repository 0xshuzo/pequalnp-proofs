import PEqualNP.Defs

namespace CliqueMask

/-- A plant is uniform on `P`. The mask and background carry arbitrary independent finite
weights. Each plant is wholly exposed with mass at least `h`. For a light (background,mask)
pair, at most `J` plants can be simultaneously sensitive and exposed. -/
theorem transfer {α β γ : Type*} (R : Finset α) (M : Finset β) (P : Finset γ)
    (u : α → ℝ) (v : β → ℝ) (hu : ∀ r ∈ R, 0 ≤ u r) (hv : ∀ m ∈ M, 0 ≤ v m)
    (sumU : ∑ r ∈ R, u r = 1) (sumV : ∑ m ∈ M, v m = 1)
    (A : α → γ → Prop) (hit : γ → β → Prop) (light : α → β → Prop)
    [DecidableRel A] [DecidableRel hit] [DecidableRel light]
    (h : ℝ) (J : ℕ)
    (hHit : ∀ p ∈ P, h ≤ ∑ m ∈ M, if hit p m then v m else 0)
    (hJ : ∀ r ∈ R, ∀ m ∈ M, light r m →
      (P.filter (fun p => A r p ∧ hit p m)).card ≤ J) :
    h * (∑ r ∈ R, u r * ((P.filter (A r)).card : ℝ)) ≤
      J + (P.card : ℝ) * (∑ r ∈ R, u r * ∑ m ∈ M, if light r m then 0 else v m) := by
  classical
  let B := fun r m => (P.filter (fun p => A r p ∧ hit p m)).card
  have steps (r : α) : h*((P.filter (A r)).card : ℝ) ≤ ∑ m ∈ M, v m*(B r m : ℝ) := by
    calc h*((P.filter (A r)).card : ℝ) = ∑ p ∈ P.filter (A r), h := by simp [mul_comm]
         _ ≤ ∑ p ∈ P.filter (A r), ∑ m ∈ M, if hit p m then v m else 0 :=
           Finset.sum_le_sum (fun p hp => hHit p (Finset.mem_filter.mp hp).1)
         _ = ∑ m ∈ M, v m*(B r m : ℝ) := by
           rw [Finset.sum_comm]
           apply Finset.sum_congr rfl
           intro m hm
           rw [← Finset.sum_filter]
           simp [B,Finset.filter_filter,mul_comm]
  have upper (r : α) (hr : r ∈ R) (m : β) (hm : m ∈ M) :
      v m*(B r m : ℝ) ≤ v m*J + P.card * (if light r m then 0 else v m) := by
    by_cases hl : light r m
    · simp only [if_pos hl,mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hJ r hr m hm hl) (hv m hm)
    · simp only [if_neg hl]
      have bound : (B r m : ℝ) ≤ P.card := by exact_mod_cast Finset.card_filter_le P _
      have v0 := hv m hm
      nlinarith [mul_nonneg (sub_nonneg.mpr bound) v0, mul_nonneg v0 (show (0:ℝ) ≤ J by positivity)]
  rw [Finset.mul_sum]
  calc (∑ r ∈ R, h*(u r*((P.filter (A r)).card : ℝ))) ≤
           ∑ r ∈ R, u r*(∑ m ∈ M, v m*(B r m : ℝ)) := by
           apply Finset.sum_le_sum; intro r hr
           rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (steps r) (hu r hr)
       _ ≤ ∑ r ∈ R, u r*(∑ m ∈ M, (v m*J + P.card*(if light r m then 0 else v m))) := by
           apply Finset.sum_le_sum; intro r hr
           exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (upper r hr)) (hu r hr)
       _ = _ := by
           have localSum (r : α) : (∑ m ∈ M, (v m*J + P.card*(if light r m then 0 else v m))) =
               J + P.card*(∑ m ∈ M, if light r m then 0 else v m) := by
             rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,sumV,one_mul]
           simp_rw [localSum,mul_add]
           rw [Finset.sum_add_distrib,← Finset.sum_mul,sumU,one_mul]
           congr 1
           rw [Finset.mul_sum]
           apply Finset.sum_congr rfl; intro r hr; ring

end CliqueMask


namespace CliqueJunta

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev BF (V : Type) := (V → Bool) → Bool

def Cert (f : BF V) (b : Bool) (w : ℕ) := ∀ x, f x=b → ∃ D : Finset V, D.card≤w ∧
  ∀ y, (∀ i∈D,y i=x i) → f y=b

def Decides (f : BF V) (D : Finset V) := ∀ x y, (∀ i∈D,x i=y i) → f x=f y

def cap (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => w+2^w*cap w n

def fixPins (S : Finset V) (a : S → Bool) (x : V → Bool) : V → Bool :=
  fun i => if h : i∈S then a ⟨i,h⟩ else x i

theorem meet {f : BF V} {x y : V → Bool} {A B : Finset V}
    (ha : ∀ z, (∀ i∈A,z i=x i) → f z=true)
    (hb : ∀ z, (∀ i∈B,z i=y i) → f z=false) : ∃ i∈A, i∈B := by
  classical
  by_contra! dis
  let z := fun i => if i∈A then x i else y i
  have ht := ha z (fun i hi => by simp [z,hi])
  have hf := hb z (fun i hi => by have h : i∉A := fun a => dis i a hi; simp [z,h])
  rw [ht] at hf; cases hf

theorem pinCert {f : BF V} {b : Bool} {w : ℕ} (cert : Cert f b w)
    (S : Finset V) (a : S → Bool) : Cert (fun x => f (fixPins S a x)) b w := by
  intro x hx
  obtain ⟨D,sz,ok⟩ := cert _ hx
  refine ⟨D,sz,?_⟩; intro y matchD; apply ok; intro i hi
  by_cases h : i∈S
  · simp [fixPins,h]
  · simp [fixPins,h,matchD i hi]

theorem dropCert {f : BF V} {b : ℕ} (cert : Cert f false (b+1))
    (S : Finset V) (x₀ : V → Bool) (force : ∀ z, (∀ i∈S,z i=x₀ i) → f z=true)
    (a : S → Bool) : Cert (fun x => f (fixPins S a x)) false b := by
  classical
  intro x hx
  obtain ⟨D,sz,ok⟩ := cert _ hx
  obtain ⟨i,si,di⟩ := meet force ok
  refine ⟨D.erase i,?_,?_⟩
  · rw [Finset.card_erase_of_mem di]; omega
  · intro y h; apply ok; intro j hj
    by_cases sj : j∈S
    · simp [fixPins,sj]
    · have ne : j≠i := fun eq => sj (eq.symm ▸ si)
      simp [fixPins,sj,h j (Finset.mem_erase.mpr ⟨ne,hj⟩)]

/-- Bounded certificates on both outputs give a uniform bound on total relevant variables. -/
theorem junta (w n : ℕ) (f : BF V) (yes : Cert f true w) (no : Cert f false n) :
    ∃ D : Finset V, D.card≤cap w n ∧ Decides f D := by
  classical
  induction n generalizing f with
  | zero =>
    refine ⟨∅,by simp [cap],?_⟩
    intro x y _
    by_cases bad : ∃ z, f z=false
    · obtain ⟨z,hz⟩ := bad
      obtain ⟨D,sz,ok⟩ := no z hz
      have empty : D=∅ := Finset.card_eq_zero.mp (by omega)
      have const : ∀ v, f v=false := fun v => ok v (by simp [empty])
      rw [const x,const y]
    · cases hx : f x <;> cases hy : f y <;> simp_all
  | succ n ih =>
    by_cases any : ∃ z, f z=true
    · obtain ⟨z,hz⟩ := any
      obtain ⟨S,sz,force⟩ := yes z hz
      have branches (a : S → Bool) := ih (fun x => f (fixPins S a x)) (pinCert yes S a) (dropCert no S z force a)
      choose D size dep using branches
      let U := Finset.univ.biUnion D
      refine ⟨S∪U,?_,?_⟩
      · have hu : U.card≤∑ a : S → Bool,(D a).card := Finset.card_biUnion_le
        have sm : (∑ a : S → Bool,(D a).card) ≤ (2^S.card)*cap w n := by
          calc _ ≤ ∑ _a : S → Bool, cap w n := Finset.sum_le_sum (fun a _ => size a)
               _ = _ := by simp
        have po : 2^S.card≤(2:ℕ)^w := Nat.pow_le_pow_right (by decide) sz
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add sz (hu.trans (sm.trans (Nat.mul_le_mul_right _ po))))
      · intro x y agree
        let a : S → Bool := fun i => x i
        have xx : fixPins S a x=x := by funext i; by_cases h : i∈S <;> simp [fixPins,a,h]
        have yy : fixPins S a y=y := by
          funext i; by_cases h : i∈S
          · simp [fixPins,a,h,agree i (Finset.mem_union_left _ h)]
          · simp [fixPins,h]
        have eq := dep a x y (fun i hi => agree i (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hi⟩)))
        simpa only [xx,yy] using eq
    · refine ⟨∅,by simp,?_⟩; intro x y _; cases hx : f x <;> cases hy : f y <;> simp_all

end CliqueJunta
