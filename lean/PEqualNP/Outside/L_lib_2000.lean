import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2000_aux

variable {k d : ℕ}

abbrev Cut (k : ℕ) := Fin (k+1)
abbrev Mask (k : ℕ) := Finset (Fin k)
abbrev Pin (k : ℕ) := Option (Fin k × Bool)
abbrev Coupon (d : ℕ) := Fin d × Bool

noncomputable def rank (s : Fin d → Bool) (x : Fin k) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if d ≤ x.val ∧ x.val < 3*d ∧ (∃ i : Fin d, i.val = (x.val-d)/2 ∧ s i = true)
  then (if (x.val-d) % 2 = 0 then x.val+1 else x.val-1) else x.val

noncomputable def cut (s : Fin d → Bool) (t : Cut k) : Mask k :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ : Mask k).filter (fun x => rank s x < t.val)

noncomputable def fits (u : Pin k) (X : Mask k) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  u.elim True (fun v => decide (v.1 ∈ X) = v.2)

noncomputable def valid (s : Fin d → Bool) (u : Pin k) : Finset (Cut k) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun t => fits u (cut s t))

noncomputable def prob (s : Fin d → Bool) (u : Pin k) (X : Mask k) : ℚ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (((valid s u).filter (fun t => cut s t = X)).card : ℚ) / ((valid s u).card : ℚ)

def slot (hk : 4*d ≤ k) (i : Fin d) : Cut k :=
  ⟨d+2*i.val+1,by have := i.isLt; omega⟩

theorem slot_inj (hk : 4*d ≤ k) : Function.Injective (slot hk) := by
  intro i j h
  apply Fin.ext
  have hh := congrArg Fin.val h
  simp only [slot] at hh
  omega

def slotE (hk : 4*d ≤ k) : Fin d ↪ Cut k := ⟨slot hk,slot_inj hk⟩

def paired (i : Fin d) (x : Fin k) := x.val = d+2*i.val ∨ x.val = d+2*i.val+1

theorem index_of {x : Fin k} (hx : d ≤ x.val ∧ x.val < 3*d) : ∃ i : Fin d, paired i x := by
  let i : Fin d := ⟨(x.val-d)/2,by omega⟩
  refine ⟨i,?_⟩
  unfold paired
  dsimp [i]
  omega

theorem rank_else {x : Fin k} (hx : ¬ (d ≤ x.val ∧ x.val < 3*d)) (s : Fin d → Bool) :
    rank s x = x.val := by
  unfold rank
  split
  · rename_i hh
    exact False.elim (hx ⟨hh.1,hh.2.1⟩)
  · rfl

theorem rank_pair {i : Fin d} {x : Fin k} (hx : paired i x) (s : Fin d → Bool) :
    rank s x = if s i then (if (x.val-d)%2 = 0 then x.val+1 else x.val-1) else x.val := by
  have hv := i.isLt
  unfold paired at hx
  have h1 : d ≤ x.val := by omega
  have h2 : x.val < 3*d := by omega
  have hd : (x.val-d)/2 = i.val := by omega
  have he : (∃ j : Fin d, j.val = (x.val-d)/2 ∧ s j = true) ↔ s i = true := by
    constructor
    · rintro ⟨j,hj,hs⟩
      rwa [show j = i by apply Fin.ext; omega] at hs
    · exact fun h => ⟨i,hd.symm,h⟩
  by_cases hs : s i = true <;> by_cases hm : (x.val-d)%2 = 0 <;> simp [rank,h1,h2,he,hs,hm]

theorem rank_pair_precise {i : Fin d} {x : Fin k} (hx : paired i x) (s : Fin d → Bool) :
    rank s x = if xor (decide (x.val = d+2*i.val+1)) (s i) then d+2*i.val+1 else d+2*i.val := by
  rw [rank_pair hx]
  rcases hx with h | h
  · have hm : (x.val-d)%2 = 0 := by omega
    have hne : x.val ≠ d+2*i.val+1 := by omega
    simp only [hm,ite_true]
    cases hs : s i <;> simp [h,hs]
  · have hm : (x.val-d)%2 ≠ 0 := by omega
    simp only [hm,ite_false]
    cases hs : s i <;> simp [h,hs]

theorem rank_lt (hk : 4*d ≤ k) (s : Fin d → Bool) (x : Fin k) : rank s x < k := by
  by_cases hx : d ≤ x.val ∧ x.val < 3*d
  · obtain ⟨i,hi⟩ := index_of hx
    rw [rank_pair_precise hi]
    have := i.isLt
    split <;> omega
  · exact (rank_else hx s).trans_lt x.isLt

theorem cut_mem {s : Fin d → Bool} {t : Cut k} {x : Fin k} :
    x ∈ cut s t ↔ rank s x < t.val := by simp [cut]

theorem pin_true (s : Fin d → Bool) (x : Fin k) (t : Cut k) :
    t ∈ valid s (some (x,true)) ↔ rank s x < t.val := by simp [valid,fits,cut_mem]

theorem pin_false (s : Fin d → Bool) (x : Fin k) (t : Cut k) :
    t ∈ valid s (some (x,false)) ↔ t.val ≤ rank s x := by simp [valid,fits,cut_mem]

theorem pin_none (s : Fin d → Bool) : valid (k := k) s none = Finset.univ := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ext t
  change t ∈ Finset.univ.filter (fun l => fits (none : Pin k) (cut s l)) ↔ t ∈ Finset.univ
  rw [Finset.mem_filter]
  exact ⟨And.left,fun h => ⟨h,trivial⟩⟩

theorem rank_comparison (hk : 4*d ≤ k) {i : Fin d} {x : Fin k} (hx : paired i x)
    (s t : Fin d → Bool) (l : Cut k) (he : l = slot hk i → s i = t i) :
    (rank s x < l.val ↔ rank t x < l.val) := by
  by_cases h : l = slot hk i
  · rw [rank_pair hx,rank_pair hx,he h]
  · have hn : l.val ≠ d+2*i.val+1 := fun hh => h (Fin.ext hh)
    rw [rank_pair_precise hx,rank_pair_precise hx]
    split <;> split <;> omega

theorem cut_congr (hk : 4*d ≤ k) (s t : Fin d → Bool) (l : Cut k)
    (he : ∀ i, l = slot hk i → s i = t i) : cut s l = cut t l := by
  ext x
  simp only [cut_mem]
  by_cases hx : d ≤ x.val ∧ x.val < 3*d
  · obtain ⟨i,hi⟩ := index_of hx
    exact rank_comparison hk hi s t l (he i)
  · rw [rank_else hx s,rank_else hx t]

theorem cut_slot (hk : 4*d ≤ k) (s : Fin d → Bool) (i : Fin d) :
    cut s (slot hk i) = cut (fun _ : Fin d => s i) (slot hk i) := by
  apply cut_congr hk
  intro j hj
  rw [← slot_inj hk hj]

structure Plan (hk : 4*d ≤ k) (u : Pin k) where
  which : Fin d
  changing : Bool
  base : Finset (Cut k)
  flag : Bool → Bool
  flag_changes : ∀ b, flag b = true → changing = true
  vacancy : changing = true → slot hk which ∉ base
  valid_eq : ∀ s : Fin d → Bool,
    valid s u = base ∪ (if flag (s which) then {slot hk which} else ∅)

noncomputable def makePlan (hk : 4*d ≤ k) (hd : 0 < d) (u : Pin k) : Plan hk u := by
  classical
  cases u with
  | none =>
    exact ⟨⟨0,hd⟩,false,Finset.univ,fun _ => false,by simp,by simp,by
      intro s
      simp [pin_none]⟩
  | some pin =>
    obtain ⟨x,b⟩ := pin
    by_cases hx : d ≤ x.val ∧ x.val < 3*d
    · let i : Fin d := (index_of hx).choose
      have hi : paired i x := (index_of hx).choose_spec
      let l := slot hk i
      let core := (valid (fun _ : Fin d => false) (some (x,b))).erase l
      let flag (z : Bool) := decide (l ∈ valid (fun _ : Fin d => z) (some (x,b)))
      refine ⟨i,true,core,flag,by simp,by simp [core,l],fun s => ?_⟩
      ext t
      by_cases ht : t = l
      · subst t
        have hs : cut s l = cut (fun _ : Fin d => s i) l := cut_slot hk s i
        have he : l ∈ valid s (some (x,b)) ↔ l ∈ valid (fun _ : Fin d => s i) (some (x,b)) := by
          simp only [valid,Finset.mem_filter,Finset.mem_univ,true_and,hs]
        change l ∈ valid s (some (x,b)) ↔ l ∈ core ∪ (if flag (s i) then {l} else ∅)
        rw [he]
        by_cases hg : l ∈ valid (fun _ : Fin d => s i) (some (x,b)) <;> simp [core,flag,hg]
      · have he := rank_comparison hk hi s (fun _ => false) t (fun h => (ht h).elim)
        have ha : t ∈ valid s (some (x,b)) ↔ t ∈ valid (fun _ : Fin d => false) (some (x,b)) := by
          cases b
          · simp only [pin_false,← not_lt,he]
          · simp only [pin_true,he]
        have hh : t ∉ (if flag (s i) then {l} else (∅ : Finset (Cut k))) := by split <;> simp [ht]
        change t ∈ valid s (some (x,b)) ↔ t ∈ core ∪ (if flag (s i) then {l} else ∅)
        simpa only [Finset.mem_union,hh,or_false,core,Finset.mem_erase,ht,ne_eq,not_false_eq_true,true_and] using ha
    · refine ⟨⟨0,hd⟩,false,valid (fun _ : Fin d => false) (some (x,b)),fun _ => false,
        by simp,by simp,fun s => ?_⟩
      ext t
      cases b <;> simp [pin_true,pin_false,rank_else hx]

def indexCuts (hk : 4*d ≤ k) := Finset.univ.image (slot hk)

def stableCuts {hk : 4*d ≤ k} {u : Pin k} (a : Plan hk u) :=
  a.base \ indexCuts hk

def movable {hk : 4*d ≤ k} {u : Pin k} (a : Plan hk u) :=
  Finset.univ.filter (fun i => slot hk i ∈ a.base)

noncomputable def active {hk : 4*d ≤ k} {u : Pin k} (a : Plan hk u) (s : Fin d → Bool) :=
  movable a ∪ (if a.flag (s a.which) then {a.which} else ∅)

theorem mem_active {hk : 4*d ≤ k} {u : Pin k} (a : Plan hk u) (s : Fin d → Bool) (i : Fin d) :
    i ∈ active a s ↔ i ∈ movable a ∨ (i = a.which ∧ a.flag (s a.which) = true) := by
  cases hh : a.flag (s a.which) <;> simp [active,hh,or_comm]

theorem not_index {hk : 4*d ≤ k} {t : Cut k} :
    t ∉ indexCuts hk ↔ ∀ i, t ≠ slot hk i := by
  simp [indexCuts,eq_comm]

theorem nonvar_in_base {hk : 4*d ≤ k} {u : Pin k} (a : Plan hk u) {s : Fin d → Bool} {t : Cut k}
    (hh : t ∈ valid s u) (ht : t ∉ indexCuts hk) : t ∈ stableCuts a := by
  rw [a.valid_eq] at hh
  have h' : t ∉ (if a.flag (s a.which) then {slot hk a.which} else (∅ : Finset (Cut k))) := by
    split <;> simp [(not_index.mp ht) a.which]
  exact Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hh).resolve_right h',ht⟩

theorem stable_pos {hk : 4*d ≤ k} {u : Pin k} (a : Plan hk u) : 0 < (stableCuts a).card := by
  apply Finset.card_pos.mpr
  let s : Fin d → Bool := fun _ => false
  have h0 : (0 : Cut k) ∉ indexCuts hk := not_index.mpr (by
    intro i h
    have hi := congrArg Fin.val h
    simp [slot] at hi)
  cases u with
  | none => exact ⟨0,nonvar_in_base a (s := s) (by simp [pin_none]) h0⟩
  | some p =>
    obtain ⟨x,b⟩ := p
    cases b
    · exact ⟨0,nonvar_in_base a (s := s) ((pin_false s x 0).mpr (by simp)) h0⟩
    · let z : Cut k := ⟨k,by omega⟩
      have hz : z ∉ indexCuts hk := not_index.mpr (by
        intro i he
        have hh := congrArg Fin.val he
        have := i.isLt
        dsimp [z,slot] at hh
        omega)
      exact ⟨z,nonvar_in_base a ((pin_true s x z).mpr (rank_lt hk s x)) hz⟩

theorem stable_large {hk : 4*d ≤ k} {u : Pin k} (a : Plan hk u)
    (s : Fin d → Bool) (i : Fin d) (hi : slot hk i ∈ valid s u) :
    d ≤ (stableCuts a).card := by
  let lo (j : Fin d) : Cut k := ⟨j.val,by have := j.isLt; omega⟩
  let hi' (j : Fin d) : Cut k := ⟨k-d+j.val,by have := j.isLt; omega⟩
  have lo_not (j : Fin d) : lo j ∉ indexCuts hk := not_index.mpr (by
    intro v h; have hh := congrArg Fin.val h; have := j.isLt; dsimp [lo,slot] at hh; omega)
  have hi_not (j : Fin d) : hi' j ∉ indexCuts hk := not_index.mpr (by
    intro v h; have hh := congrArg Fin.val h; have := v.isLt; dsimp [hi',slot] at hh; omega)
  have count (g : Fin d → Cut k) (he : Function.Injective g) (hg : ∀ j, g j ∈ stableCuts a) :
      d ≤ (stableCuts a).card := by
    have hS : Finset.univ.image g ⊆ stableCuts a := by
      intro t ht; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht; exact hg j
    have := Finset.card_le_card hS
    simpa [Finset.card_image_of_injective _ he] using this
  have hlo : Function.Injective lo := fun _ _ he => Fin.ext (congrArg (fun t : Cut k => t.val) he)
  have hhi : Function.Injective hi' := by
    intro j v he
    apply Fin.ext
    have hh := congrArg Fin.val he
    dsimp [hi'] at hh
    omega
  cases u with
  | none => exact count lo hlo (fun j => nonvar_in_base a (s := s) (by simp [pin_none]) (lo_not j))
  | some p =>
    obtain ⟨x,b⟩ := p
    cases b
    · have hr := (pin_false s x _).mp hi
      apply count lo hlo
      intro j
      apply nonvar_in_base a ((pin_false s x _).mpr ?_) (lo_not j)
      have := j.isLt
      dsimp [lo,slot] at hr ⊢
      omega
    · have hr := (pin_true s x _).mp hi
      apply count hi' hhi
      intro j
      apply nonvar_in_base a ((pin_true s x _).mpr ?_) (hi_not j)
      have := i.isLt
      dsimp [hi',slot] at hr ⊢
      omega

section Sampler

variable {hk : 4*d ≤ k} {u : Pin k} (a : Plan hk u)

theorem mem_image_slot (M : Finset (Fin d)) (i : Fin d) :
    slot hk i ∈ M.image (slot hk) ↔ i ∈ M := by
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
    exact (slot_inj hk he) ▸ hj
  · exact fun hi => Finset.mem_image.mpr ⟨i,hi,rfl⟩

theorem valid_split (s : Fin d → Bool) :
    valid s u = stableCuts a ∪ (active a s).image (slot hk) := by
  ext t
  by_cases ht : t ∈ indexCuts hk
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    rw [a.valid_eq,Finset.mem_union,Finset.mem_union,mem_image_slot,mem_active]
    have hn : slot hk i ∉ stableCuts a := by
      intro h
      exact (Finset.mem_sdiff.mp h).2 ht
    by_cases hf : a.flag (s a.which) = true
    · simp [hf,hn,movable,(slot_inj hk).eq_iff]
    · have hff := Bool.eq_false_of_not_eq_true hf
      simp [hff,hn,movable]
  · have hn : t ∉ (active a s).image (slot hk) :=
      fun h => ht (Finset.image_subset_image (Finset.subset_univ _) h)
    have h' : t ∉ (if a.flag (s a.which) then {slot hk a.which} else (∅ : Finset (Cut k))) := by
      split <;> simp [(not_index.mp ht) a.which]
    simp [a.valid_eq,stableCuts,ht,hn,h']

theorem image_disjoint (s : Fin d → Bool) :
    Disjoint (stableCuts a) ((active a s).image (slot hk)) := by
  apply Finset.disjoint_left.mpr
  intro t hl hr
  exact (Finset.mem_sdiff.mp hl).2 (Finset.image_subset_image (Finset.subset_univ _) hr)

theorem card_valid (s : Fin d → Bool) :
    (valid s u).card = (stableCuts a).card + (active a s).card := by
  rw [valid_split a s,Finset.card_union_of_disjoint (image_disjoint a s),
    Finset.card_image_of_injective _ (slot_inj hk)]

theorem count_flag (s : Fin d → Bool) :
    (valid s u).card = a.base.card + (a.flag (s a.which)).toNat := by
  rw [a.valid_eq]
  cases h : a.flag (s a.which)
  · simp [h]
  · simp [h,Finset.union_singleton,Finset.card_insert_of_notMem (a.vacancy (a.flag_changes _ h))]

theorem base_card_pos : 0 < a.base.card :=
  (stable_pos a).trans_le (Finset.card_le_card Finset.sdiff_subset)

abbrev onFirst (c : Coupon d) :=
  c.1 ∈ movable a ∨ (c.1 = a.which ∧ a.flag c.2 = true)

abbrev onExtra (c : Coupon d) :=
  a.changing = true ∧ c.1 = a.which ∧ a.flag c.2 = false

def normN : ℕ := a.base.card + a.changing.toNat

def beta : ℚ := (d : ℚ) / (normN a : ℚ)

def delta : ℚ := (d : ℚ)^2 / ((a.base.card : ℚ) * (normN a : ℚ))

noncomputable def wtFirst (c : Coupon d) : ℚ :=
  if onFirst a c then beta a else 0

noncomputable def wtExtra (c t : Coupon d) : ℚ :=
  if onExtra a c ∧ t.1 ∈ movable a then delta a else 0

theorem activated (c : Coupon d) (h : onFirst a c) : d ≤ a.base.card := by
  have hs : slot hk c.1 ∈ valid (fun _ : Fin d => c.2) u := by
    rw [a.valid_eq,Finset.mem_union]
    rcases h with hm | ⟨hi,hf⟩
    · exact Or.inl ((Finset.mem_filter.mp hm).2)
    · exact Or.inr (by simp [hi,hf])
  exact (stable_large a (fun _ => c.2) c.1 hs).trans (Finset.card_le_card Finset.sdiff_subset)

theorem no_simultaneous (c : Coupon d) (h : onExtra a c) : ¬ onFirst a c := by
  obtain ⟨hc,hj,hbit⟩ := h
  rintro (hm | ⟨_,hs⟩)
  · exact a.vacancy hc (hj ▸ (Finset.mem_filter.mp hm).2)
  · exact Bool.false_ne_true (hbit.symm.trans hs)

theorem weights_budget (c t : Coupon d) :
    0 ≤ wtFirst a c ∧ 0 ≤ wtExtra a c t ∧ wtFirst a c + wtExtra a c t ≤ 1 := by
  classical
  have hn : 0 < normN a := by have := base_card_pos a; unfold normN; omega
  have h0 : (0 : ℚ) < a.base.card := by exact_mod_cast base_card_pos a
  have h1 : (0 : ℚ) < normN a := by exact_mod_cast hn
  have bb : 0 ≤ beta a := by unfold beta; positivity
  have dd : 0 ≤ delta a := by unfold delta; positivity
  have root : (a.base.card : ℚ) ≤ normN a := by exact_mod_cast Nat.le_add_right _ _
  by_cases hf : onFirst a c
  · have h : (d : ℚ) ≤ a.base.card := by exact_mod_cast activated a c hf
    have hh : ¬ (onExtra a c ∧ t.1 ∈ movable a) := fun h' => no_simultaneous a c h'.1 hf
    have hbound : beta a ≤ 1 := (div_le_iff₀ h1).mpr (by simpa using h.trans root)
    simp [wtFirst,wtExtra,hf,hh,bb,hbound]
  · by_cases hh : onExtra a c ∧ t.1 ∈ movable a
    · have hd' : (d : ℚ) ≤ a.base.card := by
        exact_mod_cast activated a t (Or.inl hh.2)
      have hbound : delta a ≤ 1 := by
        apply (div_le_iff₀ (mul_pos h0 h1)).mpr
        simpa [pow_two] using mul_le_mul hd' (hd'.trans root) (by positivity) h0.le
      have hv : wtExtra a c t = delta a := by unfold wtExtra; rw [if_pos hh]
      rw [hv]
      simp [wtFirst,hf,dd,hbound]
    · simp [wtFirst,wtExtra,hf,hh]

noncomputable def unit {A : Type} (x y : A) : ℚ :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  if x = y then 1 else 0

theorem unit_nonneg {A : Type} (x y : A) : 0 ≤ unit x y := by
  unfold unit
  split <;> norm_num

theorem unit_sum {A : Type} [Fintype A] (x : A) :
    ∑ y : A, unit x y = 1 := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  simp [unit]

noncomputable def steady (X : Mask k) : ℚ :=
  (∑ t ∈ stableCuts a, unit (cut (fun _ : Fin d => false) t) X) / ((stableCuts a).card : ℚ)

theorem steady_nonneg (X : Mask k) : 0 ≤ steady a X := by
  exact div_nonneg (Finset.sum_nonneg fun _ _ => unit_nonneg _ _) (by positivity)

theorem steady_sum : ∑ X : Mask k, steady a X = 1 := by
  have hp : ((stableCuts a).card : ℚ) ≠ 0 := by exact_mod_cast (stable_pos a).ne'
  simp only [steady,← Finset.sum_div]
  rw [Finset.sum_comm]
  simp [unit_sum,hp]

noncomputable def kernel (c t : Coupon d) (X : Mask k) : ℚ :=
  wtFirst a c * unit (cut (fun _ : Fin d => c.2) (slot hk c.1)) X +
    wtExtra a c t * unit (cut (fun _ : Fin d => t.2) (slot hk t.1)) X +
    (1-wtFirst a c-wtExtra a c t) * steady a X

theorem kernel_ok (c t : Coupon d) :
    (∀ X, 0 ≤ kernel a c t X) ∧ ∑ X : Mask k, kernel a c t X = 1 := by
  obtain ⟨hc,ht,hb⟩ := weights_budget a c t
  refine ⟨fun X => ?_,?_⟩
  · exact add_nonneg (add_nonneg (mul_nonneg hc (unit_nonneg _ _)) (mul_nonneg ht (unit_nonneg _ _)))
      (mul_nonneg (by linarith) (steady_nonneg a X))
  · dsimp only [kernel]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
    simp only [← Finset.mul_sum,unit_sum,mul_one,steady_sum]
    ring

def cp (s : Fin d → Bool) (i : Fin d) : Coupon d := (i,s i)

abbrev short (s : Fin d → Bool) :=
  a.changing = true ∧ a.flag (s a.which) = false

theorem first_is_active (s : Fin d → Bool) (i : Fin d) :
    onFirst a (cp s i) ↔ i ∈ active a s := by
  rw [mem_active]
  change (i ∈ movable a ∨ i = a.which ∧ a.flag (s i) = true) ↔ _
  by_cases h : i = a.which <;> simp [h]

theorem sum_first (s : Fin d → Bool) (f : Fin d → ℚ) :
    (∑ t : Fin d × Fin d, wtFirst a (cp s t.1) * f t.1) =
      (d : ℚ)*beta a * ∑ i ∈ active a s, f i := by
  classical
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  have he : Finset.univ.filter (fun i : Fin d => i ∈ active a s) = active a s := by ext i; simp
  rw [← he,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_const,Fintype.card_fin,nsmul_eq_mul,wtFirst,first_is_active]
  by_cases hi : i ∈ active a s <;> simp [hi,mul_assoc]

theorem sum_extra (s : Fin d → Bool) (f : Fin d → ℚ) :
    (∑ t : Fin d × Fin d, wtExtra a (cp s t.1) (cp s t.2) * f t.2) =
      if short a s then delta a * ∑ i ∈ movable a, f i else 0 := by
  classical
  rw [Fintype.sum_prod_type]
  by_cases h : short a s
  · have hg (i : Fin d) :
        (∑ j : Fin d, wtExtra a (cp s i) (cp s j) * f j) =
          if i = a.which then delta a * ∑ j ∈ movable a, f j else 0 := by
      by_cases hi : i = a.which
      · subst i
        rw [if_pos rfl,Finset.mul_sum]
        have he : Finset.univ.filter (fun i : Fin d => i ∈ movable a) = movable a := by ext i; simp
        rw [← he,Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j ∈ movable a <;> simp [wtExtra,cp,h.1,h.2,hj]
      · simp [wtExtra,onExtra,cp,hi]
    simp only [hg,Finset.sum_ite_eq',Finset.mem_univ,ite_true,if_pos h]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i _
    have hn : ¬ onExtra a (cp s i) := by
      rintro ⟨hc,hi,ht⟩
      change i = a.which at hi
      subst i
      exact h ⟨hc,ht⟩
    simp [wtExtra,hn]

theorem factor (s : Fin d → Bool) (f : Fin d → ℚ) :
    (∑ t : Fin d × Fin d, (wtFirst a (cp s t.1) * f t.1 +
        wtExtra a (cp s t.1) (cp s t.2) * f t.2)) =
      ((d : ℚ)^2 / ((valid s u).card : ℚ)) * ∑ i ∈ active a s, f i := by
  classical
  have hp : (a.base.card : ℚ) ≠ 0 := by exact_mod_cast (base_card_pos a).ne'
  have hn : (normN a : ℚ) ≠ 0 := by
    have hv : 0 < normN a := by have := base_card_pos a; unfold normN; omega
    exact_mod_cast hv.ne'
  rw [Finset.sum_add_distrib,sum_first a s f,sum_extra a s f]
  by_cases ht : short a s
  · have hv : (valid s u).card = a.base.card := by rw [count_flag a s]; simp [ht.2]
    have ha : active a s = movable a := by simp [active,ht.2]
    have hN : (normN a : ℚ) = (a.base.card : ℚ) + 1 := by simp [normN,ht.1]
    rw [if_pos ht,ha,hv,← add_mul]
    congr 1
    unfold beta delta
    rw [hN]
    have h1 : (a.base.card : ℚ) + 1 ≠ 0 := by rw [← hN]; exact hn
    field_simp
    <;> ring
  · have hv : (valid s u).card = normN a := by
      rw [count_flag a s]
      cases h : a.changing <;> cases hf : a.flag (s a.which)
      · simp [h,hf,normN]
      · cases (a.flag_changes _ hf).symm.trans h
      · exact (ht ⟨h,hf⟩).elim
      · simp [h,hf,normN]
    rw [if_neg ht,add_zero,hv]
    congr 1
    unfold beta
    ring

theorem unit_valid_split (s : Fin d → Bool) (X : Mask k) :
      letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (((valid s u).filter (fun t => cut s t = X)).card : ℚ) =
      ((stableCuts a).card : ℚ) * steady a X + ∑ i ∈ active a s, unit (cut s (slot hk i)) X := by
  classical
  letI : DecidablePred (fun t : Cut k => cut s t = X) := Classical.decPred _
  rw [Finset.natCast_card_filter,valid_split a s]
  change (∑ t ∈ stableCuts a ∪ (active a s).image (slot hk), unit (cut s t) X) = _
  rw [Finset.sum_union (image_disjoint a s),Finset.sum_image (slot_inj hk).injOn]
  change (∑ t ∈ stableCuts a, unit (cut s t) X) + _ = _
  congr 1
  unfold steady
  rw [mul_div_cancel₀]
  · apply Finset.sum_congr rfl
    intro t ht
    have h := (Finset.mem_sdiff.mp ht).2
    rw [cut_congr hk s (fun _ => false) t (fun i hi => ((not_index.mp h) i hi).elim)]
  · exact_mod_cast (stable_pos a).ne'

theorem kernel_eq (s : Fin d → Bool) (X : Mask k) :
    (d : ℚ)^2 * prob s u X =
      ∑ t : Fin d × Fin d, kernel a (cp s t.1) (cp s t.2) X := by
  classical
  let f (i : Fin d) := unit (cut s (slot hk i)) X
  let D : ℚ := (valid s u).card
  let A : ℚ := (active a s).card
  let S : ℚ := (stableCuts a).card
  let y := steady a X
  let t0 := (d : ℚ)^2/D
  have hD : D = S+A := by dsimp [D,S,A]; exact_mod_cast card_valid a s
  have h0 : D ≠ 0 := by
    have hp : (0 : ℚ) < S := by dsimp [S]; exact_mod_cast stable_pos a
    have ha : (0 : ℚ) ≤ A := by dsimp [A]; positivity
    linarith
  have hcount :
      (∑ t : Fin d × Fin d, (wtFirst a (cp s t.1) + wtExtra a (cp s t.1) (cp s t.2))) = t0*A := by
    simpa [t0,A,D] using factor a s (fun _ => (1 : ℚ))
  have hparts (i j : Fin d) :
      kernel a (cp s i) (cp s j) X = (wtFirst a (cp s i)*f i + wtExtra a (cp s i) (cp s j)*f j) +
        y - (wtFirst a (cp s i) + wtExtra a (cp s i) (cp s j))*y := by
    dsimp only [kernel,cp,f,y]
    rw [← cut_slot hk s i,← cut_slot hk s j]
    ring
  have hc :
      (∑ t : Fin d × Fin d, kernel a (cp s t.1) (cp s t.2) X) =
        t0*(∑ i ∈ active a s, f i) + (d : ℚ)^2*y - (t0*A)*y := by
    simp_rw [hparts]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,factor a s f,← Finset.sum_mul,hcount]
    simp [t0,D,Fintype.card_prod,pow_two,mul_comm,nsmul_eq_mul]
  have he : (d : ℚ)^2 = t0 * D := by dsimp [t0]; field_simp
  rw [hc,prob,unit_valid_split a s]
  change (d : ℚ)^2 * ((S*y+(∑ i ∈ active a s, f i))/D) = _
  calc
    _ = t0*(S*y+∑ i ∈ active a s, f i) := by dsimp [t0]; ring
    _ = _ := by rw [he,hD]; ring

end Sampler

noncomputable def rankFin (hk : 4*d ≤ k) (s : Fin d → Bool) (x : Fin k) : Fin k :=
  ⟨rank s x,rank_lt hk s x⟩

theorem rank_inv (hk : 4*d ≤ k) (s : Fin d → Bool) : Function.Involutive (rankFin hk s) := by
  intro x
  by_cases hx : d ≤ x.val ∧ x.val < 3*d
  · obtain ⟨i,hi⟩ := index_of hx
    cases hS : s i with
    | false =>
      have he : rankFin hk s x = x := by
        apply Fin.ext
        change rank s x = x.val
        rw [rank_pair hi s]
        simp [hS]
      rw [he,he]
    | true =>
      rcases hi with h | h
      · have h' : (rankFin hk s x).val = d+2*i.val+1 := by
          change rank s x = _
          rw [rank_pair_precise (Or.inl h)]
          simp [h,hS]
        apply Fin.ext
        change rank s (rankFin hk s x) = x.val
        rw [rank_pair_precise (Or.inr h'),h',h]
        simp [hS]
      · have h' : (rankFin hk s x).val = d+2*i.val := by
          change rank s x = _
          rw [rank_pair_precise (Or.inr h)]
          simp [h,hS]
        apply Fin.ext
        change rank s (rankFin hk s x) = x.val
        rw [rank_pair_precise (Or.inl h'),h',h]
        simp [hS]
  · have he : rankFin hk s x = x := Fin.ext (rank_else hx s)
    rw [he,he]

theorem cut_size (hk : 4*d ≤ k) (s : Fin d → Bool) (l : Cut k) :
    (cut s l).card = l.val := by
  let e : ↥(cut s l) ≃ Fin l.val :=
    ⟨fun x => ⟨rank s x.val,cut_mem.mp x.property⟩,
      fun i => by
        let j : Fin k := ⟨i.val,by have := i.isLt; have := l.isLt; omega⟩
        refine ⟨rankFin hk s j,cut_mem.mpr ?_⟩
        change (rankFin hk s (rankFin hk s j)).val < l.val
        rw [rank_inv hk s j]
        exact i.isLt,
      by intro x; exact Subtype.ext (rank_inv hk s x.val),
      by
        intro i
        let j : Fin k := ⟨i.val,by have := i.isLt; have := l.isLt; omega⟩
        apply Fin.ext
        change (rankFin hk s (rankFin hk s j)).val = i.val
        rw [rank_inv hk s j]⟩
  simpa using Fintype.card_congr e

theorem count_true_pin (hk : 4*d ≤ k) (s : Fin d → Bool) (x : Fin k) :
    (valid s (some (x,true))).card = k-rank s x := by
  let l : Cut k := ⟨rank s x, (rank_lt hk s x).trans (by omega)⟩
  have he : valid s (some (x,true)) = Finset.Ioi l := by
    ext t
    rw [pin_true,Finset.mem_Ioi]
    rfl
  rw [he,Fin.card_Ioi]
  rfl

def cube (p r : Fin d) (a b : Bool) (i : Fin d) : Bool :=
  if i = p then a else if i = r then b else false

def two (u : Pin k) : Prop :=
  ∃ w : Coupon d → Coupon d → Mask k → ℚ,
    (∀ c t, (∀ X, 0 ≤ w c t X) ∧ ∑ X : Mask k, w c t X = 1) ∧
    ∀ s X, (d : ℚ)^2 * prob s u X = ∑ t : Fin d × Fin d, w (cp s t.1) (cp s t.2) X

def one (u : Pin k) : Prop :=
  ∃ w : Coupon d → Mask k → ℚ,
    (∀ c, (∀ X, 0 ≤ w c X) ∧ ∑ X : Mask k, w c X = 1) ∧
    ∀ s X, (d : ℚ) * prob s u X = ∑ i : Fin d, w (cp s i) X

theorem one_fails (hk : 4*d ≤ k) (hd : 2 ≤ d) : ∃ u : Pin k, ¬ one (d := d) u := by
  classical
  let p : Fin d := ⟨0,by omega⟩
  let r : Fin d := ⟨1,by omega⟩
  have hpr : p ≠ r := fun e => by have := congrArg Fin.val e; simp [p,r] at this
  let x : Fin k := ⟨d,by omega⟩
  let y : Fin k := ⟨d+2,by omega⟩
  let s := cube p r
  let l := slot hk r
  let Z := cut (s false false) l
  let u : Pin k := some (x,true)
  have hslot : l.val = d+3 := by simp [l,slot,r]
  have hx (a b : Bool) : rank (s a b) x = d+a.toNat := by
    rw [rank_pair_precise (i := p) (Or.inl (by simp [x,p]))]
    cases a <;> simp [s,cube,p,x]
  have hy (a b : Bool) : rank (s a b) y = d+2+b.toNat := by
    rw [rank_pair_precise (i := r) (Or.inl (by simp [y,r]))]
    cases b <;> simp [s,cube,Ne.symm hpr,r,y]
  have evalProb (a b : Bool) :
      prob (s a b) u Z = if b then 0 else 1/((k-(d+a.toNat) : ℕ) : ℚ) := by
    have uni (c : Cut k) (h : cut (s a b) c = Z) : c = l := by
      apply Fin.ext
      have h' := congrArg Finset.card h
      change (cut (s a b) c).card = (cut (s false false) l).card at h'
      rwa [cut_size hk,cut_size hk] at h'
    cases b
    · have hz : cut (s a false) l = Z := by
        apply cut_congr hk
        intro i hi
        have he : i = r := (slot_inj hk hi).symm
        subst i
        simp [s,cube,Ne.symm hpr]
      have hm : l ∈ valid (s a false) u := by
        change l ∈ valid (s a false) (some (x,true))
        rw [pin_true,hx,hslot]
        have h := Bool.toNat_le a
        omega
      have he : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
          (valid (s a false) u).filter (fun c => cut (s a false) c = Z) = {l} := by
        letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
        ext c
        rw [Finset.mem_filter,Finset.mem_singleton]
        exact ⟨fun h => uni c h.2,fun h => h.symm ▸ ⟨hm,hz⟩⟩
      have hcard := count_true_pin hk (s a false) x
      change (valid (s a false) u).card = _ at hcard
      rw [prob,he,hcard,hx]
      simp
    · have hz : cut (s a true) l ≠ Z := by
        intro he
        have h : y ∈ Z := by
          change y ∈ cut (s false false) l
          rw [cut_mem,hy,hslot]
          simp
        rw [← he,cut_mem,hy,hslot] at h
        simp at h
      have he : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
          (valid (s a true) u).filter (fun c => cut (s a true) c = Z) = ∅ := by
        letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro c hc
        have hh := (Finset.mem_filter.mp hc).2
        exact hz ((uni c hh) ▸ hh)
      rw [prob,he]
      simp
  refine ⟨u,?_⟩
  rintro ⟨w,_,hW⟩
  have hs :
      (∑ i, w (cp (s false false) i) Z) + (∑ i, w (cp (s true true) i) Z) =
      (∑ i, w (cp (s true false) i) Z) + (∑ i, w (cp (s false true) i) Z) := by
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hp : i = p <;> by_cases hr : i = r <;> simp [s,cube,cp,hp,hr,Ne.symm hpr,add_comm]
  rw [← hW,← hW,← hW,← hW,evalProb,evalProb,evalProb,evalProb] at hs
  simp at hs
  omega

theorem result (k d : ℕ) (hd : 2 ≤ d) (hk : 4*d ≤ k) :
    (∀ u : Pin k, two (d := d) u) ∧ ∃ u : Pin k, ¬ one (d := d) u := by
  refine ⟨fun u => ?_,one_fails hk hd⟩
  let a := makePlan hk (show 0 < d by omega) u
  exact ⟨kernel a,kernel_ok a,kernel_eq a⟩

end PEqualNP.Outside.L_lib_2000_aux

theorem PEqualNP.Outside.L_lib_2000 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k d : Nat, 2 ≤ d → 4*d ≤ k →
let V := Fin k
  let I := Fin d
  let A := Finset V
  let Cut := Fin (k+1)
  let rank := fun (s : I → Bool) (x : V) =>
  if d ≤ x.val ∧ x.val < 3*d ∧ (∃ i : I, i.val = (x.val-d)/2 ∧ s i = true)
  then (if (x.val-d) % 2 = 0 then x.val+1 else x.val-1) else x.val
  let pref := fun s (l : Cut) => (Finset.univ : A).filter (fun x => rank s x < l.val)
  let Pin := Option (V × Bool)
  let fits := fun (u : Pin) (X : A) => u.elim True (fun v => decide (v.1 ∈ X) = v.2)
  let valid := fun h u => (Finset.univ : Finset Cut).filter (fun l => fits u (pref h l))
  let P := fun h u (X : A) =>
  (((valid h u).filter (fun l => pref h l = X)).card : ℚ) / ((valid h u).card : ℚ)
  let C := I × Bool
  let law := fun (w : C → C → A → ℚ) => ∀ c t, (∀ X, 0 ≤ w c t X) ∧ Finset.univ.sum (w c t) = 1
  let two := fun u : Pin => ∃ w, law w ∧ ∀ s X,
  (d : ℚ)^2 * P s u X = (Finset.univ : Finset (I × I)).sum
    (fun t => w (t.1,s t.1) (t.2,s t.2) X)
  let one := fun u : Pin => ∃ w : C → A → ℚ,
  (∀ c, (∀ X, 0 ≤ w c X) ∧ Finset.univ.sum (w c) = 1) ∧ ∀ s X,
  (d : ℚ) * P s u X = (Finset.univ : Finset I).sum (fun i => w (i,s i) X)
  (∀ u, two u) ∧ ∃ u, ¬ one u := by
  intro k d hd hk
  exact PEqualNP.Outside.L_lib_2000_aux.result k d hd hk
