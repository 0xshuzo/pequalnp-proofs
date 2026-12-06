import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1866_aux

abbrev Mask (p : ℕ) := Finset (Fin p)
abbrev Edge (p : ℕ) := Fin p × Fin p

def active {p : ℕ} (B : Finset (Edge p)) (X : Mask p) : ℕ :=
  B.prod (fun a => if (a.1 ∈ X ↔ a.2 ∈ X) then 4 else 2)

def base {p : ℕ} (M B : Finset (Edge p)) (X : Mask p) : ℕ :=
  3^(M.card-B.card) * active B X

lemma base_pos {p : ℕ} (M B : Finset (Edge p)) (X : Mask p) : 0 < base M B X := by
  unfold base active
  apply Nat.mul_pos (by positivity)
  apply Finset.prod_pos
  intro a _
  split <;> decide

def tog {p : ℕ} (U X : Mask p) : Mask p := (X \ U) ∪ (U \ X)

lemma tog_mem {p : ℕ} (U X : Mask p) (i : Fin p) :
    i ∈ tog U X ↔ (i ∈ X ↔ i ∉ U) := by
  unfold tog
  simp only [Finset.mem_union,Finset.mem_sdiff]
  tauto

lemma tog_twice {p : ℕ} (U X : Mask p) : tog U (tog U X) = X := by
  ext i
  rw [tog_mem,tog_mem]
  by_cases hi : i ∈ U <;> simp [hi]

structure Pin {p : ℕ} (I O : Mask p) (X : Mask p) : Prop where
  inc : I ⊆ X
  exc : Disjoint O X

def fiber {p : ℕ} (I O : Mask p) : Finset (Mask p) :=
  Finset.univ.filter (fun X => I ⊆ X ∧ Disjoint O X)

lemma mem_fiber {p : ℕ} {I O X : Mask p} :
    X ∈ fiber I O ↔ I ⊆ X ∧ Disjoint O X := by simp [fiber]

def dev {p : ℕ} (X Y : Mask p) : Mask p := tog X Y

lemma mem_dev {p : ℕ} {X Y : Mask p} {i : Fin p} :
    i ∈ dev X Y ↔ (i ∈ Y ↔ i ∉ X) := tog_mem X Y i

def Pair (p : ℕ) := Mask p × Mask p

def sameAt {p : ℕ} (X : Mask p) (a : Edge p) : Prop := a.1 ∈ X ↔ a.2 ∈ X

def heads {p : ℕ} (B : Finset (Edge p)) (U : Mask p) : Finset (Edge p) :=
  B.filter (fun a => a.1 ∈ U ∧ a.2 ∈ U)

def connect {p : ℕ} (B : Finset (Edge p)) (U : Mask p) (i j : Fin p) : Prop :=
  ∀ X ⊆ U, i ∈ X → j ∉ X → ∃ a ∈ heads B U, ¬ (a.1 ∈ X ↔ a.2 ∈ X)

def allSame {p : ℕ} (B : Finset (Edge p)) (U X : Mask p) : Prop :=
  ∀ a ∈ heads B U, sameAt X a

lemma top_split {p : ℕ} (B : Finset (Edge p)) (U X : Mask p) (i j : Fin p)
    (hui : i ∈ U) (huj : j ∈ U) (h : connect B U i j) (hS : allSame B U X) :
    i ∈ X → j ∈ X := by
  intro hi
  by_contra hj
  obtain ⟨a,ha,hneq⟩ := h (U ∩ X) Finset.inter_subset_left
    (Finset.mem_inter.mpr ⟨hui,hi⟩) (fun hz => hj (Finset.mem_inter.mp hz).2)
  have hm := (Finset.mem_filter.mp ha).2
  exact hneq (by simpa only [Finset.mem_inter,hm.1,hm.2,true_and,sameAt] using hS a ha)

def Closed {p : ℕ} (B : Finset (Edge p)) (D U : Mask p) : Prop :=
  U ⊆ D ∧ ∀ a ∈ B, a.1 ∈ D → a.2 ∈ D → (a.1 ∈ U ↔ a.2 ∈ U)

noncomputable def component {p : ℕ} (B : Finset (Edge p)) (D : Mask p) (j : Fin p) : Mask p := by
  classical
  exact Finset.univ.filter (fun x => ∀ U, Closed B D U → j ∈ U → x ∈ U)

lemma mem_component {p : ℕ} {B : Finset (Edge p)} {D : Mask p} {j v : Fin p} :
    v ∈ component B D j ↔ ∀ U, Closed B D U → j ∈ U → v ∈ U := by
  simp [component]

lemma component_mem {p : ℕ} {B : Finset (Edge p)} {D : Mask p} {j : Fin p} :
      j ∈ component B D j := mem_component.mpr (fun _ _ h => h)

  lemma closed_self {p : ℕ} (B : Finset (Edge p)) (D : Mask p) : Closed B D D :=
  ⟨fun _ h => h,fun a _ h k => ⟨fun _ => k,fun _ => h⟩⟩

lemma component_closed {p : ℕ} {B : Finset (Edge p)} {D : Mask p} {j : Fin p}
    (hj : j ∈ D) : Closed B D (component B D j) := by
  refine ⟨fun x hx => mem_component.mp hx _ (closed_self _ _) hj,?_⟩
  intro a ha h₁ h₂
  rw [mem_component,mem_component]
  constructor
  · intro h U hU hjU
    exact (hU.2 a ha h₁ h₂).mp (h U hU hjU)
  · intro h U hU hjU
    exact (hU.2 a ha h₁ h₂).mpr (h U hU hjU)

lemma closed_comp {p : ℕ} {B : Finset (Edge p)} {D U : Mask p} (h : Closed B D U) :
    Closed B D (D \ U) := by
  refine ⟨Finset.sdiff_subset,?_⟩
  intro e he h₁ h₂
  simp only [Finset.mem_sdiff,h₁,h₂,true_and]
  exact not_congr (h.2 e he h₁ h₂)

lemma dev_tog {p : ℕ} (U X Y : Mask p) : dev (tog U X) (tog U Y) = dev X Y := by
  ext i
  simp only [mem_dev,tog_mem]
  by_cases h : i ∈ U <;> by_cases h' : i ∈ X <;> by_cases h'' : i ∈ Y <;> simp [h,h',h'']

noncomputable def changePair {p : ℕ} (B : Finset (Edge p)) (j : Fin p) (X : Mask p × Mask p) :
    Mask p × Mask p :=
  let U := component B (dev X.1 X.2) j
  (tog U X.1,tog U X.2)

lemma change_twice {p : ℕ} (B : Finset (Edge p)) (j : Fin p) (x : Mask p × Mask p) :
    changePair B j (changePair B j x) = x := by
  rcases x with ⟨X,Y⟩
  simp [changePair,dev_tog,tog_twice]

def ew {p : ℕ} (X : Mask p) (a : Edge p) : ℕ :=
  if (a.1 ∈ X ↔ a.2 ∈ X) then 4 else 2

lemma closed_weight {p : ℕ} {B : Finset (Edge p)} (X Y U : Mask p) (h : Closed B (dev X Y) U)
    (a : Edge p) (ha : a ∈ B) :
    ew (tog U X) a * ew (tog U Y) a = ew X a * ew Y a := by
  unfold ew
  simp only [tog_mem]
  have hs (i : Fin p) : i ∈ U → (i ∈ Y ↔ i ∉ X) := fun hi => mem_dev.mp (h.1 hi)
  have he : (a.1 ∈ Y ↔ a.1 ∉ X) →
      (a.2 ∈ Y ↔ a.2 ∉ X) → (a.1 ∈ U ↔ a.2 ∈ U) :=
    fun h₁ h₂ => h.2 a ha (mem_dev.mpr h₁) (mem_dev.mpr h₂)
  by_cases ux : a.1 ∈ U <;> by_cases uy : a.2 ∈ U <;>
    by_cases x₁ : a.1 ∈ X <;> by_cases x₂ : a.2 ∈ X <;>
    by_cases y₁ : a.1 ∈ Y <;> by_cases y₂ : a.2 ∈ Y <;>
    simp_all [hs,he]

lemma toggle_prod {p : ℕ} {B M : Finset (Edge p)} (X Y U : Mask p)
    (h : Closed B (dev X Y) U) :
    base M B (tog U X) * base M B (tog U Y) = base M B X * base M B Y := by
  have hp : active B (tog U X) * active B (tog U Y) = active B X * active B Y := by
    change (∏ a ∈ B, ew (tog U X) a) * (∏ a ∈ B, ew (tog U Y) a) =
      (∏ a ∈ B, ew X a) * (∏ a ∈ B, ew Y a)
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (closed_weight X Y U h)
  unfold base
  calc
    _ = (3^(M.card-B.card)*3^(M.card-B.card)) * (active B (tog U X) * active B (tog U Y)) := by ring
    _ = _ := by rw [hp]; ring

def free {p : ℕ} (I O : Mask p) : Mask p := Finset.univ \ (I ∪ O)

lemma free_in {p : ℕ} {I O : Mask p} {v : Fin p} :
    v ∈ free I O ↔ v ∉ I ∧ v ∉ O := by
  simp [free,not_or]

lemma dev_free {p : ℕ} {I O X Y : Mask p} (hx : X ∈ fiber I O) (hy : Y ∈ fiber I O) :
    dev X Y ⊆ free I O := by
  intro v hv
  have hd := mem_dev.mp hv
  have hx := mem_fiber.mp hx
  have hy := mem_fiber.mp hy
  apply free_in.mpr
  exact ⟨fun hi => (hd.mp (hy.1 hi)) (hx.1 hi),
    fun ho => (Finset.disjoint_left.mp hy.2 ho) (hd.mpr (Finset.disjoint_left.mp hx.2 ho))⟩

lemma tog_fiber {p : ℕ} {I O X U : Mask p} (h : U ⊆ free I O) (hx : X ∈ fiber I O) :
    tog U X ∈ fiber I O := by
  obtain ⟨hI,hO⟩ := mem_fiber.mp hx
  refine mem_fiber.mpr ⟨fun i hi => (tog_mem _ _ _).mpr ?_,Finset.disjoint_left.mpr ?_⟩
  · have hn : i ∉ U := fun hu => (free_in.mp (h hu)).1 hi
    simp [hn,hI hi]
  · intro i hi hT
    have hn : i ∉ U := fun hu => (free_in.mp (h hu)).2 hi
    exact Finset.disjoint_left.mp hO hi ((tog_mem U X i).mp hT |>.mpr hn)

def part {p : ℕ} (I O : Mask p) (i j : Fin p) (s t : Bool) : Finset (Mask p) :=
  (fiber I O).filter (fun x => (i ∈ x ↔ s = true) ∧ (j ∈ x ↔ t = true))

lemma mem_part {p : ℕ} {I O X : Mask p} {i j : Fin p} {s t : Bool} :
    X ∈ part I O i j s t ↔ X ∈ fiber I O ∧ (i ∈ X ↔ s = true) ∧ (j ∈ X ↔ t = true) := by
  simp [part]

def cell {p : ℕ} (M B : Finset (Edge p)) (I O : Mask p) (i j : Fin p) (s t : Bool) :=
  ∑ x ∈ part I O i j s t, base M B x

def mass2 {p : ℕ} (M B : Finset (Edge p)) (x : Mask p × Mask p) :=
  base M B x.1 * base M B x.2

def Dplus {p : ℕ} (I O : Mask p) (i j : Fin p) :=
  part I O i j true true ×ˢ part I O i j false false

def Dminus {p : ℕ} (I O : Mask p) (i j : Fin p) :=
  part I O i j true false ×ˢ part I O i j false true

lemma sum_prod {p : ℕ} (M B : Finset (Edge p)) (I O : Mask p)
    (i j : Fin p) (s t u v : Bool) :
    ∑ x ∈ (part I O i j s t ×ˢ part I O i j u v), mass2 M B x =
    cell M B I O i j s t * cell M B I O i j u v := by
  rw [Finset.sum_product]
  simp only [mass2,cell]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.mul_sum]

lemma get_opposite {p : ℕ} {I O : Mask p} {i j : Fin p} {x : Mask p × Mask p}
    (h : x ∈ Dminus I O i j) :
    x.1 ∈ fiber I O ∧ x.2 ∈ fiber I O ∧ i ∈ x.1 ∧ i ∉ x.2 ∧ j ∉ x.1 ∧ j ∈ x.2 := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp h
  have ha := mem_part.mp h₁
  have hb := mem_part.mp h₂
  simp_all

lemma get_same {p : ℕ} {I O : Mask p} {i j : Fin p} {x : Mask p × Mask p}
    (h : x ∈ Dplus I O i j) :
    x.1 ∈ fiber I O ∧ x.2 ∈ fiber I O ∧ i ∈ x.1 ∧ i ∉ x.2 ∧ j ∈ x.1 ∧ j ∉ x.2 := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp h
  have ha := mem_part.mp h₁
  have hb := mem_part.mp h₂
  simp_all

lemma to_same {p : ℕ} {I O : Mask p} {i j : Fin p} {x : Mask p × Mask p}
    {B : Finset (Edge p)} (h : x ∈ Dminus I O i j)
    (hi : i ∉ component B (dev x.1 x.2) j) :
    changePair B j x ∈ Dplus I O i j := by
  obtain ⟨hp,hq,h₁,h₂,h₃,h₄⟩ := get_opposite h
  let U := component B (dev x.1 x.2) j
  have hj : j ∈ dev x.1 x.2 := mem_dev.mpr (iff_of_true h₄ h₃)
  have hu : U ⊆ free I O := (component_closed hj).1.trans (dev_free hp hq)
  have huz : j ∈ U := component_mem
  change (tog U x.1,tog U x.2) ∈ Dplus I O i j
  rw [Dplus,Finset.mem_product,mem_part,mem_part]
  have hi' : i ∉ U := hi
  simp only [tog_mem,hi',huz,h₁,h₂,h₃,h₄]
  exact ⟨⟨tog_fiber hu hp,by simp,by simp⟩,⟨tog_fiber hu hq,by simp,by simp⟩⟩

lemma to_opposite {p : ℕ} {I O : Mask p} {i j : Fin p} {x : Mask p × Mask p}
    {B : Finset (Edge p)} (h : x ∈ Dplus I O i j)
    (hi : i ∉ component B (dev x.1 x.2) j) :
    changePair B j x ∈ Dminus I O i j := by
  obtain ⟨hp,hq,h₁,h₂,h₃,h₄⟩ := get_same h
  let U := component B (dev x.1 x.2) j
  have hj : j ∈ dev x.1 x.2 := mem_dev.mpr (iff_of_false h₄ (not_not_intro h₃))
  have hu : U ⊆ free I O := (component_closed hj).1.trans (dev_free hp hq)
  have huz : j ∈ U := component_mem
  change (tog U x.1,tog U x.2) ∈ Dminus I O i j
  rw [Dminus,Finset.mem_product,mem_part,mem_part]
  have hi' : i ∉ U := hi
  simp only [tog_mem,hi',huz,h₁,h₂,h₃,h₄]
  exact ⟨⟨tog_fiber hu hp,by simp,by simp⟩,⟨tog_fiber hu hq,by simp,by simp⟩⟩

abbrev connPair {p : ℕ} (B : Finset (Edge p)) (i j : Fin p) (x : Mask p × Mask p) : Prop :=
  i ∈ component B (dev x.1 x.2) j

lemma conn_change {p : ℕ} (B : Finset (Edge p)) (i j : Fin p) (x : Mask p × Mask p) :
    connPair B i j (changePair B j x) ↔ connPair B i j x := by
  simp only [connPair,changePair,dev_tog]

noncomputable def paired {p : ℕ} (B : Finset (Edge p)) (j : Fin p) : (Mask p × Mask p) ≃ (Mask p × Mask p) :=
  ⟨changePair B j,changePair B j,change_twice _ _,change_twice _ _⟩

noncomputable def badPlus {p : ℕ} (B : Finset (Edge p)) (I O : Mask p) (i j : Fin p) := by
  classical
  exact (Dplus I O i j).filter (connPair B i j)

noncomputable def badMinus {p : ℕ} (B : Finset (Edge p)) (I O : Mask p) (i j : Fin p) := by
  classical
  exact (Dminus I O i j).filter (connPair B i j)

open Classical in
lemma same_cancel {p : ℕ} (B M : Finset (Edge p)) (I O : Mask p) (i j : Fin p) :
    (∑ x ∈ (Dplus I O i j).filter (fun x => ¬connPair B i j x), mass2 M B x) =
    ∑ x ∈ (Dminus I O i j).filter (fun x => ¬connPair B i j x), mass2 M B x := by
  classical
  apply Finset.sum_bij (fun x _ => changePair B j x)
  · intro x hx
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨to_opposite h₁ h₂,fun he => h₂ ((conn_change B i j x).mp he)⟩
  · intro x _ y _ h
    exact (paired B j).injective h
  · intro x hx
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hx
    exact ⟨changePair B j x,Finset.mem_filter.mpr ⟨to_same h₁ h₂,fun he => h₂ ((conn_change B i j x).mp he)⟩,
      change_twice _ _ x⟩
  · intro x hx
    have hz := (Finset.mem_filter.mp hx).1
    obtain ⟨_,_,_,_,h₁,h₂⟩ := get_same hz
    have hj : j ∈ dev x.1 x.2 := mem_dev.mpr (iff_of_false h₂ (not_not_intro h₁))
    exact (toggle_prod x.1 x.2 _ (component_closed hj)).symm

lemma compWithin {p : ℕ} {B : Finset (Edge p)} {D U K : Mask p} (h : Closed B D U)
    (hK : Closed B U K) : Closed B D K := by
  refine ⟨hK.1.trans h.1,?_⟩
  intro a ha hl hr
  by_cases hl' : a.1 ∈ U
  · have hr' := (h.2 a ha hl hr).mp hl'
    exact hK.2 a ha hl' hr'
  · have hr' : a.2 ∉ U := fun hu => hl' ((h.2 a ha hl hr).mpr hu)
    exact iff_of_false (fun ht => hl' (hK.1 ht)) (fun ht => hr' (hK.1 ht))

def align {p : ℕ} (U : Mask p) (x : Mask p × Mask p) : Mask p × Mask p :=
  (x.1 ∪ U,x.2 \ U)

lemma dev_align {p : ℕ} (U : Mask p) (x : Mask p × Mask p) (hu : U ⊆ dev x.1 x.2) :
    dev (align U x).1 (align U x).2 = dev x.1 x.2 := by
  ext k
  dsimp only [align]
  simp only [mem_dev,Finset.mem_union,Finset.mem_sdiff]
  by_cases hk : k ∈ U
  · have hv := mem_dev.mp (hu hk)
    by_cases h : k ∈ x.1 <;> by_cases h' : k ∈ x.2 <;> simp_all
  · simp [hk]

def undo {p : ℕ} (U J : Mask p) (x : Mask p × Mask p) : Mask p × Mask p :=
  ((x.1 \ U) ∪ J, x.2 ∪ (U \ J))

lemma undo_align {p : ℕ} (U : Mask p) (x : Mask p × Mask p) (hu : U ⊆ dev x.1 x.2) :
    undo U (U ∩ x.1) (align U x) = x := by
  ext <;> simp only [undo,align,Finset.mem_inter,Finset.mem_union,Finset.mem_sdiff]
  · tauto
  · rename_i a
    by_cases ha : a ∈ U
    · have hh := mem_dev.mp (hu ha)
      by_cases h : a ∈ x.1 <;> by_cases h' : a ∈ x.2 <;> simp_all
    · simp [ha]

lemma align_fibers {p : ℕ} {I O : Mask p} (x : Mask p × Mask p) (U : Mask p)
    (hp : x.1 ∈ fiber I O) (hq : x.2 ∈ fiber I O) (hU : U ⊆ free I O) :
    (align U x).1 ∈ fiber I O ∧ (align U x).2 ∈ fiber I O := by
  obtain ⟨h₁,h₂⟩ := mem_fiber.mp hp
  obtain ⟨h₃,h₄⟩ := mem_fiber.mp hq
  refine ⟨mem_fiber.mpr ⟨fun a ha => Finset.mem_union_left _ (h₁ ha),?_⟩,
    mem_fiber.mpr ⟨?_,?_⟩⟩
  · exact Finset.disjoint_left.mpr (fun a hO ha => (Finset.mem_union.mp ha).elim
      (Finset.disjoint_left.mp h₂ hO) (fun hu => (free_in.mp (hU hu)).2 hO))
  · intro a ha
    exact Finset.mem_sdiff.mpr ⟨h₃ ha,fun h => (free_in.mp (hU h)).1 ha⟩
  · exact Finset.disjoint_left.mpr (fun a hO ha =>
      Finset.disjoint_left.mp h₄ hO (Finset.mem_sdiff.mp ha).1)

lemma align_weight {p : ℕ} {B : Finset (Edge p)} (x : Mask p × Mask p) (U : Mask p)
    (h : Closed B (dev x.1 x.2) U) (a : Edge p) (ha : a ∈ B) :
    ew x.1 a * ew x.2 a ≤ ew (align U x).1 a * ew (align U x).2 a := by
  unfold ew
  simp only [align,Finset.mem_union,Finset.mem_sdiff]
  have hs (i : Fin p) : i ∈ U → (i ∈ x.2 ↔ i ∉ x.1) := fun hi => mem_dev.mp (h.1 hi)
  have he : (a.1 ∈ x.2 ↔ a.1 ∉ x.1) →
      (a.2 ∈ x.2 ↔ a.2 ∉ x.1) → (a.1 ∈ U ↔ a.2 ∈ U) :=
    fun h₁ h₂ => h.2 a ha (mem_dev.mpr h₁) (mem_dev.mpr h₂)
  by_cases ux : a.1 ∈ U <;> by_cases uy : a.2 ∈ U <;>
    by_cases x₁ : a.1 ∈ x.1 <;> by_cases x₂ : a.2 ∈ x.1 <;>
    by_cases y₁ : a.1 ∈ x.2 <;> by_cases y₂ : a.2 ∈ x.2 <;>
    simp_all [hs,he]

lemma align_weight_strict {p : ℕ} {B : Finset (Edge p)} (x : Mask p × Mask p) (U : Mask p)
    (h : Closed B (dev x.1 x.2) U) {a : Edge p} (ha : a ∈ B)
    (h₁ : a.1 ∈ U) (h₂ : a.2 ∈ U) (hn : ¬sameAt x.1 a) :
    ew x.1 a * ew x.2 a < ew (align U x).1 a * ew (align U x).2 a := by
  have h11 := mem_dev.mp (h.1 h₁)
  have h22 := mem_dev.mp (h.1 h₂)
  simp only [ew,align,Finset.mem_union,Finset.mem_sdiff,h₁,h₂,or_true,not_true_eq_false,
    and_false,iff_self,ite_true]
  unfold sameAt at hn
  have hn' : ¬ (a.1 ∈ x.2 ↔ a.2 ∈ x.2) := by
    rw [h11,h22]
    exact fun he => hn ⟨fun h => by_contra fun n => (he.mpr n) h,
      fun h => by_contra fun n => (he.mp n) h⟩
  simp [hn,hn']

lemma prod_aligned {p : ℕ} {B M : Finset (Edge p)} (x : Mask p × Mask p) (U : Mask p)
    (h : Closed B (dev x.1 x.2) U)
    (hex : ∃ a ∈ B, a.1 ∈ U ∧ a.2 ∈ U ∧ ¬sameAt x.1 a) :
    mass2 M B x < mass2 M B (align U x) := by
  let f : Edge p → ℕ := fun a => ew x.1 a * ew x.2 a
  let g : Edge p → ℕ := fun a => ew (align U x).1 a * ew (align U x).2 a
  have hle : ∀ a ∈ B, f a ≤ g a := align_weight x U h
  have hpos : ∀ a ∈ B, 0 < f a := by
    intro a ha
    unfold f ew
    split <;> split <;> decide
  obtain ⟨j,hj,ha,hb,hn⟩ := hex
  have hstrict : f j < g j := align_weight_strict x U h hj ha hb hn
  have hmul : ∏ a ∈ B, f a < ∏ a ∈ B, g a := by
    rw [← Finset.mul_prod_erase _ _ hj, ← Finset.mul_prod_erase _ _ hj]
    have he : ∏ a ∈ B.erase j, f a ≤ ∏ a ∈ B.erase j, g a := by
      apply Finset.prod_le_prod'
      exact fun a ha => hle a (Finset.mem_of_mem_erase ha)
    have hp : 0 < ∏ a ∈ B.erase j, f a := Finset.prod_pos fun a ha => hpos a (Finset.mem_of_mem_erase ha)
    exact (Nat.mul_lt_mul_of_pos_right hstrict hp).trans_le (Nat.mul_le_mul_left _ he)
  let n := 3^(M.card-B.card)
  have form (z : Mask p × Mask p) :
      mass2 M B z = (n*n) * ∏ a ∈ B, (ew z.1 a * ew z.2 a) := by
    rw [Finset.prod_mul_distrib]
    unfold mass2 base
    change (n*∏ a ∈ B, ew z.1 a)*(n*∏ a ∈ B, ew z.2 a) = _
    ring
  rw [form x,form (align U x)]
  exact Nat.mul_lt_mul_of_pos_left hmul (by dsimp [n]; positivity)

lemma connected_opposite_no_const {p : ℕ} {B : Finset (Edge p)} {I O : Mask p}
    {i j : Fin p} {x : Mask p × Mask p}
    (h : x ∈ badMinus B I O i j) :
    let U := component B (dev x.1 x.2) j
    ∃ a ∈ B, a.1 ∈ U ∧ a.2 ∈ U ∧ ¬sameAt x.1 a := by
  intro U
  have hp : x ∈ Dminus I O i j := (Finset.mem_filter.mp h).1
  obtain ⟨_,_,hi,_,hj,hy⟩ := get_opposite hp
  have huid : i ∈ U := (Finset.mem_filter.mp h).2
  have hjd : j ∈ dev x.1 x.2 := mem_dev.mpr (iff_of_true hy hj)
  have hU : Closed B (dev x.1 x.2) U := component_closed hjd
  by_contra! hnone
  have hsub : Closed B U (U \ x.1) := by
    refine ⟨Finset.sdiff_subset,?_⟩
    intro a ha h₁ h₂
    simp only [Finset.mem_sdiff,h₁,h₂,true_and]
    exact not_congr (hnone a ha h₁ h₂)
  have hjU : j ∈ U \ x.1 := Finset.mem_sdiff.mpr ⟨component_mem,hj⟩
  have hiU := mem_component.mp huid _ (compWithin hU hsub) hjU
  exact (Finset.mem_sdiff.mp hiU).2 hi

noncomputable def pairsD {p : ℕ} (I O D : Mask p) :=
  (fiber I O ×ˢ fiber I O).filter (fun x : Mask p × Mask p => dev x.1 x.2 = D)

lemma pairsD_mem {p : ℕ} {I O D : Mask p} {x : Mask p × Mask p} :
    x ∈ pairsD I O D ↔ x.1 ∈ fiber I O ∧ x.2 ∈ fiber I O ∧ dev x.1 x.2 = D := by
  simp [pairsD,and_assoc]

def byWeight {p : ℕ} (M B : Finset (Edge p)) (S : Finset (Mask p × Mask p)) : ℕ :=
  ∑ x ∈ S, mass2 M B x

lemma mass2_pos {p : ℕ} (M B : Finset (Edge p)) (x : Mask p × Mask p) :
    0 < mass2 M B x := Nat.mul_pos (base_pos _ _ _) (base_pos _ _ _)

lemma size_class_same {p : ℕ} {B : Finset (Edge p)} {I O : Mask p} {i j : Fin p}
      {x : Mask p × Mask p} (h : x ∈ badMinus B I O i j) :
      let U := component B (dev x.1 x.2) j
      align U x ∈ badPlus B I O i j := by
    intro U
    have h0 : x ∈ Dminus I O i j := (Finset.mem_filter.mp h).1
    obtain ⟨hx₁,hx₂,hi,h'i,hj,h'j⟩ := get_opposite h0
    have hjd : j ∈ dev x.1 x.2 := mem_dev.mpr (iff_of_true h'j hj)
    have hu : U ⊆ dev x.1 x.2 := (component_closed hjd).1
    have hf := align_fibers x U hx₁ hx₂ (hu.trans (dev_free hx₁ hx₂))
    have hiU : i ∈ U := (Finset.mem_filter.mp h).2
    have hjU : j ∈ U := component_mem
    have he : align U x ∈ Dplus I O i j := by
      rw [Dplus,Finset.mem_product,mem_part,mem_part]
      exact ⟨⟨hf.1,by simp [align,hiU],by simp [align,hjU]⟩,
        ⟨hf.2,by simp [align,hiU],by simp [align,hjU]⟩⟩
    exact Finset.mem_filter.mpr ⟨he,by simpa only [connPair,dev_align U x hu] using hiU⟩

-- Two replicas are coupled by requiring equality in the first replica on a
-- selected set of disagreement edges. The other replica then also agrees there.
abbrev inside {p : ℕ} (x : Mask p × Mask p) (a : Edge p) : Prop :=
    a.1 ∈ dev x.1 x.2 ∧ a.2 ∈ dev x.1 x.2

def loWt {p : ℕ} (x : Mask p × Mask p) (a : Edge p) : ℕ :=
    if inside x a then 4 else ew x.1 a * ew x.2 a

abbrev sameColor {p : ℕ} (X : Mask p) (a : Edge p) : Prop :=
    a.1 ∈ X ↔ a.2 ∈ X

def hiWt {p : ℕ} (x : Mask p × Mask p) (a : Edge p) : ℕ :=
    if inside x a ∧ sameColor x.1 a then 12 else 0

def extWt {p : ℕ} (Q : Finset (Edge p)) (x : Mask p × Mask p) (a : Edge p) : ℕ :=
    if a ∈ Q then hiWt x a else loWt x a

def prodWt {p : ℕ} (M B Q : Finset (Edge p)) (x : Mask p × Mask p) : ℕ :=
    (3^(M.card-B.card))^2 * ∏ a ∈ B, extWt Q x a

lemma edge_expand {p : ℕ} (x : Mask p × Mask p) (a : Edge p) :
      ew x.1 a * ew x.2 a = hiWt x a + loWt x a := by
    by_cases hi : inside x a
    · have hu := hi.1
      have hv := hi.2
      have h₁ := mem_dev.mp hu
      have h₂ := mem_dev.mp hv
      have hs : sameAt x.2 a ↔ sameAt x.1 a := by
        dsimp only [sameAt]
        rw [h₁,h₂]
        by_cases h : a.1 ∈ x.1 <;> by_cases h' : a.2 ∈ x.1 <;> simp [h,h']
      by_cases h : sameAt x.1 a
      · have h' := hs.mpr h
        have he : inside x a ∧ sameColor x.1 a := ⟨hi,h⟩
        rw [hiWt, if_pos he, loWt, if_pos hi]
        simp [ew,show (a.1 ∈ x.1 ↔ a.2 ∈ x.1) from h,show (a.1 ∈ x.2 ↔ a.2 ∈ x.2) from h']
      · have h' := fun h' => h (hs.mp h')
        have he : ¬ (inside x a ∧ sameColor x.1 a) := fun hp => h hp.2
        rw [hiWt, if_neg he, loWt, if_pos hi]
        simp [ew,show ¬ (a.1 ∈ x.1 ↔ a.2 ∈ x.1) from h,
          show ¬ (a.1 ∈ x.2 ↔ a.2 ∈ x.2) from h']
    · have he : ¬ (inside x a ∧ sameColor x.1 a) := fun hp => hi hp.1
      rw [hiWt,if_neg he,loWt,if_neg hi,Nat.zero_add]

lemma mass_expand {p : ℕ} (M B : Finset (Edge p)) (x : Mask p × Mask p) :
      mass2 M B x = ∑ Q ∈ B.powerset, prodWt M B Q x := by
    classical
    have hmul :
        mass2 M B x = (3^(M.card-B.card))^2 * ∏ a ∈ B, (hiWt x a + loWt x a) := by
      simp only [mass2,base,active,pow_two]
      have hx (X : Mask p) : (∏ a ∈ B, if (a.1 ∈ X ↔ a.2 ∈ X) then 4 else 2) =
           ∏ a ∈ B, ew X a := rfl
      rw [hx, hx]
      simp only [← edge_expand, Finset.prod_mul_distrib]
      ring
    rw [hmul]
    have h := Finset.prod_add (s:=B) (f:=hiWt x) (g:=loWt x)
    rw [h,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro Q hQ
    unfold prodWt
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not B (fun a => a ∈ Q)]
    congr 1
    · apply Finset.prod_congr
      · ext a
        have hs := Finset.mem_powerset.mp hQ
        simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨hs h,h⟩,And.right⟩
      · intro a ha
        simp [extWt,(Finset.mem_filter.mp ha).2]
    · apply Finset.prod_congr
      · ext a
        simp [Finset.mem_sdiff]
      · intro a ha
        simp [extWt,(Finset.mem_filter.mp ha).2]

lemma wt_pos_iff {p : ℕ} (M B Q : Finset (Edge p)) (x : Mask p × Mask p) (hQ : Q ⊆ B) :
      0 < prodWt M B Q x ↔ ∀ a ∈ Q, inside x a ∧ sameColor x.1 a := by
    classical
    unfold prodWt
    constructor
    · intro h a ha
      by_contra hn
      have hz : extWt Q x a = 0 := by simp [extWt,ha,hiWt,hn]
      have hzero := Finset.prod_eq_zero (hQ ha) hz
      rw [hzero, Nat.mul_zero] at h
      exact (Nat.lt_irrefl 0 h)
    · intro h
      apply Nat.mul_pos (by positivity)
      apply Finset.prod_pos
      intro a ha
      by_cases hA : a ∈ Q
      · rw [extWt,if_pos hA,hiWt,if_pos (h a hA)]
        decide
      · simp only [extWt,if_neg hA,loWt]
        split
        · decide
        · unfold ew
          split <;> split <;> decide

lemma connB_mono {p : ℕ} {B Q : Finset (Edge p)} {D : Mask p}
      {i j : Fin p} (h : Q ⊆ B) :
      i ∈ component Q D j → i ∈ component B D j := by
    intro hi
    apply mem_component.mpr
    intro U hu hj
    exact mem_component.mp hi U ⟨hu.1,fun a ha => hu.2 a (h ha)⟩ hj

lemma opp_no_conn {p : ℕ} {M B Q : Finset (Edge p)} (hQ : Q ⊆ B)
      {I O : Mask p} {i j : Fin p} {x : Mask p × Mask p} (hx : x ∈ Dminus I O i j)
      (hp : 0 < prodWt M B Q x) : ¬connPair Q i j x := by
    obtain ⟨_,_,hi,_,hj,hj'⟩ := get_opposite hx
    have hD : j ∈ dev x.1 x.2 := mem_dev.mpr (iff_of_true hj' hj)
    have hclose : Closed Q (dev x.1 x.2) ((dev x.1 x.2) \ x.1) := by
      refine ⟨Finset.sdiff_subset,?_⟩
      intro a ha h₁ h₂
      simp only [Finset.mem_sdiff,h₁,h₂,true_and]
      exact not_congr ((wt_pos_iff M B Q x hQ).mp hp a ha).2
    intro hc
    exact (Finset.mem_sdiff.mp (mem_component.mp hc _ hclose (Finset.mem_sdiff.mpr ⟨hD,hj⟩))).2 hi

lemma low_invar {p : ℕ} {Q : Finset (Edge p)} (x : Mask p × Mask p) (U : Mask p)
      (hU : U ⊆ dev x.1 x.2) (a : Edge p) :
      loWt (tog U x.1,tog U x.2) a = loWt x a := by
    by_cases hD : a.1 ∈ dev x.1 x.2 ∧ a.2 ∈ dev x.1 x.2
    · have hD' : inside (tog U x.1,tog U x.2) a := by
        change a.1 ∈ dev (tog U x.1) (tog U x.2) ∧ a.2 ∈ dev (tog U x.1) (tog U x.2)
        rw [dev_tog]
        exact hD
      rw [loWt,loWt,if_pos hD',if_pos hD]
    · have hD' : ¬ inside (tog U x.1,tog U x.2) a := by
        change ¬(a.1 ∈ dev (tog U x.1) (tog U x.2) ∧ a.2 ∈ dev (tog U x.1) (tog U x.2))
        rwa [dev_tog]
      rw [loWt,loWt,if_neg hD',if_neg hD]
      apply closed_weight x.1 x.2 U (B:=({a} : Finset (Edge p))) ?_ a (by simp)
      refine ⟨hU,?_⟩
      intro b hb ha hb'
      have he : b = a := by simpa using hb
      subst b
      exact (hD ⟨ha,hb'⟩).elim

lemma high_invar {p : ℕ} {Q : Finset (Edge p)} (x : Mask p × Mask p) (U : Mask p)
      (hU : Closed Q (dev x.1 x.2) U) (a : Edge p) (ha : a ∈ Q) :
      hiWt (tog U x.1,tog U x.2) a = hiWt x a := by
    have he : inside (tog U x.1,tog U x.2) a ↔ inside x a := by
      change (a.1 ∈ dev (tog U x.1) (tog U x.2) ∧ a.2 ∈ dev (tog U x.1) (tog U x.2)) ↔ _
      rw [dev_tog]
    by_cases hD : a.1 ∈ dev x.1 x.2 ∧ a.2 ∈ dev x.1 x.2
    · have hd := hU.2 a ha hD.1 hD.2
      have hw : sameColor (tog U x.1) a ↔ sameColor x.1 a := by
        simp only [sameColor,tog_mem]
        by_cases h : a.1 ∈ U
        · have h' := hd.mp h
          by_cases h1 : a.1 ∈ x.1 <;> by_cases h2 : a.2 ∈ x.1 <;> simp [h,h',h1,h2]
        · have h' : a.2 ∉ U := fun hh => h (hd.mpr hh)
          simp [h,h']
      unfold hiWt
      exact if_congr (and_congr he hw) rfl rfl
    · have hn : ¬(inside x a ∧ sameColor x.1 a) := fun h => hD h.1
      have hn' : ¬(inside (tog U x.1,tog U x.2) a ∧ sameColor (tog U x.1) a) :=
        fun h => hD (he.mp h.1)
      rw [hiWt,hiWt,if_neg hn,if_neg hn']

lemma wt_change {p : ℕ} (M B Q : Finset (Edge p)) (j : Fin p) (x : Mask p × Mask p)
      (hj : j ∈ dev x.1 x.2) :
      prodWt M B Q (changePair Q j x) = prodWt M B Q x := by
    unfold prodWt
    congr 1
    apply Finset.prod_congr rfl
    intro a ha
    unfold extWt
    let U := component Q (dev x.1 x.2) j
    have hU : Closed Q (dev x.1 x.2) U := component_closed hj
    by_cases ha' : a ∈ Q
    · simp only [ha',ite_true]
      exact high_invar x U hU a ha'
    · simp only [ha',ite_false]
      exact low_invar (Q:=Q) x U hU.1 a

lemma expand_le {p : ℕ} (M B Q : Finset (Edge p)) (hQ : Q ⊆ B) (I O : Mask p) (i j : Fin p) :
      ∑ x ∈ Dminus I O i j, prodWt M B Q x ≤
        ∑ x ∈ Dplus I O i j, prodWt M B Q x := by
    let S := (Dminus I O i j).filter (fun x => 0 < prodWt M B Q x)
    let T := S.image (changePair Q j)
    have hsub : T ⊆ Dplus I O i j := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hx,hp⟩ := Finset.mem_filter.mp hx
      exact to_same hx (opp_no_conn hQ hx hp)
    have hs0 : ∑ x ∈ Dminus I O i j, prodWt M B Q x =
        ∑ x ∈ S, prodWt M B Q x := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hx hn
      exact Nat.eq_zero_of_not_pos (fun hp => hn (Finset.mem_filter.mpr ⟨hx,hp⟩))
    have heq : ∑ x ∈ S, prodWt M B Q x = ∑ y ∈ T, prodWt M B Q y := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro x hx
        obtain ⟨_,_,_,_,hj,hj'⟩ := get_opposite (Finset.mem_filter.mp hx).1
        exact (wt_change M B Q j x (mem_dev.mpr (iff_of_true hj' hj))).symm
      · exact fun _ _ _ _ he => (paired Q j).injective he
    rw [hs0,heq]
    exact Finset.sum_le_sum_of_subset hsub

def core {p : ℕ} (B : Finset (Edge p)) (T : Mask p) : Finset (Edge p) :=
    B.filter (fun a => a.1 ∈ T ∧ a.2 ∈ T)

lemma core_sub {p : ℕ} (B : Finset (Edge p)) (T : Mask p) : core B T ⊆ B :=
    Finset.filter_subset _ _

def Cut {p : ℕ} (B : Finset (Edge p)) (T : Mask p) (i j : Fin p) : Prop :=
    ∃ U ⊆ T, i ∈ U ∧ j ∉ U ∧ ∀ a ∈ B, a.1 ∈ T → a.2 ∈ T → (a.1 ∈ U ↔ a.2 ∈ U)

lemma connected_core {p : ℕ} (B : Finset (Edge p)) (T : Mask p)
      (i j : Fin p) (hi : i ∈ T) (hj : j ∈ T) (h : ¬Cut B T i j) :
      i ∈ component (core B T) T j := by
    by_contra hn
    let U := component (core B T) T j
    have hc : Closed (core B T) T U := component_closed hj
    have hc' : Closed B T U := by
      refine ⟨hc.1,?_⟩
      intro a ha hu hv
      exact hc.2 a (Finset.mem_filter.mpr ⟨ha,hu,hv⟩) hu hv
    have hcm := closed_comp hc'
    exact h ⟨T \ U,hcm.1,Finset.mem_sdiff.mpr ⟨hi,hn⟩,
      fun h => (Finset.mem_sdiff.mp h).2 component_mem,hcm.2⟩

lemma comp_embed {p : ℕ} {B : Finset (Edge p)} {D T : Mask p} {i j : Fin p}
      (hsub : T ⊆ D) (hi : i ∈ component B T j) (hj : j ∈ T) : i ∈ component B D j := by
    apply mem_component.mpr
    intro U hU hjU
    have hc : Closed B T (T ∩ U) := by
      refine ⟨Finset.inter_subset_left,?_⟩
      intro a ha ha₁ ha₂
      simpa only [Finset.mem_inter,ha₁,ha₂,true_and] using hU.2 a ha (hsub ha₁) (hsub ha₂)
    exact (Finset.mem_inter.mp (mem_component.mp hi _ hc (Finset.mem_inter.mpr ⟨hj,hjU⟩))).2

def corePair {p : ℕ} (T : Mask p) (x : Mask p × Mask p) : Mask p × Mask p :=
    (x.1 ∪ T,x.2 \ T)

lemma dev_corePair {p : ℕ} (T : Mask p) (x : Mask p × Mask p) :
      T ⊆ dev (corePair T x).1 (corePair T x).2 := by
    intro i hi
    apply mem_dev.mpr
    simp [corePair,hi]

lemma corePair_good {p : ℕ} {I O T : Mask p}
      (hsub : T ⊆ free I O) (i j : Fin p) (hi : i ∈ T) (hj : j ∈ T)
      {x : Mask p × Mask p} (hx : x ∈ fiber I O ×ˢ fiber I O) :
      corePair T x ∈ Dplus I O i j := by
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hx
    have hf := align_fibers x T ha hb hsub
    rw [Dplus,Finset.mem_product,mem_part,mem_part]
    exact ⟨⟨hf.1,by simp [corePair,hi],by simp [corePair,hj]⟩,
      ⟨hf.2,by simp [corePair,hi],by simp [corePair,hj]⟩⟩

lemma cut_connected_none {p : ℕ} (B : Finset (Edge p)) (I O : Mask p)
      (i j : Fin p) (h : Cut B (free I O) i j) {x : Mask p × Mask p}
      (hx : x ∈ fiber I O ×ˢ fiber I O) (hj : j ∈ dev x.1 x.2) :
      ¬connPair B i j x := by
    obtain ⟨U,hU,hi,hnj,he⟩ := h
    have hfree := dev_free (Finset.mem_product.mp hx).1 (Finset.mem_product.mp hx).2
    let V := dev x.1 x.2 \ U
    have hc : Closed B (dev x.1 x.2) V := by
      refine ⟨Finset.sdiff_subset,?_⟩
      intro a ha h₁ h₂
      simp only [V,Finset.mem_sdiff,h₁,h₂,true_and]
      exact not_congr (he a ha (hfree h₁) (hfree h₂))
    intro hconn
    exact (Finset.mem_sdiff.mp (mem_component.mp hconn _ hc (Finset.mem_sdiff.mpr ⟨hj,hnj⟩))).2 hi

lemma cut_eq {p : ℕ} (M B : Finset (Edge p)) (I O : Mask p) (i j : Fin p)
      (hc : Cut B (free I O) i j) :
      cell M B I O i j true true * cell M B I O i j false false =
        cell M B I O i j true false * cell M B I O i j false true := by
    classical
    have ht : (Dplus I O i j).filter (fun x => ¬connPair B i j x) = Dplus I O i j := by
      apply Finset.filter_eq_self.mpr
      intro x hx
      obtain ⟨h₁,h₂,_,_,ha,hb⟩ := get_same hx
      exact cut_connected_none B I O i j hc (Finset.mem_product.mpr ⟨h₁,h₂⟩)
        (mem_dev.mpr (iff_of_false hb (not_not_intro ha)))
    have ht' : (Dminus I O i j).filter (fun x => ¬connPair B i j x) = Dminus I O i j := by
      apply Finset.filter_eq_self.mpr
      intro x hx
      obtain ⟨h₁,h₂,_,_,ha,hb⟩ := get_opposite hx
      exact cut_connected_none B I O i j hc (Finset.mem_product.mpr ⟨h₁,h₂⟩)
        (mem_dev.mpr (iff_of_true hb ha))
    have h := same_cancel B M I O i j
    rw [ht,ht',Dplus,Dminus,sum_prod,sum_prod] at h
    exact h

lemma expand_special {p : ℕ} (M B Q : Finset (Edge p)) (hQ : Q ⊆ B)
      (I O : Mask p) (i j : Fin p) :
      ∑ x ∈ Dminus I O i j, prodWt M B Q x ≤
        ∑ x ∈ (Dplus I O i j).filter (fun x => ¬connPair Q i j x), prodWt M B Q x := by
    classical
    let S := (Dminus I O i j).filter (fun x => 0 < prodWt M B Q x)
    let U := S.image (changePair Q j)
    have hsub : U ⊆ (Dplus I O i j).filter (fun x => ¬connPair Q i j x) := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hx,hp⟩ := Finset.mem_filter.mp hx
      have hn := opp_no_conn hQ hx hp
      exact Finset.mem_filter.mpr ⟨to_same hx hn,fun h => hn ((conn_change Q i j x).mp h)⟩
    have hs0 : ∑ x ∈ Dminus I O i j, prodWt M B Q x = ∑ x ∈ S, prodWt M B Q x := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hx hn
      exact Nat.eq_zero_of_not_pos (fun hp => hn (Finset.mem_filter.mpr ⟨hx,hp⟩))
    have heq : ∑ x ∈ S, prodWt M B Q x = ∑ y ∈ U, prodWt M B Q y := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro x hx
        obtain ⟨_,_,_,_,hj,hj'⟩ := get_opposite (Finset.mem_filter.mp hx).1
        exact (wt_change M B Q j x (mem_dev.mpr (iff_of_true hj' hj))).symm
      · exact fun _ _ _ _ he => (paired Q j).injective he
    rw [hs0,heq]
    exact Finset.sum_le_sum_of_subset hsub

lemma det_sum_ge {p : ℕ} (M B : Finset (Edge p)) (I O : Mask p) (i j : Fin p) :
    let plus := cell M B I O i j true true * cell M B I O i j false false
    let minus := cell M B I O i j true false * cell M B I O i j false true
    (∑ Q ∈ B.powerset, ∑ x ∈ (Dplus I O i j).filter (connPair Q i j),
      prodWt M B Q x) + minus ≤ plus := by
  intro plus minus
  have expand (V : Finset (Mask p × Mask p)) :
      (∑ x ∈ V, mass2 M B x) = ∑ H ∈ B.powerset, ∑ x ∈ V, prodWt M B H x := by
    simp only [mass_expand]
    rw [Finset.sum_comm]
  have hplus : plus = ∑ H ∈ B.powerset, ∑ x ∈ Dplus I O i j, prodWt M B H x := by
    rw [← expand,Dplus,sum_prod]
  have hminus : minus = ∑ H ∈ B.powerset, ∑ x ∈ Dminus I O i j, prodWt M B H x := by
    rw [← expand,Dminus,sum_prod]
  rw [hplus,hminus,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro Q hQ
  have hpart := Finset.sum_filter_add_sum_filter_not (Dplus I O i j) (connPair Q i j) (prodWt M B Q)
  have hle := expand_special M B Q (Finset.mem_powerset.mp hQ) I O i j
  exact (Nat.add_le_add_left hle _).trans_eq hpart

lemma conn_of_core {p : ℕ} (B : Finset (Edge p)) (T : Mask p)
    (i j : Fin p) (hi : i ∈ T) (hj : j ∈ T) (hn : ¬Cut B T i j)
    {Q : Finset (Edge p)} (hQ : core B T ⊆ Q) {x : Mask p × Mask p} (hx : T ⊆ dev x.1 x.2) :
    connPair Q i j x :=
  comp_embed hx (connB_mono hQ (connected_core B T i j hi hj hn)) hj

def forced {p : ℕ} (S : Finset (Edge p)) (T : Mask p) : Finset (Edge p) :=
  S.filter (fun a => a.1 ∈ T ∨ a.2 ∈ T)

def degree {p : ℕ} (M : Finset (Edge p)) (v : Fin p) :=
  (M.filter (fun a => a.1 = v ∨ a.2 = v)).card

lemma forced_card {p : ℕ} {M B : Finset (Edge p)} (T : Mask p) (d : ℕ)
    (hB : B ⊆ M) (hd : ∀ v, degree M v ≤ d) :
    (forced B T).card ≤ d*T.card := by
  classical
  let inc (v : Fin p) := M.filter (fun a => a.1 = v ∨ a.2 = v)
  have hs : forced B T ⊆ T.biUnion inc := by
    intro a ha
    have hh := Finset.mem_filter.mp ha
    apply Finset.mem_biUnion.mpr
    rcases hh.2 with ha' | ha'
    · exact ⟨a.1,ha',by simp [inc,hB hh.1]⟩
    · exact ⟨a.2,ha',by simp [inc,hB hh.1]⟩
  calc
    _ ≤ (T.biUnion inc).card := Finset.card_le_card hs
    _ ≤ ∑ a ∈ T, (inc a).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ T, d := Finset.sum_le_sum (fun a _ => hd a)
    _ = d*T.card := by simp [Nat.mul_comm]

abbrev crossed {p : ℕ} (T : Mask p) (a : Edge p) :=
  (a.1 ∈ T ∧ a.2 ∉ T) ∨ (a.1 ∉ T ∧ a.2 ∈ T)

lemma forcing_edge {p : ℕ} {T : Mask p} (x : Mask p × Mask p)
    (a : Edge p) (ha : a.1 ∈ T ∨ a.2 ∈ T) :
    (ew x.1 a * ew x.2 a) ≤
      (if crossed T a then 4 else 2) *
      (if a.1 ∈ T ∧ a.2 ∈ T then hiWt (corePair T x) a else loWt (corePair T x) a) := by
  classical
  have h1 : a.1 ∈ T → a.1 ∈ dev (corePair T x).1 (corePair T x).2 :=
    fun ha => dev_corePair T x ha
  have h2 : a.2 ∈ T → a.2 ∈ dev (corePair T x).1 (corePair T x).2 :=
    fun ha => dev_corePair T x ha
  by_cases hs : a.1 ∈ T ∧ a.2 ∈ T
  · have he : sameColor (corePair T x).1 a :=
      ⟨fun _ => Finset.mem_union_right _ hs.2,fun _ => Finset.mem_union_right _ hs.1⟩
    have hp : inside (corePair T x) a ∧ sameColor (corePair T x).1 a :=
      ⟨⟨h1 hs.1,h2 hs.2⟩,he⟩
    have hn : ¬ crossed T a := by simp [crossed,hs.1,hs.2]
    rw [if_neg hn,if_pos hs,hiWt,if_pos hp]
    unfold ew
    split <;> split <;> decide
  · have hC : crossed T a := by unfold crossed; tauto
    rw [if_pos hC, if_neg hs,loWt]
    split
    · unfold ew
      split <;> split <;> decide
    · unfold ew
      split <;> split <;> split <;> split <;> decide

lemma forcing_outside {p : ℕ} {T : Mask p} (x : Mask p × Mask p)
    {a : Edge p} (ha : ¬(a.1 ∈ T ∨ a.2 ∈ T)) :
    ∀ Q, extWt Q x a = extWt Q (corePair T x) a := by
  intro Q
  have h1 : a.1 ∉ T := fun h => ha (.inl h)
  have h2 : a.2 ∉ T := fun h => ha (.inr h)
  simp [extWt,hiWt,loWt,inside,mem_dev,sameColor,ew,corePair,h1,h2]

noncomputable def extSum {p : ℕ} (M B : Finset (Edge p)) (I O T : Mask p) (i j : Fin p) :=
  ∑ Q ∈ B.powerset, ∑ x ∈ (Dplus I O i j).filter (connPair Q i j), prodWt M B Q x

def asCore {p : ℕ} (B : Finset (Edge p)) (T : Mask p) (Q : Finset (Edge p)) :=
  Q \ forced B T ∪ core B T

lemma asCore_sub {p : ℕ} {B Q : Finset (Edge p)} {T : Mask p} (hq : Q ⊆ B) :
    asCore B T Q ⊆ B := by
  intro a ha
  rcases Finset.mem_union.mp ha with h | h
  · exact hq (Finset.mem_sdiff.mp h).1
  · exact core_sub B T h

lemma core_kept {p : ℕ} (B : Finset (Edge p)) (T : Mask p) (Q : Finset (Edge p)) :
      core B T ⊆ asCore B T Q := fun _ h => Finset.mem_union_right _ h

  noncomputable def crossSet {p : ℕ} (B : Finset (Edge p)) (T : Mask p) : Finset (Edge p) := by
    classical
    exact B.filter (crossed T)

lemma incidence_bound {p : ℕ} {B M : Finset (Edge p)} (T : Mask p) (d : ℕ)
      (hB : B ⊆ M) (hd : ∀ v, degree M v ≤ d) (hn : ∀ a ∈ M, a.1 ≠ a.2) :
      (crossSet B T).card + 2*(core B T).card ≤ d*T.card := by
    classical
    let L := B.filter fun a => a.1 ∈ T
    let R := B.filter fun a => a.2 ∈ T
    let E := L ∪ R
    have hE : E = forced B T := by ext a; simp [E,L,R,forced,and_or_left]
    have hI : L ∩ R = core B T := by ext a; simp [L,R,core,and_assoc,and_left_comm]
    have hC : crossSet B T = E \ (L ∩ R) := by
      ext a
      simp only [crossSet, Finset.mem_filter, E, Finset.mem_sdiff, Finset.mem_union,
        Finset.mem_inter, L, R, crossed]
      tauto
    have hc : (crossSet B T).card + (L ∩ R).card = E.card := by
      rw [hC]
      exact Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left.trans Finset.subset_union_left)
    have hcr : E.card + (L ∩ R).card = L.card + R.card :=
      Finset.card_union_add_card_inter L R
    have left : L.card = ∑ v ∈ T, (B.filter (fun a => a.1 = v)).card := by
      have hh : L = T.biUnion (fun v => B.filter (fun a => a.1 = v)) := by
        ext a
        simp only [L,Finset.mem_filter,Finset.mem_biUnion]
        exact ⟨fun h => ⟨a.1,h.2,h.1,rfl⟩,fun ⟨v,hv,ha,h'⟩ => ⟨ha,h' ▸ hv⟩⟩
      rw [hh,Finset.card_biUnion]
      intro i _ j _ hij
      exact Finset.disjoint_left.mpr (fun a hi hj =>
        hij ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2))
    have right : R.card = ∑ v ∈ T, (B.filter (fun a => a.2 = v)).card := by
      have hh : R = T.biUnion (fun v => B.filter (fun a => a.2 = v)) := by
        ext a
        simp only [R,Finset.mem_filter,Finset.mem_biUnion]
        exact ⟨fun h => ⟨a.2,h.2,h.1,rfl⟩,fun ⟨v,hv,ha,h'⟩ => ⟨ha,h' ▸ hv⟩⟩
      rw [hh,Finset.card_biUnion]
      intro i _ j _ hij
      exact Finset.disjoint_left.mpr (fun a hi hj =>
        hij ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2))
    have hsum : L.card + R.card ≤ d*T.card := by
      rw [left,right,← Finset.sum_add_distrib]
      calc
        _ ≤ ∑ v ∈ T, d := by
          apply Finset.sum_le_sum
          intro v hv
          have dis : Disjoint (B.filter (fun a => a.1 = v)) (B.filter (fun a => a.2 = v)) := by
            apply Finset.disjoint_left.mpr
            intro a h₁ h₂
            obtain ⟨ha,h₁⟩ := Finset.mem_filter.mp h₁
            exact hn a (hB ha) (h₁.trans (Finset.mem_filter.mp h₂).2.symm)
          rw [← Finset.card_union_of_disjoint dis]
          apply (Finset.card_le_card ?_).trans (hd v)
          intro a ha
          rcases Finset.mem_union.mp ha with h | h
          · exact Finset.mem_filter.mpr ⟨hB (Finset.mem_filter.mp h).1,.inl (Finset.mem_filter.mp h).2⟩
          · exact Finset.mem_filter.mpr ⟨hB (Finset.mem_filter.mp h).1,.inr (Finset.mem_filter.mp h).2⟩
        _ = _ := by simp [Nat.mul_comm]
    rw [hI] at hc hcr
    omega

lemma forcing_sum {p : ℕ} (M B : Finset (Edge p)) (T : Mask p) (x : Mask p × Mask p) :
      mass2 M B x ≤ (4^(crossSet B T).card*2^(core B T).card) *
      ∑ Q ∈ (B \ forced B T).powerset, prodWt M B (Q ∪ core B T) (corePair T x) := by
  classical
  let E := forced B T
  let O := B \ E
  let S := core B T
  let Y := corePair T x
  have hb : E ⊆ B := Finset.filter_subset _ _
  have hs : S ⊆ E := by
    intro a ha
    obtain ⟨hq,hxy⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hq,Or.inl hxy.1⟩
  have hpart : B = E ∪ O := by
    ext a
    change a ∈ B ↔ a ∈ E ∪ (B \ E)
    simp only [Finset.mem_union,Finset.mem_sdiff]
    exact ⟨fun h => by by_cases h' : a ∈ E <;> simp [h,h'],fun h => h.elim (fun ha => hb ha) And.left⟩
  have hdis : Disjoint E O := Finset.disjoint_left.mpr fun a ha hb => (Finset.mem_sdiff.mp hb).2 ha
  have hdom : Disjoint O S := Finset.disjoint_left.mpr fun a ha hb => (Finset.mem_sdiff.mp ha).2 (hs hb)
  have he (Q : Finset (Edge p)) (hQ : Q ⊆ O) :
      ∀ a ∈ E, extWt (Q ∪ S) Y a = if a ∈ S then hiWt Y a else loWt Y a := by
    intro a ha
    have hn : a ∉ Q := fun h => (Finset.mem_sdiff.mp (hQ h)).2 ha
    simp [extWt,hn]
  have ho (Q : Finset (Edge p)) (a : Edge p) (ha : a ∈ O) :
      extWt (Q ∪ S) Y a = extWt Q x a := by
    have hn : a ∉ S := fun h => (Finset.mem_sdiff.mp ha).2 (hs h)
    have hx : ¬(a.1 ∈ T ∨ a.2 ∈ T) := fun h =>
      (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha).1,h⟩)
    have hh : extWt (Q ∪ S) Y a = extWt Q Y a := by simp [extWt,hn]
    exact hh.trans (forcing_outside x hx _).symm
  let A := ∏ a ∈ E, if a ∈ S then hiWt Y a else loWt Y a
  let D := (3^(M.card-B.card))^2
  have hmass : mass2 M B x = D * ((∏ a ∈ E, ew x.1 a * ew x.2 a) *
      (∏ a ∈ O, ew x.1 a * ew x.2 a)) := by
    have hh : mass2 M B x = D * ∏ a ∈ B, (ew x.1 a * ew x.2 a) := by
      rw [Finset.prod_mul_distrib]
      change ((3^(M.card-B.card))*∏ a ∈ B, ew x.1 a) *
        ((3^(M.card-B.card))*∏ a ∈ B, ew x.2 a) = _
      dsimp [D]
      ring
    rw [hh]
    congr 1
    rw [hpart,Finset.prod_union hdis]
  have hd (Q : Finset (Edge p)) (hQ : Q ∈ O.powerset) :
      prodWt M B (Q ∪ S) Y = (D*A) * ∏ a ∈ O, extWt Q x a := by
    unfold prodWt
    change D * (∏ a ∈ B, extWt (Q ∪ S) Y a) = _
    have hh : (∏ a ∈ B, extWt (Q ∪ S) Y a) =
        A * ∏ a ∈ O, extWt Q x a := by
      rw [hpart,Finset.prod_union hdis]
      rw [show (∏ a ∈ E, extWt (Q ∪ S) Y a) = A from
        Finset.prod_congr rfl (he Q (Finset.mem_powerset.mp hQ))]
      rw [show (∏ a ∈ O, extWt (Q ∪ S) Y a) = ∏ a ∈ O, extWt Q x a from
        Finset.prod_congr rfl (ho Q)]
    rw [hh]
    ring
  have hO : ∏ a ∈ O, (ew x.1 a * ew x.2 a) = ∑ Q ∈ O.powerset, ∏ a ∈ O, extWt Q x a := by
    have hh := mass_expand O O x
    have heq : mass2 O O x = ∏ a ∈ O, (ew x.1 a * ew x.2 a) := by
      rw [Finset.prod_mul_distrib]
      change (3^(O.card-O.card)*∏ a ∈ O, ew x.1 a) *
        (3^(O.card-O.card)*∏ a ∈ O, ew x.2 a) = _
      simp
    rw [heq] at hh
    simpa [prodWt] using hh
  have hcross : crossSet B T ⊆ E := by
    intro a ha
    obtain ⟨hb,hh⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hb,hh.elim (fun h => .inl h.1) (fun h => .inr h.2)⟩
  have hcx : E \ crossSet B T = S := by
    ext a
    simp only [Finset.mem_sdiff,E,forced,Finset.mem_filter,crossSet,crossed,S,core]
    tauto
  have hcoeff : (∏ a ∈ E, if crossed T a then (4:ℕ) else 2) =
      4^(crossSet B T).card * 2^S.card := by
    rw [← Finset.prod_filter_mul_prod_filter_not E (crossed T)]
    have h₁ : E.filter (crossed T) = crossSet B T := by
      ext a
      simp only [Finset.mem_filter, E, forced, crossSet]
      unfold crossed
      tauto
    have h₂ : E.filter (fun a => ¬ crossed T a) = S := by
      rw [← hcx]
      ext a
      simp only [Finset.mem_sdiff,Finset.mem_filter]
      unfold crossSet
      simp only [Finset.mem_filter]
      have h : a ∈ E → a ∈ B := fun ha => hb ha
      tauto
    calc
      _ = ((∏ _ ∈ E.filter (crossed T), (4:ℕ)) * ∏ _ ∈ E.filter (fun a => ¬ crossed T a), (2:ℕ)) := by
        congr 1
        · exact Finset.prod_congr rfl (fun a ha => if_pos (Finset.mem_filter.mp ha).2)
        · exact Finset.prod_congr rfl (fun a ha => if_neg (Finset.mem_filter.mp ha).2)
      _ = _ := by rw [h₁,h₂,Finset.prod_const,Finset.prod_const]
  have hsE : ∏ a ∈ E, ew x.1 a * ew x.2 a ≤ (4^(crossSet B T).card*2^S.card) * A := by
    rw [← hcoeff,← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro a ha
    obtain ⟨hmem,hxy⟩ := Finset.mem_filter.mp ha
    have heq : a ∈ S ↔ a.1 ∈ T ∧ a.2 ∈ T := by simp [S,core,hmem]
    simp only [heq]
    exact forcing_edge x a hxy
  rw [hmass]
  have hsum : (∑ Q ∈ O.powerset, prodWt M B (Q ∪ S) Y) =
      (D*A) * ∏ a ∈ O, (ew x.1 a * ew x.2 a) := by
    rw [hO,Finset.mul_sum]
    exact Finset.sum_congr rfl hd
  rw [hsum]
  calc
    _ ≤ D * (((4^(crossSet B T).card*2^S.card)*A) * (∏ a ∈ O, ew x.1 a * ew x.2 a)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hsE)
    _ = _ := by ring

lemma split_bool {α : Type} (S : Finset α) (p : α → Bool) (f : α → ℕ) :
    (∑ a ∈ S.filter (fun a => p a = true), f a) +
      (∑ a ∈ S.filter (fun a => p a = false), f a) = ∑ a ∈ S, f a := by
  have h (x : α) : p x = false ↔ ¬p x = true := by cases p x <;> simp
  rw [show S.filter (fun a => p a = false) = S.filter (fun a => ¬p a = true) by
    ext a; simp only [Finset.mem_filter,h]]
  exact Finset.sum_filter_add_sum_filter_not _ _ _

lemma sum_four {p : ℕ} (M B : Finset (Edge p)) (I O : Mask p) (i j : Fin p) :
    ∑ x ∈ fiber I O, base M B x =
      cell M B I O i j true true + cell M B I O i j false false +
        cell M B I O i j true false + cell M B I O i j false true := by
  let S := fiber I O
  let f := base M B
  let si : Mask p → Bool := fun x => decide (i ∈ x)
  let sj : Mask p → Bool := fun x => decide (j ∈ x)
  have hs (a b : Bool) :
      (S.filter (fun x => si x = a)).filter (fun x => sj x = b) = part I O i j a b := by
    ext x
    simp only [S, Finset.mem_filter, mem_part, si, sj]
    cases a <;> cases b <;> simp [and_assoc]
  have h0 := split_bool S si f
  have ht := split_bool (S.filter fun x => si x = true) sj f
  have hf := split_bool (S.filter fun x => si x = false) sj f
  rw [hs,hs] at ht hf
  change cell M B I O i j true true + cell M B I O i j true false =
    ∑ a ∈ S.filter (fun a => si a = true), f a at ht
  change cell M B I O i j false true + cell M B I O i j false false =
    ∑ a ∈ S.filter (fun a => si a = false), f a at hf
  change _ + _ = ∑ x ∈ fiber I O, base M B x at h0
  omega

lemma forcing_bound {p : ℕ} (M B : Finset (Edge p)) (I O T : Mask p)
    (hsub : T ⊆ free I O) (i j : Fin p) (hi : i ∈ T) (hj : j ∈ T)
    (hn : ¬Cut B T i j) :
    (∑ x ∈ fiber I O, base M B x)^2 ≤
      4^T.card * (4^(crossSet B T).card*2^(core B T).card) * extSum M B I O T i j := by
  classical
  let X := fiber I O ×ˢ fiber I O
  let U := Dplus I O i j
  let Qs := (B \ forced B T).powerset
  let k := fun y : Mask p × Mask p =>
    ∑ Q ∈ Qs, prodWt M B (Q ∪ core B T) y
  have hsum : (∑ x ∈ fiber I O, base M B x)^2 = ∑ x ∈ X, mass2 M B x := by
    rw [pow_two,Finset.sum_mul,Finset.sum_product]
    exact Finset.sum_congr rfl (fun _ _ => by rw [Finset.mul_sum]; rfl)
  have hfirst :
      (∑ x ∈ X, mass2 M B x) ≤
        (4^(crossSet B T).card*2^(core B T).card) * ∑ x ∈ X, k (corePair T x) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    exact forcing_sum M B T x
  let cls := fun (x : Mask p × Mask p) => (corePair T x, (T ∩ x.1,T ∩ x.2))
  let small := T.powerset ×ˢ T.powerset
  have hsp : small.card = 4^T.card := by
    simp only [small,Finset.card_product,Finset.card_powerset]
    rw [← Nat.mul_pow]
  have hinj : Function.Injective cls := by
    intro x y h
    have h₁ := congrArg (fun t => t.1.1) h
    have h₂ := congrArg (fun t => t.1.2) h
    have h₃ := congrArg (fun t => t.2.1) h
    have h₄ := congrArg (fun t => t.2.2) h
    change x.1 ∪ T = y.1 ∪ T at h₁
    change x.2 \ T = y.2 \ T at h₂
    change T ∩ x.1 = T ∩ y.1 at h₃
    change T ∩ x.2 = T ∩ y.2 at h₄
    apply Prod.ext
    · ext a
      have hA := Finset.ext_iff.mp h₁ a
      have hB := Finset.ext_iff.mp h₃ a
      by_cases ha : a ∈ T
      · simpa only [Finset.mem_inter,ha,true_and] using hB
      · simpa only [Finset.mem_union,ha,or_false] using hA
    · ext a
      have hA := Finset.ext_iff.mp h₂ a
      have hB := Finset.ext_iff.mp h₄ a
      by_cases ha : a ∈ T
      · simpa only [Finset.mem_inter,ha,true_and] using hB
      · simpa only [Finset.mem_sdiff,ha,not_false_eq_true,and_true] using hA
  let Y := X.image (corePair T)
  have hmid : ∑ x ∈ X, k (corePair T x) ≤ 4^T.card * ∑ y ∈ Y, k y := by
    have hY : X.image cls ⊆ Y ×ˢ small := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_image.mpr ⟨x,hx,rfl⟩,Finset.mem_product.mpr ?_⟩
      exact ⟨Finset.mem_powerset.mpr Finset.inter_subset_left,Finset.mem_powerset.mpr Finset.inter_subset_left⟩
    have he : (∑ w ∈ X.image cls, k w.1) = ∑ x ∈ X, k (corePair T x) := by
      rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
    rw [← he,← hsp]
    apply (Finset.sum_le_sum_of_subset hY).trans_eq
    rw [Finset.sum_product]
    simp only [Finset.sum_const,nsmul_eq_mul]
    rw [Finset.mul_sum]
    rfl
  have hYsub : Y ⊆ U := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact corePair_good hsub i j hi hj hx
  have hcon (Q : Finset (Edge p)) (y : Mask p × Mask p) (hy : y ∈ Y) :
      connPair (Q ∪ core B T) i j y := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact conn_of_core B T i j hi hj hn (fun a ha => Finset.mem_union_right _ ha) (dev_corePair T x)
  have hlast : (∑ y ∈ Y, k y) ≤ extSum M B I O T i j := by
    dsimp only [k,extSum]
    rw [Finset.sum_comm]
    let im := fun Q : Finset (Edge p) => Q ∪ core B T
    let big := fun H : Finset (Edge p) =>
      ∑ y ∈ U.filter (connPair H i j), prodWt M B H y
    have he (Q : Finset (Edge p)) : ∑ y ∈ Y, prodWt M B (im Q) y ≤ big (im Q) :=
      Finset.sum_le_sum_of_subset (fun y hy => Finset.mem_filter.mpr ⟨hYsub hy,hcon Q y hy⟩)
    have hh : Set.InjOn im ↑Qs := by
      intro a ha b hb hn
      have ha' := Finset.mem_powerset.mp (show a ∈ Qs from ha)
      have hb' := Finset.mem_powerset.mp (show b ∈ Qs from hb)
      have hc : core B T ⊆ forced B T := by
        intro a ha
        obtain ⟨hab,h⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨hab,.inl h.1⟩
      ext u
      have hk := Finset.ext_iff.mp hn u
      have hna (hu : u ∈ a) := (Finset.mem_sdiff.mp (ha' hu)).2
      have hnb (hu : u ∈ b) := (Finset.mem_sdiff.mp (hb' hu)).2
      simp only [im,Finset.mem_union] at hk
      exact ⟨fun hu => (hk.mp (.inl hu)).resolve_right (fun hs => hna hu (hc hs)),
        fun hu => (hk.mpr (.inl hu)).resolve_right (fun hs => hnb hu (hc hs))⟩
    have hsub : Qs.image im ⊆ B.powerset := by
      intro H hH
      obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hH
      have hs := Finset.mem_powerset.mp hQ
      exact Finset.mem_powerset.mpr (Finset.union_subset
        (hs.trans Finset.sdiff_subset) (core_sub B T))
    calc
      _ ≤ ∑ Q ∈ Qs, big (im Q) := Finset.sum_le_sum (fun a _ => he a)
      _ = ∑ H ∈ Qs.image im, big H := (Finset.sum_image hh).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset hsub
  rw [hsum]
  calc
    _ ≤ _ := hfirst
    _ ≤ (4^(crossSet B T).card*2^(core B T).card)*(4^T.card*extSum M B I O T i j) :=
      Nat.mul_le_mul_left _ (hmid.trans (Nat.mul_le_mul_left _ hlast))
    _ = _ := by ring

lemma det_bound_general {p : ℕ} (M B : Finset (Edge p)) (I O T : Mask p)
    (hB : B ⊆ M) (d : ℕ) (hdeg : ∀ v, degree M v ≤ d)
    (hloop : ∀ a ∈ M, a.1 ≠ a.2)
    (hsub : T ⊆ free I O) (i j : Fin p) (hi : i ∈ T) (hj : j ∈ T) (hij : i ≠ j)
    (hn : ¬Cut B T i j) :
    (∑ x ∈ fiber I O, base M B x)^2 ≤
      2^T.card * (1+2^d)^(2*T.card) *
      (cell M B I O i j true true * cell M B I O i j false false -
        cell M B I O i j true false * cell M B I O i j false true) := by
  classical
  let S := T.filter (fun v => ∃ a ∈ core B T, a.1 = v ∨ a.2 = v)
  have hS : S ⊆ T := Finset.filter_subset _ _
  have hne (v w : Fin p) (hv : v ∈ T) (hw : w ∈ T) (hvw : v ≠ w)
      (hc : ¬Cut B T v w) : v ∈ S := by
    apply Finset.mem_filter.mpr
    refine ⟨hv,?_⟩
    by_contra hf
    apply hc
    refine ⟨{v},by simpa using hv,by simp,by simpa using hvw.symm,?_⟩
    intro a ha h₁ h₂
    have hm : a ∈ core B T := Finset.mem_filter.mpr ⟨ha,h₁,h₂⟩
    have hn₁ : a.1 ≠ v := fun h => hf ⟨a,hm,Or.inl h⟩
    have hn₂ : a.2 ≠ v := fun h => hf ⟨a,hm,Or.inr h⟩
    simp [hn₁,hn₂]
  have hnrev : ¬Cut B T j i := by
    rintro ⟨U,hU,hu,hu',hcl⟩
    have hd := closed_comp (B:=B) ⟨hU,hcl⟩
    exact hn ⟨T \ U,hd.1,Finset.mem_sdiff.mpr ⟨hi,hu'⟩,
      fun h => (Finset.mem_sdiff.mp h).2 hu,hd.2⟩
  have hiS := hne i j hi hj hij hn
  have hjS := hne j i hj hi hij.symm hnrev
  have hr : core B S = core B T := by
    ext a
    constructor
    · intro ha
      obtain ⟨he,h₁,h₂⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨he, hS h₁,hS h₂⟩
    · intro ha
      obtain ⟨he,h₁,h₂⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨he,Finset.mem_filter.mpr ⟨h₁,a,ha,Or.inl rfl⟩,
        Finset.mem_filter.mpr ⟨h₂,a,ha,Or.inr rfl⟩⟩
  have hnS : ¬Cut B S i j := by
    rintro ⟨U,hU,hui,huj,hc⟩
    apply hn
    refine ⟨U,hU.trans hS,hui,huj,?_⟩
    intro a ha h₁ h₂
    have h : a ∈ core B S := by rw [hr]; exact Finset.mem_filter.mpr ⟨ha,h₁,h₂⟩
    exact hc a ha (Finset.mem_filter.mp h).2.1 (Finset.mem_filter.mp h).2.2
  have h₁ := forcing_bound M B I O S (hS.trans hsub) i j hiS hjS hnS
  have h₂ := det_sum_ge M B I O i j
  change extSum M B I O S i j +
    cell M B I O i j true false * cell M B I O i j false true ≤
    cell M B I O i j true true * cell M B I O i j false false at h₂
  let t := S.card
  have htc : t ≤ 2*(core B S).card := by
    have he : S ⊆ (core B S).biUnion (fun a => {a.1,a.2}) := by
      intro v hv
      obtain ⟨_,a,ha,hv'⟩ := Finset.mem_filter.mp hv
      rw [← hr] at ha
      refine Finset.mem_biUnion.mpr ⟨a,ha,?_⟩
      rcases hv' with rfl | rfl <;> simp
    calc
      _ ≤ ((core B S).biUnion fun a => {a.1,a.2}).card := Finset.card_le_card he
      _ ≤ ∑ a ∈ core B S, ({a.1,a.2} : Mask p).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ core B S, 2 := Finset.sum_le_sum (fun a _ => Finset.card_le_two)
      _ = _ := by simp [Nat.mul_comm]
  have h₃ : 4^t * (4^(crossSet B S).card*2^(core B S).card) ≤
      2^t*(1+2^d)^(2*t) := by
    have hinc := incidence_bound S d hB hdeg hloop
    have hle : 2*t+2*(crossSet B S).card+(core B S).card ≤ t+2*(d*t) := by
      dsimp only [t] at *
      omega
    calc
      _ = 2^(2*t+2*(crossSet B S).card+(core B S).card) := by
        rw [pow_add,pow_add,pow_mul,pow_mul]
        norm_num
        ring
      _ ≤ 2^(t+2*(d*t)) := Nat.pow_le_pow_right (by decide) hle
      _ ≤ _ := by
        rw [pow_add,show 2^(2*(d*t))=(2^d)^(2*t) by rw [← pow_mul]; congr 1; ring]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have ht : t ≤ T.card := Finset.card_le_card hS
  have h₄ : 2^t*(1+2^d)^(2*t) ≤ 2^T.card*(1+2^d)^(2*T.card) :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ht)
      (Nat.pow_le_pow_right (by positivity) (by omega))
  exact h₁.trans (Nat.mul_le_mul (h₃.trans h₄) (by omega))

lemma cell_pos {p : ℕ} (M B : Finset (Edge p)) (I O : Mask p)
    (i j : Fin p) (hi : i ∈ free I O) (hj : j ∈ free I O) (hij : i ≠ j)
    (hIO : Disjoint I O) (s t : Bool) : 0 < cell M B I O i j s t := by
  let X := I ∪ (if s then {i} else ∅) ∪ (if t then {j} else ∅)
  have hiI := (free_in.mp hi).1
  have hjI := (free_in.mp hj).1
  have hiO := (free_in.mp hi).2
  have hjO := (free_in.mp hj).2
  have hn : X ∈ part I O i j s t := by
    apply mem_part.mpr
    have hp : X ∈ fiber I O := by
      apply mem_fiber.mpr
      refine ⟨fun a ha => Finset.mem_union_left _ (Finset.mem_union_left _ ha), ?_⟩
      apply Finset.disjoint_left.mpr
      intro a ha hb
      rcases Finset.mem_union.mp hb with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact Finset.disjoint_left.mp hIO h ha
        · cases s
          · simp at h
          · have hh : a = i := by simpa using h
            exact hiO (hh ▸ ha)
      · cases t
        · simp at h
        · have hh : a = j := by simpa using h
          exact hjO (hh ▸ ha)
    refine ⟨hp, ?_, ?_⟩ <;>
      cases s <;> cases t <;> simp [X, hiI, hjI, hij, hij.symm]
  exact (base_pos M B X).trans_le (Finset.single_le_sum (fun a _ => Nat.zero_le _) hn)

lemma edge_mult {p : ℕ} {M F : Finset (Edge p)} (hF : F ⊆ M) {e : Edge p}
    (he : e ∈ F) (I O : Mask p) (s t : Bool) :
    3 * cell M F I O e.1 e.2 s t =
      (if s=t then 4 else 2) * cell M (F.erase e) I O e.1 e.2 s t := by
  unfold cell
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro X hX
  obtain ⟨_,h₁,h₂⟩ := mem_part.mp hX
  have hew : ew X e = if s=t then 4 else 2 := by
    cases s <;> cases t <;> simp only [Bool.false_eq_true,iff_false,iff_true] at h₁ h₂ <;>
      by_cases hx : e.1 ∈ X <;> by_cases hy : e.2 ∈ X <;> simp_all [ew]
  have hcard := Finset.card_le_card hF
  have hc := Finset.card_erase_of_mem he
  have hf : F.card > 0 := Finset.card_pos.mpr ⟨e,he⟩
  have hn : M.card-(F.erase e).card = (M.card-F.card)+1 := by omega
  have h₃ : active F X = ew X e * active (F.erase e) X := by
    change (∏ a ∈ F, ew X a) = _
    exact (Finset.mul_prod_erase _ _ he).symm
  unfold base
  rw [hn,pow_succ,h₃,← hew]
  ring

def same {p : ℕ} (M B : Finset (Edge p)) (I O : Mask p) (e : Edge p) :=
  cell M B I O e.1 e.2 true true * cell M B I O e.1 e.2 false false

def opp {p : ℕ} (M B : Finset (Edge p)) (I O : Mask p) (e : Edge p) :=
  cell M B I O e.1 e.2 true false * cell M B I O e.1 e.2 false true

def factor {p : ℕ} (F : Finset (Edge p)) (e : Edge p) : ℕ := if e ∈ F then 4 else 1

lemma scale_factor {p : ℕ} {M F : Finset (Edge p)} (hF : F ⊆ M)
    (I O : Mask p) (e : Edge p) :
    (factor F e * opp M F I O e ≤ same M F I O e ↔
      opp M (F.erase e) I O e ≤ same M (F.erase e) I O e) ∧
    (same M F I O e = factor F e * opp M F I O e ↔
      same M (F.erase e) I O e = opp M (F.erase e) I O e) := by
  by_cases he : e ∈ F
  · have ha := edge_mult hF he I O true true
    have hb := edge_mult hF he I O false false
    have hc := edge_mult hF he I O true false
    have hd := edge_mult hF he I O false true
    simp only [ite_true, Bool.false_eq_true, Bool.true_eq_false, ite_false] at ha hb hc hd
    have hS : 9 * same M F I O e = 16 * same M (F.erase e) I O e := by
      unfold same
      calc
        _ = (3*cell M F I O e.1 e.2 true true)*(3*cell M F I O e.1 e.2 false false) := by ring
        _ = _ := by rw [ha,hb]; ring
    have hO : 9 * opp M F I O e = 4 * opp M (F.erase e) I O e := by
      unfold opp
      calc
        _ = (3*cell M F I O e.1 e.2 true false)*(3*cell M F I O e.1 e.2 false true) := by ring
        _ = _ := by rw [hc,hd]; ring
    rw [factor, if_pos he]
    exact ⟨⟨fun h => by omega,fun h => by omega⟩,⟨fun h => by omega,fun h => by omega⟩⟩
  · simp [factor,he,Finset.erase_eq_of_notMem he]

lemma read_ratio {p : ℕ} (M F : Finset (Edge p)) (I O : Mask p) (e : Edge p)
    (hIO : Disjoint I O) (hi : e.1 ∈ free I O) (hj : e.2 ∈ free I O) (hij : e.1 ≠ e.2)
    (heq : same M F I O e = factor F e*opp M F I O e) (y : Bool → Bool → ℚ)
    (hY : ∀ i j, (6:ℚ)/7*(cell M F I O e.1 e.2 i j : ℚ) ≤ y i j ∧
      y i j ≤ (7:ℚ)/6*(cell M F I O e.1 e.2 i j : ℚ)) :
    e ∈ F ↔ 2*y true false*y false true < y true true*y false false := by
  have hpos (s t : Bool) : (0:ℚ) < (cell M F I O e.1 e.2 s t : ℚ) := by
    exact_mod_cast cell_pos M F I O e.1 e.2 hi hj hij hIO s t
  have hl (s t u v : Bool) :
      (36:ℚ)/49*(cell M F I O e.1 e.2 s t)*(cell M F I O e.1 e.2 u v) ≤ y s t * y u v := by
    have hh := mul_le_mul (hY s t).1 (hY u v).1
      (by have := hpos u v; positivity) (by linarith [(hY s t).1,hpos s t])
    linarith
  have hu (s t u v : Bool) :
      y s t * y u v ≤ (49:ℚ)/36*(cell M F I O e.1 e.2 s t)*(cell M F I O e.1 e.2 u v) := by
    have hh := mul_le_mul (hY s t).2 (hY u v).2
      (by linarith [(hY u v).1,hpos u v]) (by have := hpos s t; positivity)
    linarith
  have hO : (0:ℚ) < (cell M F I O e.1 e.2 true false) * (cell M F I O e.1 e.2 false true) :=
    mul_pos (hpos _ _) (hpos _ _)
  have hq : (cell M F I O e.1 e.2 true true : ℚ) * (cell M F I O e.1 e.2 false false : ℚ) =
      (factor F e : ℚ)*(cell M F I O e.1 e.2 true false : ℚ)*(cell M F I O e.1 e.2 false true : ℚ) := by
    have h' := congrArg (fun a : ℕ => (a:ℚ)) heq
    push_cast [same,opp] at h'
    simpa only [mul_assoc] using h'
  by_cases h : e ∈ F
  · simp only [h,true_iff,factor,ite_true,Nat.cast_ofNat] at hq ⊢
    linarith [hl true true false false, hu true false false true]
  · simp only [h,false_iff,factor,ite_false,Nat.cast_one,one_mul] at hq ⊢
    linarith [hu true true false false, hl true false false true]

end PEqualNP.Outside.L_lib_1866_aux

theorem PEqualNP.Outside.L_lib_1866 :
      letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (p d : Nat),
  let V := Fin p
  let Edge := V × V
  let Mask := Finset V
  let edges := (Finset.univ : Finset Edge).filter (fun e => e.1 < e.2)
  ∀ M ⊆ edges, (∀ v : V, (M.filter (fun e => e.1 = v ∨ e.2 = v)).card ≤ d) →
  ∀ F ⊆ M, ∀ e ∈ M, ∀ I O : Mask, Disjoint I O →
  let free := (Finset.univ : Mask) \ (I ∪ O)
  e.1 ∈ free → e.2 ∈ free →
  let mass : Finset Edge → Mask → Nat := fun (B : Finset Edge) (X : Mask) =>
    3^(M.card-B.card) * B.prod (fun a => if (a.1 ∈ X ↔ a.2 ∈ X) then 4 else 2)
  let cell : Finset Edge → Bool → Bool → Nat := fun (B : Finset Edge) (i j : Bool) =>
    (Finset.univ.filter (fun X : Mask => I ⊆ X ∧ Disjoint O X ∧
      (e.1 ∈ X ↔ i = true) ∧ (e.2 ∈ X ↔ j = true))).sum (mass B)
  let same := fun B => cell B true true * cell B false false
  let opp := fun B => cell B true false * cell B false true
  let R := F.erase e
  let cut := fun (T : Mask) => ∃ U ⊆ T, e.1 ∈ U ∧ e.2 ∉ U ∧
    ∀ a ∈ R, a.1 ∈ T → a.2 ∈ T → (a.1 ∈ U ↔ a.2 ∈ U)
  let factor : Nat := if e ∈ F then 4 else 1
  let Z := cell R true true + cell R false false + cell R true false + cell R false true
  factor * opp F ≤ same F ∧
  (same F = factor * opp F ↔ cut free) ∧
  (∀ T ⊆ free, e.1 ∈ T → e.2 ∈ T → ¬cut T →
    Z^2 ≤ 2^T.card * (1+2^d)^(2*T.card) * (same R - opp R)) ∧
  (cut free → ∀ y : Bool → Bool → ℚ,
    (∀ i j, (6 : ℚ)/7 * (cell F i j : ℚ) ≤ y i j ∧
      y i j ≤ (7 : ℚ)/6 * (cell F i j : ℚ)) →
    (e ∈ F ↔ 2*y true false*y false true < y true true*y false false)) := by
  open PEqualNP.Outside.L_lib_1866_aux in
  intro p d V Edge Mask edges M hM hdeg F hF e he I O hIO ff h₁ h₂ mc ce sa op R cut fc Z
  classical
  have diff_eq {α : Type} (s t : Finset α) (a b : DecidableEq α) :
      @SDiff.sdiff (Finset α) (@Finset.instSDiff α a) s t =
        @SDiff.sdiff (Finset α) (@Finset.instSDiff α b) s t := by
    rw [show a=b from Subsingleton.elim _ _]
  have hff : ff = free I O := by
    let k : DecidableEq V := fun a b => Classical.propDecidable (a=b)
    let l : DecidableEq V := instDecidableEqFin p
    let mk (d : DecidableEq V) : Mask :=
      letI := d
      Finset.univ \ (I ∪ O)
    change mk k = mk l
    exact congrArg mk (Subsingleton.elim _ _)
  have hErase : R = F.erase e := by
    ext a
    dsimp only [R]
    exact (@Finset.mem_erase Edge (fun u v => Classical.propDecidable (u=v)) a e F).trans
      (@Finset.mem_erase Edge _ a e F).symm
  have himp (a : Edge) : a ∈ M → a.1 < a.2 := by
    intro ha
    have h : a ∈ edges := hM ha
    exact (@Finset.mem_filter Edge (fun a => a.1 < a.2)
      (fun _ => Classical.propDecidable _) Finset.univ a).mp h |>.2
  have hij : e.1 ≠ e.2 := ne_of_lt (himp e he)
  have hfr : e.1 ∈ free I O := hff ▸ h₁
  have hfr' : e.2 ∈ free I O := hff ▸ h₂
  have hm (B : Finset Edge) (X : Mask) : mc B X = base M B X := by
    unfold base active
    dsimp only [mc]
    congr 1
    apply Finset.prod_congr rfl
    intro a ha
    split <;> rfl
  have hc (B : Finset Edge) (i j : Bool) : ce B i j = cell M B I O e.1 e.2 i j := by
    dsimp only [ce]
    unfold cell
    apply Finset.sum_congr
    · ext X
      refine (@Finset.mem_filter Mask
        (fun X => I ⊆ X ∧ Disjoint O X ∧ (e.1 ∈ X ↔ i = true) ∧ (e.2 ∈ X ↔ j = true))
        (fun _ => Classical.propDecidable _) Finset.univ X).trans ?_
      rw [mem_part,mem_fiber]
      exact ⟨fun h => ⟨⟨h.2.1,h.2.2.1⟩,h.2.2.2⟩,fun h => ⟨Finset.mem_univ _,h.1.1,h.1.2,h.2⟩⟩
    · intro X _
      exact hm B X
  have hs (B : Finset Edge) : sa B = same M B I O e := by
    dsimp only [sa,same]
    rw [hc,hc]
  have ho (B : Finset Edge) : op B = opp M B I O e := by
    dsimp only [op,opp]
    rw [hc,hc]
  have hcut (T : Mask) : cut T ↔ Cut R T e.1 e.2 := Iff.rfl
  have hfac : fc = factor F e := by
    dsimp only [fc,factor]
    by_cases he : e ∈ F
    · rw [if_pos he,if_pos he]
    · rw [if_neg he,if_neg he]
  have hdeg' (v : V) : degree M v ≤ d := by
    have hf : (M.filter (fun a : Edge => a.1 = v ∨ a.2 = v)).card = degree M v := rfl
    have h := hdeg v
    have heq : (@Finset.filter Edge (fun a => a.1 = v ∨ a.2 = v)
        (fun _ => Classical.propDecidable _) M) =
        (M.filter (fun a : Edge => a.1 = v ∨ a.2 = v)) := by
      ext a
      exact (@Finset.mem_filter Edge (fun a => a.1 = v ∨ a.2 = v)
        (fun _ => Classical.propDecidable _) M a).trans
        (@Finset.mem_filter Edge (fun a => a.1 = v ∨ a.2 = v) _ M a).symm
    change (@Finset.filter Edge (fun a => a.1 = v ∨ a.2 = v)
        (fun _ => Classical.propDecidable _) M).card ≤ d at h
    rwa [heq,hf] at h
  have hB : R ⊆ M := by
    rw [hErase]
    exact (Finset.erase_subset _ _).trans hF
  have hscale := scale_factor hF I O e
  rw [← hErase] at hscale
  have hz : Z = ∑ x ∈ fiber I O, base M R x := by
    dsimp only [Z]
    rw [hc,hc,hc,hc]
    exact (sum_four M R I O e.1 e.2).symm
  have hd (T : Mask) (ht : T ⊆ free I O) (hi : e.1 ∈ T) (hj : e.2 ∈ T)
      (hn : ¬Cut R T e.1 e.2) :=
    det_bound_general M R I O T hB d hdeg' (fun a ha => ne_of_lt (himp a ha))
      ht e.1 e.2 hi hj hij hn
  have hle : opp M R I O e ≤ same M R I O e := by
    have h := det_sum_ge M R I O e.1 e.2
    exact le_trans (Nat.le_add_left _ _) h
  have heq : same M R I O e = opp M R I O e ↔ Cut R (free I O) e.1 e.2 := by
    constructor
    · intro h
      by_contra hn
      have hh := hd (free I O) (fun _ h => h) hfr hfr' hn
      change _ ≤ _ * (same M R I O e - opp M R I O e) at hh
      rw [h,Nat.sub_self,Nat.mul_zero] at hh
      have hp : 0 < ∑ X ∈ fiber I O, base M R X := by
        have he : I ∈ fiber I O := mem_fiber.mpr ⟨fun _ h => h,hIO.symm⟩
        exact (base_pos M R I).trans_le (Finset.single_le_sum (fun a _ => Nat.zero_le _) he)
      exact (not_lt_of_ge hh) (by positivity)
    · exact cut_eq M R I O e.1 e.2
  refine ⟨?_,?_,?_,?_⟩
  · rw [hfac,ho,hs]
    exact hscale.1.mpr hle
  · rw [hfac,ho,hs,hscale.2,heq,hff,hcut]
  · intro T ht hi hj hn
    rw [hz,hs,ho]
    exact hd T (hff ▸ ht) hi hj (fun h => hn ((hcut T).mpr h))
  · intro h y hy
    have hh := (hcut ff).mp h
    rw [hff] at hh
    apply read_ratio M F I O e hIO hfr hfr' hij (hscale.2.mpr (heq.mpr hh)) y
    intro i j
    simpa only [hc] using hy i j
