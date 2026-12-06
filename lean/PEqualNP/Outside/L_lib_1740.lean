import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1740_aux

open Finset Function

section Cube

variable {m : Nat}
abbrev V (m : Nat) := Fin m → Fin 3
def u (e : Fin m) : V m := Pi.single e 1
def inc (x : V m) (j : Fin m) : V m := Function.update x j (x j+1)
def proper (c : V m → Fin 3) := ∀ x j, c x≠c (inc x j)

theorem three (a b c d : Fin 3) :
    a≠b → b≠c → c≠a → d≠b → d≠c → d=a := by revert a b c d; decide

theorem signed (a : Fin 3) (h : a≠0) : a=1 ∨ a=2 := by
  revert a
  decide

theorem twice_inc (x : V m) (j : Fin m) : inc (inc (inc x j) j) j=x := by
  funext i
  by_cases h : i=j
  · subst i
    have he (a : Fin 3) : a+1+1+1=a := by revert a; decide
    simpa only [inc,update_self] using he (x j)
  · simp [inc,update_of_ne h]

theorem inc_comm (x : V m) (i j : Fin m) (h : i≠j) :
    inc (inc x i) j = inc (inc x j) i := by
  simp only [inc,update_of_ne h,update_of_ne h.symm]
  exact update_comm h (x i+1) (x j+1) x

theorem complete_line {c : V m → Fin 3} (p : proper c) (x : V m) (j : Fin m) :
    c (inc (inc x j) j) ≠ c x := by
  have h := p (inc (inc x j) j) j
  rwa [twice_inc] at h

theorem sum_line {c : V m → Fin 3} (p : proper c) (x : V m) (j : Fin m) :
    c x+c (inc x j)+c (inc (inc x j) j)=0 := by
  have he : ∀ a b d : Fin 3, a≠b → b≠d → d≠a → a+b+d=0 := by decide
  exact he _ _ _ (p x j) (p (inc x j) j) (complete_line p x j)

theorem six_colors (a b c d e f : Fin 3)
    (ab : a≠b) (ac : a≠c) (bd : b≠d) (cd : c≠d) (ae : a≠e) (be : b≠e)
    (cf : c≠f) (df : d≠f) (ef : e≠f) :
    d-c=b-a := by
  by_cases bc : b=c
  · subst c
    have da : d≠a := by
      intro h
      subst d
      exact ef (three e a b f (Ne.symm ae) ab be (Ne.symm df) (Ne.symm cf)).symm
    have h : ∀ a b d : Fin 3, a≠b → b≠d → d≠a → d-b=b-a := by decide
    exact h _ _ _ ab bd da
  · have eq := three a b c d ab bc (Ne.symm ac) (Ne.symm bd) (Ne.symm cd)
    subst d
    have h : ∀ a b c : Fin 3, a≠b → b≠c → a≠c → a-c=b-a := by decide
    exact h _ _ _ ab bc ac

theorem grid_affine (f : Fin 3 → Fin 3 → Fin 3)
    (h : ∀ a b, f a b≠f (a+1) b)
    (v : ∀ a b, f a b≠f a (b+1)) :
    f 1 1 - f 0 1 = f 1 0 - f 0 0 :=
  six_colors _ _ _ _ _ _ (h 0 0) (v 0 0) (v 1 0) (h 0 1)
    (h 2 0).symm (h 1 0) (h 2 1).symm (h 1 1) (v 2 0)

theorem it (x : V m) (i : Fin m) (a : Fin 3) :
    inc (update x i a) i=update x i (a+1) := by
  simp [inc,update_idem]

theorem cross (x : V m) (i j : Fin m) (h : i≠j) (a : Fin 3) :
    inc (update x i a) j=update (inc x j) i a := by
  unfold inc
  rw [update_of_ne h.symm, update_comm h]

def slope (c : V m → Fin 3) (i : Fin m) (x : V m) := c (inc x i)-c x

theorem slope_const {c : V m → Fin 3} (p : proper c) (x : V m) (i j : Fin m) :
    slope c i (inc x j)=slope c i x := by
  by_cases ij : i=j
  · subst j
    have h₁ := p x i
    have h₂ := p (inc x i) i
    have h₃ := complete_line p x i
    have k : ∀ a b d : Fin 3, a≠b → b≠d → d≠a → d-b=b-a := by decide
    exact k _ _ _ h₁ h₂ h₃
  · let f (a b : Fin 3) := c (update (update x i (x i+a)) j (x j+b))
    have e₁ (a b : Fin 3) :
        inc (update (update x i (x i+a)) j (x j+b)) i =
          update (update x i (x i+(a+1))) j (x j+b) := by
      rw [cross _ j i (Ne.symm ij),it,add_assoc]
    have e₂ (a b : Fin 3) :
        inc (update (update x i (x i+a)) j (x j+b)) j =
          update (update x i (x i+a)) j (x j+(b+1)) := by
      rw [it,add_assoc]
    have h₁ : ∀ a b, f a b≠f (a+1) b := fun a b => by
      simpa only [f,e₁] using p (update (update x i (x i+a)) j (x j+b)) i
    have h₂ : ∀ a b, f a b≠f a (b+1) := fun a b => by
      simpa only [f,e₂] using p (update (update x i (x i+a)) j (x j+b)) j
    have h := grid_affine f h₁ h₂
    have same : update (update x j (x j+1)) i (x i) = update x j (x j+1) := by
      have he := update_eq_self i (update x j (x j+1))
      rwa [update_of_ne ij] at he
    simpa [f,slope,inc,update_of_ne ij,update_self,update_idem,update_comm ij,same] using h

theorem coordinate_walk {x y : V m} (f : V m → Prop) (h : f x)
    (step : ∀ x j, f x → f (inc x j)) : f y := by
  classical
  have replace (q : V m) (hq : f q) (j : Fin m) (v : Fin 3) : f (update q j v) := by
    have e : ∀ a b : Fin 3, b=a ∨ b=a+1 ∨ b=a+1+1 := by decide
    rcases e (q j) v with rfl|rfl|rfl
    · simpa using hq
    · exact step _ _ hq
    · simpa [it,inc] using step _ j (step _ j hq)
  have k (S : Finset (Fin m)) : f (fun i => if i∈S then y i else x i) := by
    induction S using Finset.induction_on with
    | empty => simpa using h
    | @insert j S hn ih =>
      convert replace _ ih j (y j) using 1
      funext i
      by_cases he : i=j <;> simp [he,update_of_ne]
  simpa using k univ

def form (a : Fin m → Fin 3) (x : V m) := ∑ j : Fin m, a j*x j

theorem dot_inc (a : Fin m → Fin 3) (x : V m) (i : Fin m) :
    form a (inc x i)=form a x+a i := by
  classical
  unfold form
  have e (j : Fin m) : a j*inc x i j = a j*x j+(if j=i then a j else 0) := by
    by_cases he : j=i
    · subst j
      simp [inc,mul_add]
    · simp [inc,update_of_ne he,he]
  simp_rw [e,sum_add_distrib]
  simp

theorem affine {c : V m → Fin 3} (zero : c 0=0) (p : proper c) :
    ∀ x, c x = form (fun i => c (u i)) x := by
  have equal (i : Fin m) (x : V m) : slope c i x=c (u i) := by
    apply coordinate_walk (x := (0 : V m)) (y := x) (f := fun x => slope c i x=c (u i))
    · have eq : inc (0 : V m) i=u i := by
        funext j
        by_cases h : j=i <;> simp [inc,u,Pi.single_apply,h,update_of_ne]
      simp [slope,zero,eq]
    · intro x j h
      rw [slope_const p x i j,h]
  intro x
  apply coordinate_walk (x := (0 : V m)) (y := x) (f := fun x => c x = form (fun i => c (u i)) x)
  · simp [form,zero]
  · intro y i h
    rw [dot_inc,← h]
    exact sub_eq_iff_eq_add'.mp (equal i y)

def sg (b : Bool) : Fin 3 := if b then 1 else 2
def expression (a : Fin m → Bool) : V m → Fin 3 := form (fun i => sg (a i))

theorem sg_ne (b : Bool) : sg b≠0 := by cases b <;> decide
theorem sg_one (b : Bool) : sg b=1 ↔ b=true := by cases b <;> decide
theorem form_unit (a : Fin m → Fin 3) (i : Fin m) : form a (u i) = a i := by
  classical unfold form u; simp [Pi.single_apply,mul_ite]

theorem expr_proper (a : Fin m → Bool) : proper (expression a) := by
  intro x j h
  have he := dot_inc (fun i => sg (a i)) x j
  change form _ x = form _ (inc x j) at h
  rw [he] at h
  exact sg_ne _ (add_left_cancel (h.symm.trans (add_zero _).symm))

theorem c_eq (c : V m → Fin 3) (zero : c 0=0) (p : proper c) :
    expression (fun e => decide (c (u e)=1)) = c := by
  funext x
  rw [affine zero p x]
  unfold expression
  congr 1
  funext e
  have e₀ : c (u e)≠0 := by
    have h := p 0 e
    have eq : inc (0 : V m) e=u e := by
      funext j
      by_cases h : j=e <;> simp [inc,u,Pi.single_apply,h,update_of_ne]
    exact (zero ▸ eq ▸ h).symm
  rcases signed _ e₀ with h|h <;> simp [sg,h]

end Cube

section Host

variable {q : ℕ}

def Adj (x y : V q) : Prop := (Finset.univ.filter (fun j => x j≠y j)).card=1

def active (x : V q) : Finset (Fin q) := Finset.univ.filter (fun i => x i≠0)

def point (i : Fin q) (a : Fin 3) : V q := Pi.single i a

lemma adj_spec (x y : V q) : Adj x y ↔
    ∃ i : Fin q, x i≠y i ∧ ∀ j≠i, x j=y j := by
  unfold Adj
  constructor
  · intro h
    obtain ⟨i,e⟩ := Finset.card_eq_one.mp h
    have h₁ : i∈Finset.univ.filter (fun j => x j≠y j) := e.symm ▸ Finset.mem_singleton_self _
    refine ⟨i,(Finset.mem_filter.mp h₁).2,?_⟩
    intro j hj
    by_contra h
    exact hj (Finset.mem_singleton.mp (e ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  · rintro ⟨i,hd,he⟩
    have eq : (Finset.univ.filter (fun j => x j≠y j))={i} := by
      ext j
      by_cases h : j=i
      · simp [h,hd]
      · simp [h,he j h]
    simp [eq]

lemma inc_adj (x : V q) (i : Fin q) : Adj x (inc x i) := by
  apply (adj_spec _ _).mpr
  refine ⟨i,?_,fun j hj => by simp [inc,Function.update_of_ne hj]⟩
  have e (x : Fin 3) : x≠x+1 := by revert x; decide
  simpa [inc] using e (x i)

lemma proper_iff_adj (f : V q→Fin 3) :
    proper f ↔ ∀ x y, Adj x y → f x≠f y := by
  constructor
  · intro h x y hy
    obtain ⟨i,hi,he⟩ := (adj_spec _ _).mp hy
    have choice (a b : Fin 3) : a≠b → b=a+1 ∨ b=a+1+1 := by revert a b; decide
    rcases choice _ _ hi with ha | ha
    · have eq : y=inc x i := by
        funext j
        by_cases hj : j=i
        · subst j; simpa [inc] using ha
        · simpa [inc,Function.update_of_ne hj] using (he j hj).symm
      rw [eq]
      exact h x i
    · have eq : y=inc (inc x i) i := by
        funext j
        by_cases hj : j=i
        · subst j; simpa [inc] using ha
        · simpa [inc,Function.update_of_ne hj] using (he j hj).symm
      rw [eq]
      exact (complete_line h x i).symm
  · exact fun h x i => h x (inc x i) (inc_adj x i)

lemma pt_add_adj (x : V q) (i : Fin q) {a b : Fin 3} (h : a≠b) :
    Adj (x+point i a) (x+point i b) := by
  apply (adj_spec _ _).mpr
  refine ⟨i,?_ ,?_⟩
  · simpa [point] using h
  · intro j hj
    simp [point,Pi.single_apply,hj]

lemma form_add (s : Fin q→Fin 3) (x y : V q) : form s (x+y)=form s x+form s y := by
  simp [form,mul_add,Finset.sum_add_distrib]

lemma form_point (s : Fin q→Fin 3) (i : Fin q) (a : Fin 3) :
    form s (point i a)=s i*a := by
  unfold form point
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro j _ h
    simp [Pi.single_apply,h]

def axes (q : ℕ) : Finset (V q) :=
  insert 0 ((Finset.univ : Finset (Fin q×Fin 2)).image
    (fun e => point e.1 (if e.2=0 then 1 else 2)))

lemma axes_zero (q : ℕ) : (0 : V q)∈axes q := Finset.mem_insert_self _ _

lemma axes_point (i : Fin q) (a : Fin 3) : point i a∈axes q := by
  by_cases he : a=0
  · have eq : point i a=0 := by simp [he,point]
    exact eq.symm ▸ axes_zero q
  rcases signed a he with rfl | rfl
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i,0),Finset.mem_univ _,by simp⟩)
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i,1),Finset.mem_univ _,by simp⟩)

lemma axes_card (q : ℕ) : (axes q).card ≤ 1+2*q := by
  unfold axes
  have h := Finset.card_image_le (s:=(Finset.univ : Finset (Fin q×Fin 2)))
    (f:=fun e => point e.1 (if e.2=0 then 1 else 2))
  have h' := Finset.card_insert_le (0 : V q)
    ((Finset.univ : Finset (Fin q×Fin 2)).image (fun e => point e.1 (if e.2=0 then 1 else 2)))
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin] at h
  omega

def ProperOn (U : Finset (V q)) (f : V q→Fin 3) : Prop :=
  ∀ x∈U, ∀ y∈U, Adj x y → f x≠f y

lemma properOn_mono {U W : Finset (V q)} {f : V q→Fin 3} (h : U⊆W) (hf : ProperOn W f) :
    ProperOn U f := fun x hx y hy => hf x (h hx) y (h hy)

def guess (f : V q→Fin 3) (x : V q) : Fin 3 :=
  f 0 + form (fun i => f (point i 1)-f 0) x

lemma guess_zero (f : V q→Fin 3) : guess f 0=f 0 := by simp [guess,form]

lemma guess_axis {f : V q→Fin 3} {U : Finset (V q)} (hU : axes q⊆U) (h : ProperOn U f)
    (i : Fin q) (a : Fin 3) : f (point i a)=guess f (point i a) := by
  have p (a b : Fin 3) (hne : a≠b) : f (point i a)≠f (point i b) :=
    h _ (hU (axes_point i a)) _ (hU (axes_point i b)) (by simpa using pt_add_adj (0 : V q) i hne)
  have z : point i 0=0 := by simp [point]
  have rule : ∀ a b c t : Fin 3, a≠b → a≠c → b≠c →
      (if t=0 then a else if t=1 then b else c)=a+(b-a)*t := by decide
  have he := rule (f 0) (f (point i 1)) (f (point i 2)) a
    (by simpa [z] using p 0 1 (by decide)) (by simpa [z] using p 0 2 (by decide)) (p 1 2 (by decide))
  rw [guess,form_point]
  have cs : ∀ a : Fin 3, a=0 ∨ a=1 ∨ a=2 := by decide
  rcases cs a with rfl | rfl | rfl <;> simpa [z] using he

lemma guess_proper {f : V q→Fin 3} {U : Finset (V q)} (hU : axes q⊆U) (h : ProperOn U f) :
    proper (guess f) := by
  intro x i hc
  have g : f (point i 1)≠f 0 := by
    have e : inc (0 : V q) i=point i 1 := by
      funext j
      by_cases h : j=i <;> simp [inc,point,Pi.single_apply,h,Function.update_of_ne]
    have n := h _ (hU (axes_zero _)) _ (hU (axes_point i 1)) (e ▸ inc_adj 0 i)
    exact n.symm
  apply g
  unfold guess at hc
  rw [dot_inc] at hc
  have he := add_left_cancel (show f 0 + form (fun i => f (point i 1)-f 0) x + 0 =
      f 0 + form (fun i => f (point i 1)-f 0) x + (f (point i 1)-f 0) by
      simpa only [add_zero,add_assoc] using hc)
  exact sub_eq_zero.mp he.symm

lemma proper_unique {f g : V q→Fin 3} (hf : proper f) (hg : proper g)
    (h : ∀ x∈axes q, f x=g x) : f=g := by
  have fA : f=guess f := by
    funext x
    let k (x : V q) := f x-f 0
    have hp : proper k := by
      intro y j h
      exact hf y j (sub_left_injective h)
    have hz : k 0=0 := sub_self _
    have e := affine hz hp x
    change f x-f 0=form (fun i => f (point i 1)-f 0) x at e
    rw [guess]
    rw [← e]
    abel
  have gA : g=guess g := by
    funext x
    let k (x : V q) := g x-g 0
    have hp : proper k := by
      intro y j h
      exact hg y j (sub_left_injective h)
    have hz : k 0=0 := sub_self _
    have e := affine hz hp x
    change g x-g 0=form (fun i => g (point i 1)-g 0) x at e
    rw [guess,← e]
    abel
  rw [fA,gA]
  funext x
  simp only [guess,h 0 (axes_zero _),fun i => h (point i 1) (axes_point i 1)]

lemma square_force {f : V q→Fin 3} {U : Finset (V q)} (hf : ProperOn U f)
    (x : V q) {i j : Fin q} (ij : i≠j) {a b : Fin 3} (ha : a≠0) (hb : b≠0)
    (hx : x∈U) (hxi : x+point i a∈U)
    (hxj : x+point j b∈U) (hxj' : x+point j (-b)∈U)
    (hxy : (x+point i a)+point j b∈U) (hxy' : (x+point i a)+point j (-b)∈U)
    (ex : f x=guess f x) (exi : f (x+point i a)=guess f (x+point i a))
    (exj : f (x+point j b)=guess f (x+point j b))
    (exj' : f (x+point j (-b))=guess f (x+point j (-b))) :
    f ((x+point i a)+point j b)=guess f ((x+point i a)+point j b) ∧
    f ((x+point i a)+point j (-b))=guess f ((x+point i a)+point j (-b)) := by
  have x_adj (x : V q) (i : Fin q) {a : Fin 3} (ha : a≠0) : Adj x (x+point i a) := by
    simpa [point] using pt_add_adj x i (Ne.symm ha)
  have hne : b≠-b := by
    have h : ∀ t : Fin 3, t≠0 → t≠-t := by decide
    exact h b hb
  have hnb : -b≠0 := neg_ne_zero.mpr hb
  have h₁ := hf _ hx _ hxj (x_adj x j hb)
  have h₂ := hf _ hx _ hxi (x_adj x i ha)
  have h₃ := hf _ hxj _ hxy (by rw [add_right_comm]; exact x_adj _ _ ha)
  have h₄ := hf _ hxi _ hxy (x_adj _ _ hb)
  have h₅ := hf _ hx _ hxj' (x_adj _ _ hnb)
  have h₆ := hf _ hxj _ hxj' (pt_add_adj _ _ hne)
  have h₇ := hf _ hxi _ hxy' (x_adj _ _ hnb)
  have h₈ := hf _ hxy _ hxy' (pt_add_adj _ _ hne)
  have h₉ := hf _ hxj' _ hxy' (by rw [add_right_comm]; exact x_adj _ _ ha)
  constructor
  · have h := six_colors _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    rw [ex,exi,exj] at h
    rw [sub_eq_iff_eq_add] at h
    rw [h]
    simp only [guess,form_add]
    abel
  · have h := six_colors _ _ _ _ _ _ h₅ h₂ h₉ h₇ h₁ h₆.symm h₄ h₈.symm h₃
    rw [ex,exi,exj'] at h
    rw [sub_eq_iff_eq_add] at h
    rw [h]
    simp only [guess,form_add]
    abel

def patchTwo (i j : Fin q) (a b : Fin 3) : Finset (V q) :=
  {point i a+point j b,point i a+point j (-b)}

lemma patchTwo_eq {U : Finset (V q)} {f : V q→Fin 3} (hU : axes q⊆U) (hf : ProperOn U f)
    {i j : Fin q} (ij : i≠j) {a b : Fin 3} (ha : a≠0) (hb : b≠0)
    (hP : patchTwo i j a b⊆U) :
    ∀ y∈patchTwo i j a b, f y=guess f y := by
  have h := square_force hf (0 : V q) ij ha hb
    (hU (axes_zero _)) (by simpa using hU (axes_point i a))
    (by simpa using hU (axes_point j b)) (by simpa using hU (axes_point j (-b)))
    (by simpa using hP (Finset.mem_insert_self _ _))
    (by simpa using hP (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    (guess_zero f).symm (by simpa using guess_axis hU hf i a)
    (by simpa using guess_axis hU hf j b) (by simpa using guess_axis hU hf j (-b))
  intro y hy
  rcases Finset.mem_insert.mp hy with e | e
  · simpa [e] using h.1
  · simpa [Finset.mem_singleton.mp e] using h.2

def patchThree (i j k : Fin q) (a b c : Fin 3) : Finset (V q) :=
  (patchTwo i j a b ∪ patchTwo i k a c) ∪
    {point i a+point j b+point k c,point i a+point j b+point k (-c)}

lemma patchThree_eq {U : Finset (V q)} {f : V q→Fin 3} (hU : axes q⊆U) (hf : ProperOn U f)
    {i j k : Fin q} (ij : i≠j) (ik : i≠k) (jk : j≠k) {a b c : Fin 3}
    (ha : a≠0) (hb : b≠0) (hc : c≠0) (hP : patchThree i j k a b c⊆U) :
    ∀ y∈patchThree i j k a b c, f y=guess f y := by
  have h₁ : patchTwo i j a b⊆U := fun _ h =>
    hP (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have h₂ : patchTwo i k a c⊆U := fun _ h =>
    hP (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have e₁ := patchTwo_eq hU hf ij ha hb h₁
  have e₂ := patchTwo_eq hU hf ik ha hc h₂
  have eq := square_force hf (point i a) jk hb hc
    (hU (axes_point i a)) (h₁ (Finset.mem_insert_self _ _))
    (h₂ (Finset.mem_insert_self _ _)) (h₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    (hP (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))
    (hP (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    (guess_axis hU hf i a) (e₁ _ (Finset.mem_insert_self _ _))
    (e₂ _ (Finset.mem_insert_self _ _)) (e₂ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  intro y hy
  rcases Finset.mem_union.mp hy with hy | hy
  · exact (Finset.mem_union.mp hy).elim (e₁ y) (e₂ y)
  · rcases Finset.mem_insert.mp hy with e | e
    · exact e.symm ▸ eq.1
    · exact (Finset.mem_singleton.mp e).symm ▸ eq.2

lemma patch_cert (x : V q) (hx : (active x).card ≤ 3) :
    ∃ P : Finset (V q), P.card ≤ 2*(active x).card ∧ x∈axes q∪P ∧
      ∀ (U : Finset (V q)) (f : V q→Fin 3), axes q⊆U → P⊆U → ProperOn U f →
        ∀ y∈P, f y=guess f y := by
  classical
  have nz (i : Fin q) : i∈active x ↔ x i≠0 := by simp [active]
  by_cases H0 : (active x).card=0
  · have h₀ : x=0 := by
      funext j
      have hZ := Finset.card_eq_zero.mp H0
      exact not_not.mp (fun h => Finset.notMem_empty j (hZ ▸ (nz j).mpr h))
    exact ⟨∅,by simp,h₀.symm ▸ Finset.mem_union_left _ (axes_zero _),by simp⟩
  by_cases H1 : (active x).card=1
  · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp H1
    have eq : x=point i (x i) := by
      funext j
      by_cases he : j=i
      · simp [point,he]
      · have z : x j=0 := not_not.mp (fun h => he (Finset.mem_singleton.mp (hi ▸ (nz j).mpr h)))
        simp [point,Pi.single_apply,he,z]
    exact ⟨∅,by simp,eq.symm ▸ Finset.mem_union_left _ (axes_point _ _),by simp⟩
  by_cases H2 : (active x).card=2
  · obtain ⟨i,j,ij,he⟩ := Finset.card_eq_two.mp H2
    have hi := (nz i).mp (he.symm ▸ Finset.mem_insert_self _ _)
    have hj := (nz j).mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have eq : x=point i (x i)+point j (x j) := by
      funext t
      by_cases e₁ : t=i
      · simp [point,Pi.single_apply,e₁,ij]
      by_cases e₂ : t=j
      · simp [point,Pi.single_apply,e₁,e₂,ij.symm]
      have z : x t=0 := not_not.mp (fun h => by
        have hp : t∈({i,j} : Finset (Fin q)) := he ▸ (nz t).mpr h
        simp [e₁,e₂] at hp)
      simp [point,Pi.single_apply,e₁,e₂,z]
    refine ⟨patchTwo i j (x i) (x j),?_,?_,
      fun U f hU hP hf => patchTwo_eq hU hf ij hi hj hP⟩
    · calc
        _ ≤ 2 := (Finset.card_insert_le _ _).trans_eq (by simp)
        _ ≤ _ := by omega
    · apply Finset.mem_union_right
      exact (show point i (x i)+point j (x j)∈patchTwo i j (x i) (x j) from
        Finset.mem_insert_self _ _) |> fun h => Eq.mp (congrArg (fun z => z∈patchTwo i j (x i) (x j)) eq.symm) h
  have H3 : (active x).card=3 := by omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < (active x).card)
  have hE : ((active x).erase i).card=2 := by rw [Finset.card_erase_of_mem hi,H3]
  obtain ⟨j,k,jk,he⟩ := Finset.card_eq_two.mp hE
  have eJ : j∈(active x).erase i := he.symm ▸ Finset.mem_insert_self _ _
  have eK : k∈(active x).erase i := he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨ji,hj⟩ := Finset.mem_erase.mp eJ
  obtain ⟨ki,hk⟩ := Finset.mem_erase.mp eK
  have hm : active x={i,j,k} := by rw [← Finset.insert_erase hi,he]
  have eq : x=point i (x i)+point j (x j)+point k (x k) := by
    funext t
    by_cases e₁ : t=i
    · simp [point,Pi.single_apply,e₁,Ne.symm ji,Ne.symm ki]
    by_cases e₂ : t=j
    · simp [point,Pi.single_apply,e₁,e₂,jk,ji]
    by_cases e₃ : t=k
    · simp [point,Pi.single_apply,e₁,e₂,e₃,ki,jk.symm]
    have z : x t=0 := not_not.mp (fun h => by
      have hp : t∈({i,j,k} : Finset (Fin q)) := hm ▸ (nz t).mpr h
      simp [e₁,e₂,e₃] at hp)
    simp [point,Pi.single_apply,e₁,e₂,e₃,z]
  refine ⟨patchThree i j k (x i) (x j) (x k),?_,?_,
    fun U f hU hP hf => patchThree_eq hU hf ji.symm ki.symm jk ((nz _).mp hi) ((nz _).mp hj) ((nz _).mp hk) hP⟩
  · have B (a b : V q) : ({a,b} : Finset (V q)).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans_eq (by simp)
    unfold patchThree patchTwo
    have h := Finset.card_union_le
      ({point i (x i)+point j (x j),point i (x i)+point j (-x j)} : Finset (V q))
      {point i (x i)+point k (x k),point i (x i)+point k (-x k)}
    have h' := Finset.card_union_le
      (({point i (x i)+point j (x j),point i (x i)+point j (-x j)} : Finset (V q)) ∪
        {point i (x i)+point k (x k),point i (x i)+point k (-x k)})
      {point i (x i)+point j (x j)+point k (x k),point i (x i)+point j (x j)+point k (-x k)}
    have h₁ := B (point i (x i)+point j (x j)) (point i (x i)+point j (-x j))
    have h₂ := B (point i (x i)+point k (x k)) (point i (x i)+point k (-x k))
    have h₃ := B (point i (x i)+point j (x j)+point k (x k)) (point i (x i)+point j (x j)+point k (-x k))
    omega
  · apply Finset.mem_union_right
    have h : point i (x i)+point j (x j)+point k (x k)∈patchThree i j k (x i) (x j) (x k) :=
      Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    exact Eq.mp (congrArg (fun z => z∈patchThree i j k (x i) (x j) (x k)) eq.symm) h

lemma host_exists {k : ℕ} (x : Fin k→V q) (hx : ∀ j, (active (x j)).card ≤ 3)
    (ht : (∑ j, (active (x j)).card) ≤ 2*q) :
    ∃ (U : Finset (V q)) (hz : (0 : V q)∈U) (hp : ∀ j, x j∈U),
      U.card ≤ 1+6*q ∧
      ∀ f : U→Fin 3, (∀ x y : U, Adj x.val y.val → f x≠f y) →
        ∃! g : V q→Fin 3, (∀ x y, Adj x y → g x≠g y) ∧ ∀ x : U, g x.val=f x := by
  classical
  choose P hP hb hc using (fun j => patch_cert (x j) (hx j))
  let R := Finset.univ.biUnion P
  let U := axes q∪R
  have haxes : axes q⊆U := Finset.subset_union_left
  have hsub (j : Fin k) : P j⊆U := fun _ hy =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hy⟩)
  have hU : U.card ≤ 1+6*q := by
    have hr : R.card≤∑ j, (P j).card := Finset.card_biUnion_le
    have hh : (∑ j, (P j).card) ≤ 2*(∑ j, (active (x j)).card) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun j _ => hP j)
    have h₁ := axes_card q
    have h₂ := Finset.card_union_le (axes q) R
    change U.card ≤ _ at h₂
    omega
  refine ⟨U,haxes (axes_zero q),fun j => (Finset.mem_union.mp (hb j)).elim (haxes ·) (hsub j ·),hU,?_⟩
  intro f hf
  let c (x : V q) := if h : x∈U then f ⟨x,h⟩ else 0
  have c_ok : ProperOn U c := by
    intro x hx y hy h
    simpa only [c,dif_pos hx,dif_pos hy] using hf ⟨x,hx⟩ ⟨y,hy⟩ h
  have agrees (x : V q) (hx : x∈U) : guess c x=c x := by
    rcases Finset.mem_union.mp hx with h | h
    · rcases Finset.mem_insert.mp h with e | he
      · rw [e,guess_zero]
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
        exact (guess_axis haxes c_ok _ _).symm
    · obtain ⟨j,_,h⟩ := Finset.mem_biUnion.mp h
      exact (hc j U c haxes (hsub j) c_ok _ h).symm
  have cg : proper (guess c) := guess_proper haxes c_ok
  refine ⟨guess c,⟨(proper_iff_adj _).mp cg,fun x => (agrees _ x.property).trans (dif_pos x.property)⟩,?_⟩
  intro g hg
  apply proper_unique ((proper_iff_adj _).mpr hg.1) cg
  intro x hx
  have eq : c x=f ⟨x,haxes hx⟩ := dif_pos (haxes hx)
  rw [agrees _ (haxes hx),eq]
  exact hg.2 ⟨x,haxes hx⟩

end Host

section PathNetwork

variable {n m : ℕ}

structure Original (n m : ℕ) where
  a : Fin m→Fin n
  b : Fin m→Fin n
  ne : ∀ e, a e≠b e

variable (G : Original n m)

abbrev Occurrence (v : Fin n) := {e : Fin m // G.a e=v ∨ G.b e=v}

abbrev count (v : Fin n) := Fintype.card (Occurrence G v)

abbrev Port := Σ v : Fin n, Fin (count G v)

abbrev Link := Σ v : Fin n, Fin (count G v-1)

abbrev Node := (Port G ⊕ Fin n) ⊕ (Fin m ⊕ Link G)

abbrev Arc := (Fin m × Bool) ⊕ (Link G × Bool)

noncomputable def number (v : Fin n) : Occurrence G v ≃ Fin (count G v) :=
  Fintype.equivFin _

noncomputable def portEdge (s : Port G) : Fin m := ((number G s.1).symm s.2).val

noncomputable def portSide (s : Port G) : Bool := decide (G.a (portEdge G s)=s.1)

def atEnd (e : Fin m) (side : Bool) : Fin n := if side then G.a e else G.b e

noncomputable def portOf (e : Fin m) (side : Bool) : Port G :=
  ⟨atEnd G e side,(number G _)
    ⟨e,by cases side <;> simp [atEnd]⟩⟩

lemma port_of_edge (e : Fin m) (b : Bool) : portEdge G (portOf G e b)=e := by
  unfold portEdge portOf
  rw [Equiv.symm_apply_apply]

lemma port_of_side (e : Fin m) (b : Bool) : portSide G (portOf G e b)=b := by
  unfold portSide
  rw [port_of_edge]
  change decide (G.a e=atEnd G e b)=b
  cases b <;> simp [atEnd,G.ne]

lemma port_original (s : Port G) : atEnd G (portEdge G s) (portSide G s)=s.1 := by
  have h := ((number G s.1).symm s.2).property
  change G.a (portEdge G s)=s.1 ∨ G.b (portEdge G s)=s.1 at h
  by_cases he : G.a (portEdge G s)=s.1
  · simp [atEnd,portSide,he]
  · simp [atEnd,portSide,he,h.resolve_left he]

lemma port_eta (s : Port G) : portOf G (portEdge G s) (portSide G s)=s := by
  have inj_on (x y : Port G) (h : x.1=y.1) (e : portEdge G x=portEdge G y) : x=y := by
    rcases x with ⟨v,i⟩
    rcases y with ⟨w,j⟩
    change v=w at h
    subst w
    apply congrArg (fun x : Fin (count G v) => (⟨v,x⟩ : Port G))
    exact (number G v).symm.injective (Subtype.ext e)
  exact inj_on _ _ (port_original G s) (port_of_edge G _ _)

noncomputable def endpoints : (Fin m×Bool) ≃ Port G where
  toFun z := portOf G z.1 z.2
  invFun s := (portEdge G s,portSide G s)
  left_inv := fun ⟨e,b⟩ => Prod.ext (port_of_edge G e b) (port_of_side G e b)
  right_inv := port_eta G

def mark (e : Fin m) : Node G := Sum.inr (Sum.inl e)
def chainNode (x : Link G) : Node G := Sum.inr (Sum.inr x)
def portNode (x : Port G) : Node G := Sum.inl (Sum.inl x)
def flagNode (v : Fin n) : Node G := Sum.inl (Sum.inr v)

def linkPort (x : Link G) (b : Bool) : Port G :=
  ⟨x.1,⟨x.2.val+(if b then 1 else 0),by
    have hi := x.2.isLt
    cases b <;> simp <;> omega⟩⟩

lemma link_port_injective (x : Link G) : Function.Injective (linkPort G x) := by
  intro i j h
  have he := congrArg (fun v : Port G => v.2.val) h
  cases i <;> cases j <;> simp [linkPort] at he ⊢

noncomputable def source : Arc G→Node G
  | Sum.inl e => portNode G (endpoints G e)
  | Sum.inr e => portNode G (linkPort G e.1 e.2)

def sink : Arc G→Node G
  | Sum.inl e => mark G e.1
  | Sum.inr e => chainNode G e.1

def shore : Node G→Bool
  | Sum.inl _ => false
  | Sum.inr _ => true

lemma endpoint_sides (e : Arc G) :
    shore G (source G e)=false ∧ shore G (sink G e)=true := by
  cases e <;> exact ⟨rfl,rfl⟩

lemma no_loop (e : Arc G) : source G e≠sink G e := by
  intro h
  have h := congrArg (shore G) h
  rw [(endpoint_sides G e).1,(endpoint_sides G e).2] at h
  contradiction

lemma simple (e f : Arc G) : source G e=source G f → sink G e=sink G f → e=f := by
  cases e with
  | inl e =>
    cases f with
    | inl f =>
      intro h _
      have eq : endpoints G e=endpoints G f := Sum.inl.inj (Sum.inl.inj h)
      exact congrArg Sum.inl ((endpoints G).injective eq)
    | inr f =>
      intro _ h
      have he : Sum.inl e.1=Sum.inr f.1 := Sum.inr.inj h
      simp at he
  | inr e =>
    cases f with
    | inl f =>
      intro _ h
      have he : Sum.inr e.1=Sum.inl f.1 := Sum.inr.inj h
      simp at he
    | inr f =>
      rcases e with ⟨e,u⟩
      rcases f with ⟨f,v⟩
      intro h h'
      have eq : e=f := Sum.inr.inj (Sum.inr.inj h')
      subst f
      have eq : linkPort G e u=linkPort G e v := Sum.inl.inj (Sum.inl.inj h)
      exact congrArg Sum.inr (Prod.ext rfl (link_port_injective G e eq))

lemma p_card : Fintype.card (Port G)=2*m := by
  rw [← Fintype.card_congr (endpoints G)]
  simp [Nat.mul_comm]

lemma l_card : Fintype.card (Link G) ≤ 2*m := by
  rw [← p_card G,Fintype.card_sigma,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Finset.sum_le_sum (fun _ _ => Nat.sub_le _ _)

lemma n_card : Fintype.card (Node G) ≤ 5*m+2*n := by
  simp only [Fintype.card_sum,Fintype.card_fin,p_card]
  have h := l_card G
  omega

lemma a_card : Fintype.card (Arc G) ≤ 6*m+2*n := by
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  have h := l_card G
  omega

noncomputable def incident (x : Node G) : Finset (Arc G) :=
  Finset.univ.filter (fun e => source G e=x ∨ sink G e=x)

def markerArc (e : Fin m) (b : Bool) : Arc G := Sum.inl (e,b)
def separatorArc (s : Link G) (b : Bool) : Arc G := Sum.inr (s,b)

noncomputable def portArc (x : Port G) : Arc G := Sum.inl ((endpoints G).symm x)

def prevArc (x : Port G) (h : 0 < x.2.val) : Arc G :=
  separatorArc G ⟨x.1,⟨x.2.val-1,by have := x.2.isLt; omega⟩⟩ true

def nextArc (x : Port G) (h : x.2.val+1 < count G x.1) : Arc G :=
  separatorArc G ⟨x.1,⟨x.2.val,by omega⟩⟩ false

def prev (x : Port G) : Finset (Arc G) :=
  if h : 0 < x.2.val then {prevArc G x h} else ∅

def next (x : Port G) : Finset (Arc G) :=
  if h : x.2.val+1 < count G x.1 then {nextArc G x h} else ∅

lemma inc_mark (e : Fin m) : incident G (mark G e)={markerArc G e false,markerArc G e true} := by
  ext x
  simp only [incident,Finset.mem_filter,Finset.mem_univ,true_and]
  rcases x with x | x
  · rcases x with ⟨x,b⟩
    cases b <;> simp [incident,source,sink,mark,portNode,markerArc]
  · simp [incident,source,sink,mark,portNode,chainNode,markerArc]

lemma inc_link (e : Link G) :
    incident G (chainNode G e)={separatorArc G e false,separatorArc G e true} := by
  ext x
  simp only [incident,Finset.mem_filter,Finset.mem_univ,true_and]
  rcases x with x | x
  · simp [incident,source,sink,mark,portNode,chainNode,separatorArc]
  · rcases x with ⟨x,b⟩
    cases b <;> simp [incident,source,sink,chainNode,portNode,separatorArc]

lemma inc_flag (v : Fin n) : incident G (flagNode G v)=∅ := by
  ext e
  simp only [incident,Finset.mem_filter,Finset.mem_univ,true_and]
  cases e <;> simp [incident,source,sink,mark,chainNode,portNode,flagNode]

lemma link_prev (s : Link G) : linkPort G s true=(⟨s.1,⟨s.2.val+1,by have := s.2.isLt; omega⟩⟩ : Port G) := rfl

lemma link_next (s : Link G) : linkPort G s false=(⟨s.1,⟨s.2.val,by have := s.2.isLt; omega⟩⟩ : Port G) := by
  rcases s with ⟨v,i⟩
  rfl

lemma sigma_equal {δ : Fin n→ℕ} {a b : Σ i, Fin (δ i)}
    (h : a.1=b.1) (e : a.2.val=b.2.val) : a=b := by
  rcases a with ⟨v,i⟩
  rcases b with ⟨w,j⟩
  change v=w at h
  subst w
  exact congrArg (fun x : Fin (δ v) => (⟨v,x⟩ : Σ i, Fin (δ i))) (Fin.ext e)

lemma inc_port (x : Port G) : incident G (portNode G x)=insert (portArc G x) (prev G x∪next G x) := by
  classical
  ext e
  simp only [incident,Finset.mem_filter,Finset.mem_univ,true_and]
  rcases e with e | ⟨s,b⟩
  · have pr : Sum.inl e∉prev G x := by unfold prev; split <;> simp [prevArc,separatorArc]
    have nx : Sum.inl e∉next G x := by unfold next; split <;> simp [nextArc,separatorArc]
    simp [pr,nx,source,sink,portNode,mark,portArc]
    exact (endpoints G).apply_eq_iff_eq_symm_apply
  · have hn : Sum.inr (s,b)≠portArc G x := by simp [portArc]
    simp only [source,sink,portNode,chainNode,Finset.mem_insert,Finset.mem_union,hn,false_or,
      or_false,Sum.inl.injEq,reduceCtorEq]
    cases b
    · have pr : Sum.inr (s,false)∉prev G x := by unfold prev; split <;> simp [prevArc,separatorArc]
      simp only [pr,false_or]
      constructor
      · intro he
        have st : s.1=x.1 := congrArg Sigma.fst he
        have si : s.2.val=x.2.val := by
          have eq := congrArg (fun v : Port G => v.2.val) he
          simpa [linkPort] using eq
        have H : x.2.val+1 < count G x.1 := by
          have h := s.2.isLt
          have h' := congrArg (count G) st
          omega
        unfold next
        rw [dif_pos H]
        apply Finset.mem_singleton.mpr
        have eq : s=(⟨x.1,⟨x.2.val,by omega⟩⟩ : Link G) :=
          sigma_equal st si
        exact congrArg (fun s : Link G => separatorArc G s false) eq
      · intro he
        unfold next at he
        split at he
        · rename_i H
          have eq := Sum.inr.inj (Finset.mem_singleton.mp he)
          have ee : s=(⟨x.1,⟨x.2.val,by omega⟩⟩ : Link G) := congrArg Prod.fst eq
          rw [ee]
          exact sigma_equal rfl rfl
        · simp at he
    · have nx : Sum.inr (s,true)∉next G x := by unfold next; split <;> simp [nextArc,separatorArc]
      simp only [nx,or_false]
      constructor
      · intro he
        have st : s.1=x.1 := congrArg Sigma.fst he
        have si : s.2.val+1=x.2.val := by
          have eq := congrArg (fun v : Port G => v.2.val) he
          simpa [linkPort] using eq
        have H : 0 < x.2.val := by omega
        unfold prev
        rw [dif_pos H]
        apply Finset.mem_singleton.mpr
        have eq : s=(⟨x.1,⟨x.2.val-1,by have := x.2.isLt; omega⟩⟩ : Link G) :=
          sigma_equal st (by change s.2.val=x.2.val-1; omega)
        exact congrArg (fun s : Link G => separatorArc G s true) eq
      · intro he
        unfold prev at he
        split at he
        · rename_i H
          have eq := Sum.inr.inj (Finset.mem_singleton.mp he)
          have ee : s=(⟨x.1,⟨x.2.val-1,by have := x.2.isLt; omega⟩⟩ : Link G) := congrArg Prod.fst eq
          rw [ee]
          exact sigma_equal (by rfl) (by change x.2.val-1+1=x.2.val; omega)
        · simp at he

lemma port_sum (x : Port G) (f : Arc G→ℕ) :
    (incident G (portNode G x)).sum f =
      f (portArc G x)+
        (if h : 0 < x.2.val then f (prevArc G x h) else 0)+
        (if h : x.2.val+1 < count G x.1 then f (nextArc G x h) else 0) := by
  classical
  have hp : portArc G x∉prev G x := by unfold prev; split <;> simp [portArc,prevArc,separatorArc]
  have hn : portArc G x∉next G x := by unfold next; split <;> simp [portArc,nextArc,separatorArc]
  have hd : Disjoint (prev G x) (next G x) := by
    unfold prev next
    split <;> split <;> simp [prevArc,nextArc,separatorArc]
  rw [inc_port,Finset.sum_insert (by simp [hp,hn]),Finset.sum_union hd]
  unfold prev next
  split <;> split <;> simp [add_assoc]

noncomputable def degree (x : Node G) : ℕ := (incident G x).card

def bit (v : Bool) : ℕ := if v then 1 else 0

lemma bit_le (b : Bool) : bit b ≤ 1 := by cases b <;> decide
lemma bit_not (b : Bool) : bit b+bit (!b)=1 := by cases b <;> decide
lemma bit_inj : Function.Injective bit := by intro b c h; cases b <;> cases c <;> simp_all [bit]

noncomputable def pick (s : Arc G→Bool) (e : Arc G) : Node G := if s e then source G e else sink G e

noncomputable def positives (s : Arc G→Bool) (v : Node G) : ℕ :=
  (Finset.univ.filter (fun e => pick G s e=v)).card

lemma pick_inc (s : Arc G→Bool) {e : Arc G} {v : Node G} (h : pick G s e=v) : e∈incident G v := by
  unfold pick at h
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _,by split at h; exact Or.inl h; exact Or.inr h⟩

lemma positives_le (s : Arc G→Bool) (v : Node G) : positives G s v ≤ degree G v :=
  Finset.card_le_card fun e he => pick_inc G s (Finset.mem_filter.mp he).2

lemma total_degree : (∑ v : Node G, degree G v)=2*Fintype.card (Arc G) := by
  classical
  unfold degree incident
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have two (e : Arc G) : (∑ v : Node G, if source G e=v ∨ sink G e=v then 1 else 0)=2 := by
    rw [← Finset.card_filter]
    have eq : (Finset.univ.filter (fun v => source G e=v ∨ sink G e=v))={source G e,sink G e} := by
      ext v
      simp [eq_comm]
    simp [eq,no_loop G e]
  simp [two,Nat.mul_comm]

lemma deg_m (e : Fin m) : degree G (mark G e)=2 := by
  unfold degree
  rw [inc_mark]
  simp [markerArc]

lemma deg_l (e : Link G) : degree G (chainNode G e)=2 := by
  unfold degree
  rw [inc_link]
  simp [separatorArc]

lemma deg_f (v : Fin n) : degree G (flagNode G v)=0 := by simp [degree,inc_flag]

lemma deg_p (v : Port G) :
    degree G (portNode G v)=1+(if 0 < v.2.val then 1 else 0)+(if v.2.val+1 < count G v.1 then 1 else 0) := by
  have h := port_sum G v (fun _ => 1)
  unfold degree
  convert h using 1
  · simp
  · split <;> split <;> simp

lemma degree_le (v : Node G) : degree G v ≤ 3 := by
  rcases v with (p | v) | (e | s)
  · change degree G (portNode G p) ≤ 3
    rw [deg_p]
    split <;> split <;> decide
  · simp [show Sum.inl (Sum.inr v)=flagNode G v from rfl,deg_f]
  · simp [show Sum.inr (Sum.inl e)=mark G e from rfl,deg_m]
  · simp [show Sum.inr (Sum.inr s)=chainNode G s from rfl,deg_l]

lemma pos_sum (s : Arc G→Bool) (v : Node G) :
    positives G s v=(incident G v).sum (fun e => if pick G s e=v then 1 else 0) := by
  rw [← Finset.card_filter]
  unfold positives
  congr 1
  ext e
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun h => ⟨pick_inc G s h,h⟩,And.right⟩

lemma choose_source (s : Arc G→Bool) (e : Arc G) :
    (if pick G s e=source G e then 1 else 0)=bit (s e) := by
  cases h : s e <;> simp [pick,h,bit,Ne.symm (no_loop G e)]

lemma choose_sink (s : Arc G→Bool) (e : Arc G) :
    (if pick G s e=sink G e then 1 else 0)=bit (!(s e)) := by
  cases h : s e <;> simp [pick,h,bit,no_loop G e]

lemma pos_m (s : Arc G→Bool) (e : Fin m) :
    positives G s (mark G e)=bit (!(s (markerArc G e false)))+bit (!(s (markerArc G e true))) := by
  rw [pos_sum,inc_mark,Finset.sum_insert (by simp [markerArc]),Finset.sum_singleton]
  exact congrArg₂ Nat.add (choose_sink G s (markerArc G e false)) (choose_sink G s (markerArc G e true))

lemma pos_l (s : Arc G→Bool) (e : Link G) :
    positives G s (chainNode G e)=bit (!(s (separatorArc G e false)))+bit (!(s (separatorArc G e true))) := by
  rw [pos_sum,inc_link,Finset.sum_insert (by simp [separatorArc]),Finset.sum_singleton]
  exact congrArg₂ Nat.add (choose_sink G s (separatorArc G e false)) (choose_sink G s (separatorArc G e true))

lemma pos_f (s : Arc G→Bool) (v : Fin n) : positives G s (flagNode G v)=0 := by
  simp [pos_sum,inc_flag]

lemma source_of_port (x : Port G) : source G (portArc G x)=portNode G x := by simp [portArc,source]

lemma source_of_prev (x : Port G) (h : 0 < x.2.val) : source G (prevArc G x h)=portNode G x := by
  rcases x with ⟨v,i⟩
  have hp : 0 < i.val := h
  have e : (linkPort G ⟨v,⟨i.val-1,by have := i.isLt; omega⟩⟩ true)=⟨v,i⟩ := by
    rw [link_prev]
    apply congrArg (fun j : Fin (count G v) => (⟨v,j⟩ : Port G))
    exact Fin.ext (by change i.val-1+1=i.val; change 0 < i.val at h; omega)
  exact congrArg (portNode G) e

lemma source_of_next (x : Port G) (h : x.2.val+1 < count G x.1) :
    source G (nextArc G x h)=portNode G x := by
  rcases x with ⟨v,i⟩
  rfl

lemma pos_p (s : Arc G→Bool) (x : Port G) :
    positives G s (portNode G x)=bit (s (portArc G x))+
      (if h : 0 < x.2.val then bit (s (prevArc G x h)) else 0)+
      (if h : x.2.val+1 < count G x.1 then bit (s (nextArc G x h)) else 0) := by
  rw [pos_sum,port_sum]
  simp only [← source_of_port G x,choose_source]
  congr 1
  · congr 1
    split
    · rename_i h
      simpa only [source_of_prev G x h,source_of_port G x] using choose_source G s (prevArc G x h)
    · rfl
  · split
    · rename_i h
      simpa only [source_of_next G x h,source_of_port G x] using choose_source G s (nextArc G x h)
    · rfl

def condition (A : Fin m→Bool) (s : Arc G→Bool) : Prop :=
  (∀ e, s (markerArc G e false)=s (markerArc G e true)) ∧
  (∀ e, s (markerArc G e true)=true → A e=true) ∧
  (∀ e, s (separatorArc G e true)= !(s (separatorArc G e false))) ∧
  (∀ v : Port G, positives G s (portNode G v)=1) ∧
  ∀ v : Fin n, 0 < count G v

def matching (A : Fin m→Bool) (M : Finset (Fin m)) : Prop :=
  (∀ e∈M, A e=true) ∧ ∀ w, (M.filter (fun e => G.a e=w ∨ G.b e=w)).card=1

def readMatch (s : Arc G→Bool) : Finset (Fin m) :=
  Finset.univ.filter (fun e => s (markerArc G e true))

lemma readMatch_mem (s : Arc G→Bool) (e : Fin m) :
    e∈readMatch G s ↔ s (markerArc G e true)=true := by simp [readMatch]

lemma port_card (M : Finset (Fin m)) (v : Fin n) :
    (∑ j : Fin (count G v), bit (decide (portEdge G ⟨v,j⟩∈M))) =
      (M.filter (fun e => G.a e=v ∨ G.b e=v)).card := by
  classical
  simp only [bit,decide_eq_true_eq]
  rw [← Finset.card_filter]
  refine Finset.card_bij (fun j _ => portEdge G ⟨v,j⟩) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2,((number G v).symm j).property⟩
  · intro i hi j hj eq
    exact (number G v).symm.injective (Subtype.ext eq)
  · intro e he
    obtain ⟨he,h⟩ := Finset.mem_filter.mp he
    let j := number G v ⟨e,h⟩
    have e : portEdge G ⟨v,j⟩=e := by simp [j,portEdge]
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.symm ▸ he⟩,e⟩

def scanSum {d : ℕ} (X : Fin d→Bool) (i : Fin (d+1)) : ℕ :=
  ∑ j∈Finset.univ.filter (fun j : Fin d => j.val < i.val), bit (X j)

lemma scan_zero {d : ℕ} (X : Fin d→Bool) : scanSum X 0=0 := by simp [scanSum]

lemma scan_last {d : ℕ} (X : Fin d→Bool) : scanSum X (Fin.last d)=∑ i, bit (X i) := by
  unfold scanSum
  have e : (Finset.univ.filter fun j : Fin d => j.val < (Fin.last d).val)=Finset.univ := by
    ext j
    simp [j.isLt]
  rw [e]

lemma scan_succ {d : ℕ} (X : Fin d→Bool) (j : Fin d) :
    scanSum X j.succ=scanSum X j.castSucc+bit (X j) := by
  unfold scanSum
  have e : (Finset.univ.filter (fun k : Fin d => k.val < j.succ.val)) =
      insert j (Finset.univ.filter (fun k : Fin d => k.val < j.castSucc.val)) := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.val_succ,Fin.val_castSucc]
    constructor
    · intro h
      by_cases l : k.val < j.val
      · exact Or.inr l
      · exact Or.inl (Fin.ext (by omega))
    · rintro (rfl | h) <;> omega
  rw [e,Finset.sum_insert (by simp),add_comm]

lemma scan_le {d : ℕ} (X : Fin d→Bool) (i : Fin (d+1)) :
    scanSum X i ≤ ∑ j, bit (X j) :=
  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

lemma flow_eq_scan {d : ℕ} (X : Fin d→Bool) (t : Fin (d+1)→Bool)
    (h₀ : t 0=false) (h : ∀ j : Fin d, bit (t j.succ)=bit (t j.castSucc)+bit (X j)) :
    ∀ i, bit (t i)=scanSum X i := by
  intro i
  induction i using Fin.induction with
  | zero => rw [h₀,scan_zero]; rfl
  | succ i ih => rw [h i,ih,scan_succ]

def pathFlow (s : Arc G→Bool) (v : Fin n) (i : Fin (count G v+1)) : Bool :=
  if h : i.val=0 then false else
  if h' : i.val=count G v then true else
    !(s (separatorArc G ⟨v,⟨i.val-1,by have := i.isLt; omega⟩⟩ false))

lemma flow_zero (s : Arc G→Bool) (v : Fin n) : pathFlow G s v 0=false := by simp [pathFlow]

lemma flow_last (s : Arc G→Bool) (v : Fin n) (h : 0 < count G v) :
    pathFlow G s v (Fin.last (count G v))=true := by
  simp [pathFlow,show count G v≠0 by omega]

lemma flow_pos (s : Arc G→Bool) (v : Fin n) (j : Fin (count G v))
    (h : ∀ k, s (separatorArc G k true)= !(s (separatorArc G k false))) :
    positives G s (portNode G ⟨v,j⟩)=bit (s (portArc G ⟨v,j⟩))+
      bit (pathFlow G s v j.castSucc)+bit (!(pathFlow G s v j.succ)) := by
  rw [pos_p]
  have prev : (if e : 0 < j.val then bit (s (prevArc G ⟨v,j⟩ e)) else 0)=bit (pathFlow G s v j.castSucc) := by
    by_cases he : j.val=0
    · have hh : ¬0 < j.val := by omega
      simp [pathFlow,he,hh,bit]
    · have H : 0 < j.val := Nat.pos_of_ne_zero he
      have hn : j.val≠count G v := j.isLt.ne
      rw [dif_pos H]
      unfold pathFlow prevArc
      rw [dif_neg (show j.castSucc.val≠0 from he),dif_neg (show j.castSucc.val≠count G v from hn)]
      rw [h]
      rfl
  have next : (if e : j.val+1 < count G v then bit (s (nextArc G ⟨v,j⟩ e)) else 0)=bit (!(pathFlow G s v j.succ)) := by
    have hn : j.val+1≠0 := by omega
    by_cases he : j.val+1=count G v
    · have hh : ¬j.val+1 < count G v := by omega
      rw [dif_neg hh]
      unfold pathFlow
      rw [dif_neg (show j.succ.val≠0 from hn),dif_pos (show j.succ.val=count G v from he)]
      rfl
    · have H : j.val+1 < count G v := by have := j.isLt; omega
      rw [dif_pos H]
      unfold pathFlow
      rw [dif_neg (show j.succ.val≠0 from hn),dif_neg (show j.succ.val≠count G v from he),Bool.not_not]
      unfold nextArc
      have hJ : j.val+1-1=j.val := by omega
      have eq : (⟨v,⟨j.val+1-1,by omega⟩⟩ : Link G)=⟨v,⟨j.val,by omega⟩⟩ :=
        sigma_equal rfl hJ
      exact congrArg (fun e : Link G => bit (s (separatorArc G e false))) eq.symm
  rw [prev,next]

noncomputable def decisions (M : Finset (Fin m)) (v : Fin n) (i : Fin (count G v)) : Bool :=
  decide (portEdge G ⟨v,i⟩∈M)

noncomputable def seen (M : Finset (Fin m)) (v : Fin n) (i : Fin (count G v+1)) : Bool :=
  decide (0 < scanSum (decisions G M v) i)

lemma seen_bit (M : Finset (Fin m)) (v : Fin n)
    (h : (M.filter (fun e => G.a e=v ∨ G.b e=v)).card=1) (i : Fin (count G v+1)) :
    bit (seen G M v i)=scanSum (decisions G M v) i := by
  have hp := scan_le (decisions G M v) i
  have hsum : (∑ j, bit (decisions G M v j))=1 := (port_card G M v).trans h
  rw [hsum] at hp
  unfold seen bit
  by_cases he : 0 < scanSum (decisions G M v) i <;> simp [he] <;> omega

noncomputable def orient (M : Finset (Fin m)) : Arc G→Bool
  | Sum.inl e => decide (e.1∈M)
  | Sum.inr e =>
      let t := seen G M e.1.1 ⟨e.1.2.val+1,by have := e.1.2.isLt; omega⟩
      if e.2 then t else !t

lemma orient_l (M : Finset (Fin m)) (x : Link G) :
    orient G M (separatorArc G x true)= !(orient G M (separatorArc G x false)) := by
  simp [orient,separatorArc]

lemma orient_p (M : Finset (Fin m)) (v : Fin n) (j : Fin (count G v)) :
    orient G M (portArc G ⟨v,j⟩)=decisions G M v j := rfl

lemma orient_seen (M : Finset (Fin m)) (v : Fin n)
    (h : (M.filter (fun e => G.a e=v ∨ G.b e=v)).card=1) (i : Fin (count G v+1)) :
    pathFlow G (orient G M) v i=seen G M v i := by
  by_cases h0 : i.val=0
  · have eq : i=0 := Fin.ext h0
    rw [eq,flow_zero]
    simp [seen,scan_zero]
  by_cases h1 : i.val=count G v
  · have eq : i=Fin.last _ := Fin.ext h1
    have hd : 0 < count G v := by omega
    rw [eq,flow_last G _ v hd]
    simp only [seen,scan_last]
    have hc : (∑ j, bit (decisions G M v j))=1 := (port_card G M v).trans h
    rw [hc]
    decide
  unfold pathFlow
  rw [dif_neg h0,dif_neg h1]
  simp only [orient,separatorArc,Bool.false_eq_true,ite_false,Bool.not_not]
  apply congrArg (seen G M v)
  exact Fin.ext (by change i.val-1+1=i.val; omega)

lemma orient_works {A : Fin m→Bool} {M : Finset (Fin m)} (h : matching G A M) :
    condition G A (orient G M) := by
  refine ⟨fun _ => rfl,?_,orient_l G M,?_,?_⟩
  · intro e he
    exact h.1 e (of_decide_eq_true he)
  · rintro ⟨v,j⟩
    rw [flow_pos G (orient G M) v j (orient_l G M),orient_p,orient_seen G M v (h.2 v),
      orient_seen G M v (h.2 v),seen_bit G M v (h.2 v) j.castSucc]
    have e := bit_not (seen G M v j.succ)
    rw [seen_bit G M v (h.2 v),scan_succ] at e
    omega
  · intro v
    by_contra! hn
    have h0 : count G v=0 := by omega
    have hsum : (∑ j, bit (decisions G M v j))=1 := (port_card G M v).trans (h.2 v)
    have hi : IsEmpty (Fin (count G v)) := h0 ▸ Fin.isEmpty
    rw [Finset.univ_eq_empty,Finset.sum_empty] at hsum
    contradiction

lemma agree_markers {A : Fin m→Bool} {s : Arc G→Bool} (h : condition G A s) (e : Fin m) (b : Bool) :
    s (markerArc G e b)=decide (e∈readMatch G s) := by
  have eq : decide (e∈readMatch G s)=s (markerArc G e true) := by
    have H : decide (e∈readMatch G s)=decide (s (markerArc G e true)=true) :=
      decide_eq_decide.mpr (readMatch_mem G s e)
    rw [H]
    cases s (markerArc G e true) <;> decide
  cases b
  · exact (h.1 e).trans eq.symm
  · exact eq.symm

lemma read_flow {A : Fin m→Bool} {s : Arc G→Bool} (h : condition G A s) (v : Fin n) :
    ∀ i, bit (pathFlow G s v i)=scanSum (decisions G (readMatch G s) v) i := by
  apply flow_eq_scan _ _ (flow_zero G s v)
  intro j
  have hPos := h.2.2.2.1 ⟨v,j⟩
  rw [flow_pos G s v j h.2.2.1] at hPos
  have p : s (portArc G ⟨v,j⟩)=decisions G (readMatch G s) v j :=
    agree_markers G h _ _
  rw [p] at hPos
  have eq := bit_not (pathFlow G s v j.succ)
  omega

lemma read_works {A : Fin m→Bool} {s : Arc G→Bool} (h : condition G A s) :
    matching G A (readMatch G s) := by
  refine ⟨fun e he => h.2.1 e ((readMatch_mem G s e).mp he),fun v => ?_⟩
  have he := read_flow G h v (Fin.last _)
  rw [flow_last G s v (h.2.2.2.2 v),scan_last] at he
  have eq : (∑ j, bit (decisions G (readMatch G s) v j))=
      ((readMatch G s).filter (fun e => G.a e=v ∨ G.b e=v)).card := port_card G _ _
  exact eq.symm.trans he.symm

lemma read_orient (M : Finset (Fin m)) : readMatch G (orient G M)=M := by
  ext e
  rw [readMatch_mem]
  change decide (e∈M)=true ↔ e∈M
  rw [decide_eq_true_eq]

lemma orient_read {A : Fin m→Bool} {s : Arc G→Bool} (h : condition G A s) :
    orient G (readMatch G s)=s := by
  funext e
  cases e with
  | inl e =>
    rcases e with ⟨e,b⟩
    exact (agree_markers G h e b).symm
  | inr e =>
    rcases e with ⟨x,b⟩
    let j : Fin (count G x.1+1) := ⟨x.2.val+1,by have := x.2.isLt; omega⟩
    have jl : j.val < count G x.1 := by have := x.2.isLt; dsimp [j]; omega
    have path : pathFlow G s x.1 j= !(s (separatorArc G x false)) := by
      unfold pathFlow
      have J₁ : j.val≠0 := by simp [j]
      have J₂ : j.val≠count G x.1 := jl.ne
      rw [dif_neg J₁,dif_neg J₂]
      have e : (⟨x.1,⟨j.val-1,by omega⟩⟩ : Link G)=x := Sigma.ext rfl (by
        simp only [heq_eq_eq]
        exact Fin.ext (by simp [j]))
      rw [e]
    have eq := read_flow G h x.1 j
    have eq' := seen_bit G (readMatch G s) x.1 ((read_works G h).2 _) j
    have E := bit_inj (eq'.trans eq.symm)
    rw [path] at E
    cases b
    · change (!(seen G (readMatch G s) x.1 j))=s (separatorArc G x false)
      rw [E,Bool.not_not]
    · change seen G (readMatch G s) x.1 j=s (separatorArc G x true)
      rw [E,h.2.2.1]

noncomputable def matchingEquiv (A : Fin m→Bool) :
    {M // matching G A M} ≃ {s // condition G A s} where
  toFun M := ⟨orient G M.val,orient_works G M.property⟩
  invFun s := ⟨readMatch G s.val,read_works G s.property⟩
  left_inv M := Subtype.ext (read_orient G M.val)
  right_inv s := Subtype.ext (orient_read G s.property)

end PathNetwork

section Reindex

variable {n m : ℕ} (G : Original n m)

abbrev nodeCt := Fintype.card (Node G)
abbrev arcCt := Fintype.card (Arc G)

noncomputable def nodeIdx : Node G ≃ Fin (nodeCt G) := Fintype.equivFin _
noncomputable def arcIdx : Arc G ≃ Fin (arcCt G) := Fintype.equivFin _

noncomputable def leftIdx (i : Fin (arcCt G)) : Fin (nodeCt G) :=
  nodeIdx G (source G ((arcIdx G).symm i))

noncomputable def rightIdx (i : Fin (arcCt G)) : Fin (nodeCt G) :=
  nodeIdx G (sink G ((arcIdx G).symm i))

noncomputable def siteAt (w : Node G) (i : Fin (arcCt G)) : Fin 3 :=
  if source G ((arcIdx G).symm i)=w then 1 else if sink G ((arcIdx G).symm i)=w then 2 else 0

noncomputable def shapeSite (w : Fin (nodeCt G)) := siteAt G ((nodeIdx G).symm w)

lemma site_eq (w : Fin (nodeCt G)) (e : Fin (arcCt G)) :
    shapeSite G w e = if leftIdx G e=w then 1 else if rightIdx G e=w then 2 else 0 := by
  unfold leftIdx rightIdx shapeSite siteAt
  have a : nodeIdx G (source G ((arcIdx G).symm e))=w ↔ source G ((arcIdx G).symm e)=(nodeIdx G).symm w :=
    (nodeIdx G).apply_eq_iff_eq_symm_apply
  have b : nodeIdx G (sink G ((arcIdx G).symm e))=w ↔ sink G ((arcIdx G).symm e)=(nodeIdx G).symm w :=
    (nodeIdx G).apply_eq_iff_eq_symm_apply
  simp only [a,b]

lemma site_degrees (w : Node G) : (active (siteAt G w)).card=degree G w := by
  classical
  apply Finset.card_bijective (arcIdx G).symm (arcIdx G).symm.bijective
  intro i
  unfold active incident
  rw [Finset.mem_filter,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and]
  unfold siteAt
  by_cases h₁ : source G ((arcIdx G).symm i)=w <;>
    by_cases h₂ : sink G ((arcIdx G).symm i)=w <;> simp [h₁,h₂]

lemma idx_degree (w : Fin (nodeCt G)) :
    (Finset.univ.filter (fun e => leftIdx G e=w ∨ rightIdx G e=w)).card =
    degree G ((nodeIdx G).symm w) := by
  classical
  apply Finset.card_bijective (arcIdx G).symm (arcIdx G).symm.bijective
  intro i
  simp only [incident,Finset.mem_filter,Finset.mem_univ,true_and,leftIdx,rightIdx,
    (nodeIdx G).apply_eq_iff_eq_symm_apply]

lemma total_sites : (∑ w : Fin (nodeCt G), (active (shapeSite G w)).card)=2*arcCt G := by
  unfold shapeSite
  simp_rw [site_degrees]
  rw [Equiv.sum_comp (nodeIdx G).symm (degree G),total_degree]

lemma active_small (w : Fin (nodeCt G)) : (active (shapeSite G w)).card ≤ 3 := by
  rw [shapeSite,site_degrees]
  exact degree_le G _

lemma of_card (k : Nat) : k • (1 : Fin 3) = Fin.ofNat 3 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [succ_nsmul,ih]
    apply Fin.ext
    change (k%3+1)%3=(k+1)%3
    omega

lemma elem_card {α : Type*} [Fintype α] (P : α→Prop) [DecidablePred P] :
    (∑ e : α, if P e then (1 : Fin 3) else 0) =
      Fin.ofNat 3 ((Finset.univ.filter P).card) := by
  rw [← Finset.sum_filter]
  simp [of_card]

lemma twice_mod (t : ℕ) : 2*(Fin.ofNat 3 t) = Fin.ofNat 3 (2*t) := by
  apply Fin.ext
  change (2*(t%3))%3=(2*t)%3
  omega

noncomputable def color (s : Arc G→Bool) : V (arcCt G)→Fin 3 :=
  expression (fun i => s ((arcIdx G).symm i))

lemma color_zero (s : Arc G→Bool) : color G s 0=0 := by simp [color,expression,form]

lemma color_proper (s : Arc G→Bool) : ∀ x y, Adj x y → color G s x≠color G s y :=
  (proper_iff_adj _).mp (expr_proper _)

lemma read_color (s : Arc G→Bool) (w : Node G) :
    color G s (siteAt G w)=Fin.ofNat 3 (2*positives G s w)-Fin.ofNat 3 (degree G w) := by
  classical
  have h (e : Arc G) : sg (s e)*siteAt G w (arcIdx G e) =
      2*(if pick G s e=w then 1 else 0)-(if source G e=w ∨ sink G e=w then 1 else 0) := by
    have ne := no_loop G e
    have hc : (arcIdx G).symm (arcIdx G e)=e := Equiv.symm_apply_apply _ _
    simp only [siteAt,hc]
    cases t : s e <;> by_cases hl : source G e=w <;> by_cases hr : sink G e=w
    all_goals first | exact False.elim (ne (hl.trans hr.symm)) | simp [sg,pick,t,hl,hr] <;> decide
  unfold color expression form
  rw [← Equiv.sum_comp (arcIdx G) (fun i => sg (s ((arcIdx G).symm i))*siteAt G w i)]
  simp only [Equiv.symm_apply_apply,h,Finset.sum_sub_distrib,← Finset.mul_sum,elem_card,twice_mod]
  rfl

noncomputable def allow : Node G→Fin 3→Bool
  | Sum.inl (Sum.inl v), c => decide (c=Fin.ofNat 3 2-Fin.ofNat 3 (degree G (portNode G v)))
  | Sum.inl (Sum.inr v), _ => decide (0 < count G v)
  | Sum.inr (Sum.inl _), c => decide (c≠0)
  | Sum.inr (Sum.inr s), c => decide (c=Fin.ofNat 3 2-Fin.ofNat 3 (degree G (chainNode G s)))

def parity : Node G→Fin 2
  | Sum.inl (Sum.inl _) => 1
  | Sum.inl (Sum.inr _) => 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr _) => 1

lemma count_one (t d : ℕ) (hd : t ≤ d) (h : d ≤ 3) :
    (Fin.ofNat 3 (2*t)-Fin.ofNat 3 d = Fin.ofNat 3 2-Fin.ofNat 3 d) ↔ t=1 := by
  rw [sub_left_inj]
  have ht := hd.trans h
  interval_cases t <;> decide

lemma count_even (t : ℕ) (ht : t ≤ 2) : Fin.ofNat 3 (2*t)-Fin.ofNat 3 2≠0 ↔ t%2=0 := by
  interval_cases t <;> decide

lemma permit_parity (w : Node G) (t : ℕ) (ht : t ≤ degree G w)
    (h : allow G w (Fin.ofNat 3 (2*t)-Fin.ofNat 3 (degree G w))=true) :
    t%2=(parity G w).val := by
  rcases w with (v | v) | (e | s)
  · change t%2=1
    have hp := (count_one t _ ht (degree_le G _)).mp (of_decide_eq_true h)
    omega
  · change t%2=0
    rw [show (Sum.inl (Sum.inr v) : Node G)=flagNode G v from rfl,deg_f] at ht
    omega
  · rw [show (Sum.inr (Sum.inl e) : Node G)=mark G e from rfl,deg_m] at ht
    change t%2=0
    have hn : Fin.ofNat 3 (2*t)-Fin.ofNat 3 (degree G (mark G e))≠0 := of_decide_eq_true h
    rw [deg_m] at hn
    exact (count_even t ht).mp hn
  · change t%2=1
    have hp := (count_one t _ ht (degree_le G _)).mp (of_decide_eq_true h)
    omega

lemma mark_table (a b : Bool) :
    (Fin.ofNat 3 (2*(bit (!a)+bit (!b)))-Fin.ofNat 3 2≠0 ↔ a=b) ∧
    (Fin.ofNat 3 (2*(bit (!a)+bit (!b)))-Fin.ofNat 3 2=1 ↔ a=true ∧ b=true) := by
  cases a <;> cases b <;> decide

lemma link_table (a b : Bool) : bit (!a)+bit (!b)=1 ↔ b= !a := by
  cases a <;> cases b <;> decide

lemma marked_color (s : Arc G→Bool) (e : Fin m) :
    color G s (siteAt G (mark G e))=1 ↔
      s (markerArc G e false)=true ∧ s (markerArc G e true)=true := by
  rw [read_color,pos_m,deg_m]
  exact (mark_table _ _).2

lemma allowed_condition (s : Arc G→Bool) (A : Fin m→Bool) :
    ((∀ w : Node G, allow G w (color G s (siteAt G w))=true) ∧
      ∀ e, color G s (siteAt G (mark G e))=1 → A e=true) ↔ condition G A s := by
  have marks (e : Fin m) :
      allow G (mark G e) (color G s (siteAt G (mark G e)))=true ↔
        s (markerArc G e false)=s (markerArc G e true) := by
    rw [read_color,pos_m,deg_m,mark,allow,decide_eq_true_eq]
    exact (mark_table _ _).1
  have links (e : Link G) :
      allow G (chainNode G e) (color G s (siteAt G (chainNode G e)))=true ↔
        s (separatorArc G e true)= !(s (separatorArc G e false)) := by
    rw [read_color]
    change decide (Fin.ofNat 3 (2*positives G s (chainNode G e))-Fin.ofNat 3 (degree G (chainNode G e))=
      Fin.ofNat 3 2-Fin.ofNat 3 (degree G (chainNode G e)))=true ↔ _
    rw [decide_eq_true_eq,count_one _ _ (positives_le _ _ _) (degree_le _ _),pos_l,link_table]
  have ports (v : Port G) :
      allow G (portNode G v) (color G s (siteAt G (portNode G v)))=true ↔ positives G s (portNode G v)=1 := by
    rw [read_color]
    change decide (Fin.ofNat 3 (2*positives G s (portNode G v))-Fin.ofNat 3 (degree G (portNode G v)) =
      Fin.ofNat 3 2-Fin.ofNat 3 (degree G (portNode G v)))=true ↔ _
    rw [decide_eq_true_eq,count_one _ _ (positives_le _ _ _) (degree_le _ _)]
  have flags (v : Fin n) : allow G (flagNode G v) (color G s (siteAt G (flagNode G v)))=true ↔ 0 < count G v := by
    change decide (0 < count G v)=true ↔ _
    rw [decide_eq_true_eq]
  constructor
  · rintro ⟨H,h⟩
    have h₁ (e : Fin m) := (marks e).mp (H (mark G e))
    refine ⟨h₁,fun e he => h e ((marked_color G s e).mpr ⟨(h₁ e).trans he,he⟩),
      fun e => (links e).mp (H (chainNode G e)),fun v => (ports v).mp (H (portNode G v)),
      fun v => (flags v).mp (H (flagNode G v))⟩
  · rintro ⟨h₁,h₂,h₃,h₄,h₅⟩
    refine ⟨?_,fun e he => h₂ e ((marked_color G s e).mp he).2⟩
    rintro ((v | v) | (e | e))
    · exact (ports v).mpr (h₄ v)
    · exact (flags v).mpr (h₅ v)
    · exact (marks e).mpr (h₁ e)
    · exact (links e).mpr (h₃ e)

noncomputable def markIdx (e : Fin m) := nodeIdx G (mark G e)

def fitsHost (U : Finset (V (arcCt G))) (hz : (0 : V (arcCt G))∈U)
    (hp : ∀ w, shapeSite G w∈U) (A : Fin m→Bool) (c : U→Fin 3) : Prop :=
  c ⟨0,hz⟩=0 ∧ (∀ x y : U, Adj x.val y.val → c x≠c y) ∧
    (∀ w, allow G ((nodeIdx G).symm w) (c ⟨shapeSite G w,hp w⟩)=true) ∧
    ∀ e, c ⟨shapeSite G (markIdx G e),hp (markIdx G e)⟩=1 → A e=true

lemma at_idx (w : Node G) : shapeSite G (nodeIdx G w)=siteAt G w := by simp [shapeSite]

lemma color_fits {A : Fin m→Bool} {s : Arc G→Bool} (h : condition G A s)
    {U : Finset (V (arcCt G))} (hz : (0 : V (arcCt G))∈U) (hp : ∀ w, shapeSite G w∈U) :
    fitsHost G U hz hp A (fun x => color G s x.val) := by
  have ⟨h₁,h₂⟩ := (allowed_condition G s A).mpr h
  refine ⟨color_zero G s,fun x y => color_proper G s x.val y.val,?_,?_⟩
  · intro w
    exact h₁ ((nodeIdx G).symm w)
  · intro e he
    apply h₂ e
    simpa only [markIdx,at_idx G] using he

lemma color_fits_back {A : Fin m→Bool} {s : Arc G→Bool}
    {U : Finset (V (arcCt G))} {hz : (0 : V (arcCt G))∈U} {hp : ∀ w, shapeSite G w∈U}
    (h : fitsHost G U hz hp A (fun x => color G s x.val)) : condition G A s := by
  apply (allowed_condition G s A).mp
  constructor
  · intro w
    simpa only [at_idx G,Equiv.symm_apply_apply] using h.2.2.1 (nodeIdx G w)
  · intro e he
    apply h.2.2.2 e
    simpa only [markIdx,at_idx G] using he

lemma recover_color {U : Finset (V (arcCt G))} {hz : (0 : V (arcCt G))∈U} {hp : ∀ w, shapeSite G w∈U}
    (ext : ∀ f : U→Fin 3, (∀ x y : U, Adj x.val y.val → f x≠f y) →
      ∃! g : V (arcCt G)→Fin 3, (∀ x y, Adj x y → g x≠g y) ∧ ∀ x : U, g x.val=f x)
    (A : Fin m→Bool) :
    ∃ F : {M // matching G A M} ≃ {c // fitsHost G U hz hp A c},
      ∀ M e, (F M).val ⟨shapeSite G (markIdx G e),hp (markIdx G e)⟩=1 ↔ e∈M.val := by
  classical
  let mk (s : {s // condition G A s}) : {c // fitsHost G U hz hp A c} :=
    ⟨fun x => color G s.val x.val,color_fits G s.property hz hp⟩
  have f_inj : Function.Injective mk := by
    intro s t eq
    have he := congrArg Subtype.val eq
    change (fun x : U => color G s.val x.val)=(fun x : U => color G t.val x.val) at he
    obtain ⟨g,hg,huniq⟩ := ext (mk s).val (mk s).property.2.1
    have sExt := huniq (color G s.val) ⟨color_proper G s.val,fun _ => rfl⟩
    have tExt := huniq (color G t.val) ⟨color_proper G t.val,fun x => (congrFun he x).symm⟩
    have eq : color G s.val=color G t.val := sExt.trans tExt.symm
    apply Subtype.ext
    funext e
    have h := congrFun eq (u (arcIdx G e))
    simp only [color,expression,form_unit,Equiv.symm_apply_apply] at h
    have sg_inj : Function.Injective sg := by intro a b; cases a <;> cases b <;> decide
    exact sg_inj h
  have f_surj : Function.Surjective mk := by
    intro f
    obtain ⟨g,⟨hg,hcons⟩,_⟩ := ext f.val f.property.2.1
    have hroot : g 0=0 := (hcons ⟨0,hz⟩).trans f.property.1
    let s (e : Arc G) : Bool := decide (g (u (arcIdx G e))=1)
    have he : color G s=g := by
      have hh := c_eq g hroot ((proper_iff_adj _).mpr hg)
      unfold color
      simpa only [s,Equiv.apply_symm_apply] using hh
    have fit : fitsHost G U hz hp A (fun x => color G s x.val) := by
      have e : (fun x : U => color G s x.val)=f.val := by funext x; rw [he]; exact hcons x
      rw [e]
      exact f.property
    refine ⟨⟨s,color_fits_back G fit⟩,Subtype.ext ?_⟩
    funext x
    change color G s x.val=f.val x
    rw [he]
    exact hcons x
  let E := Equiv.ofBijective mk ⟨f_inj,f_surj⟩
  refine ⟨(matchingEquiv G A).trans E,fun M e => ?_⟩
  change color G (orient G M.val) (shapeSite G (markIdx G e))=1 ↔ e∈M.val
  rw [markIdx,at_idx G,marked_color]
  change (decide (e∈M.val)=true ∧ decide (e∈M.val)=true) ↔ _
  simp only [decide_eq_true_eq,and_self]

end Reindex

end PEqualNP.Outside.L_lib_1740_aux

theorem PEqualNP.Outside.L_lib_1740 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n m : Nat) (u v : Fin m → Fin n), (∀ e, u e ≠ v e) →
  ∃ (k q : Nat) (l r : Fin q → Fin k) (side : Fin k → Bool)
    (mark : Fin m → Fin k) (L : Fin k → Fin 3 → Bool) (p : Fin k → Fin 2),
    let V := Fin q → Fin 3
    let deg := fun w => (Finset.univ.filter (fun e => l e = w ∨ r e = w)).card
    let site := fun w e => if l e = w then (1 : Fin 3) else if r e = w then 2 else 0
    let adj := fun (x y : V) => (Finset.univ.filter (fun e => x e ≠ y e)).card = 1
    k ≤ 5*m+2*n ∧ q ≤ 6*m+2*n ∧ (∀ e, side (l e) ≠ side (r e)) ∧
    (∀ e f, ((l e = l f ∧ r e = r f) ∨ (l e = r f ∧ r e = l f)) → e = f) ∧
    Function.Injective mark ∧ (∀ w, deg w ≤ 3) ∧
    (∀ t, deg (mark t) = 2 ∧ ∀ a, L (mark t) a = decide (a ≠ 0)) ∧
    (∀ w t, t ≤ deg w → L w (Fin.ofNat 3 (2*t) - Fin.ofNat 3 (deg w)) = true →
      t % 2 = (p w).val) ∧
    ∃ (U : Finset V) (hz : (0 : V) ∈ U) (hp : ∀ w, site w ∈ U),
      U.card ≤ 1+6*q ∧
      (∀ f : U → Fin 3, (∀ x y : U, adj x.val y.val → f x ≠ f y) →
        ∃! c : V → Fin 3, (∀ x y, adj x y → c x ≠ c y) ∧ ∀ x : U, c x.val = f x) ∧
      ∀ A : Fin m → Bool,
        let matching := fun (M : Finset (Fin m)) =>
          (∀ e ∈ M, A e = true) ∧ ∀ w, (M.filter (fun e => u e = w ∨ v e = w)).card = 1
        let fits := fun (c : U → Fin 3) =>
          c ⟨0,hz⟩ = 0 ∧ (∀ x y : U, adj x.val y.val → c x ≠ c y) ∧
          (∀ w, L w (c ⟨site w,hp w⟩) = true) ∧
          ∀ e, c ⟨site (mark e),hp (mark e)⟩ = 1 → A e = true
        ∃ F : {M // matching M} ≃ {c // fits c},
          ∀ M e, (F M).val ⟨site (mark e),hp (mark e)⟩ = 1 ↔ e ∈ M.val := by
  open PEqualNP.Outside.L_lib_1740_aux in
  dsimp only
  intro n m u v h
  classical
  let G : Original n m := ⟨u,v,h⟩
  let k := nodeCt G
  let q := arcCt G
  let side (w : Fin k) := shore G ((nodeIdx G).symm w)
  let L (w : Fin k) := allow G ((nodeIdx G).symm w)
  let p (w : Fin k) := parity G ((nodeIdx G).symm w)
  have rawDeg (w : Fin k) :
      (@Finset.filter (Fin q) (fun j => leftIdx G j=w ∨ rightIdx G j=w)
        (fun _ => Classical.propDecidable _) Finset.univ).card=degree G ((nodeIdx G).symm w) := by
    have eq : @Finset.filter (Fin q) (fun j => leftIdx G j=w ∨ rightIdx G j=w)
        (fun _ => Classical.propDecidable _) Finset.univ =
        Finset.univ.filter (fun j => leftIdx G j=w ∨ rightIdx G j=w) := by
      ext j
      simp only [Finset.mem_filter]
    rw [eq,idx_degree]
  have rawSite (w : Fin k) :
      (fun j : Fin q => @ite (Fin 3) (leftIdx G j=w) (Classical.propDecidable _) 1
        (@ite (Fin 3) (rightIdx G j=w) (Classical.propDecidable _) 2 0))=shapeSite G w := by
    funext j
    rw [site_eq]
    by_cases h₁ : leftIdx G j=w <;> by_cases h₂ : rightIdx G j=w <;>
      simp only [h₁,h₂,ite_true,ite_false]
  have rawAdj (x y : V q) : (@Finset.filter (Fin q) (fun j => x j≠y j)
      (fun _ => Classical.propDecidable _) Finset.univ).card=1 ↔ Adj x y := by
    unfold Adj
    have eq : @Finset.filter (Fin q) (fun j => x j≠y j)
        (fun _ => Classical.propDecidable _) Finset.univ =
        Finset.univ.filter (fun j => x j≠y j) := by
      ext j
      simp only [Finset.mem_filter]
    rw [eq]
  refine ⟨k,q,leftIdx G,rightIdx G,side,markIdx G,L,p,?_⟩
  simp only [rawDeg,rawSite,rawAdj]
  have lr (i : Fin q) : side (leftIdx G i)=false ∧ side (rightIdx G i)=true := by
    simpa only [side,leftIdx,rightIdx,Equiv.symm_apply_apply] using endpoint_sides G ((arcIdx G).symm i)
  refine ⟨n_card G,a_card G,(fun i h => by rw [(lr i).1,(lr i).2] at h; cases h),
    ?_,?_,(fun w => degree_le G _),?_,(fun w t ht h => permit_parity G _ t ht h),?_⟩
  · intro i j h
    rcases h with h | h
    · apply (arcIdx G).symm.injective
      exact simple G _ _ ((nodeIdx G).injective h.1) ((nodeIdx G).injective h.2)
    · have he := congrArg side h.1
      rw [(lr i).1,(lr j).2] at he
      cases he
  · intro i j h
    have he := (nodeIdx G).injective h
    exact Sum.inl.inj (Sum.inr.inj he)
  · intro e
    refine ⟨?_,?_⟩
    · simpa only [markIdx,Equiv.symm_apply_apply] using deg_m G e
    · intro a
      simp only [L,markIdx,Equiv.symm_apply_apply]
      exact decide_eq_decide.mpr Iff.rfl
  · obtain ⟨U,hz,hp,hcard,he⟩ := host_exists (shapeSite G) (active_small G) (total_sites G).le
    refine ⟨U,hz,hp,hcard,he,?_⟩
    intro A
    have match_eq (M : Finset (Fin m)) :
        ((∀ e∈M, A e=true) ∧ ∀ w : Fin n, (@Finset.filter (Fin m)
          (fun e => u e=w ∨ v e=w) (fun _ => Classical.propDecidable _) M).card=1) ↔ matching G A M := by
      unfold matching
      have hFilter (w : Fin n) :
          @Finset.filter (Fin m) (fun e => u e=w ∨ v e=w) (fun _ => Classical.propDecidable _) M =
            M.filter (fun e => G.a e=w ∨ G.b e=w) := by
        ext e
        simp only [Finset.mem_filter,G]
      simp only [hFilter]
    obtain ⟨F,hF⟩ := recover_color G (hz:=hz) (hp:=hp) he A
    let emb := Equiv.subtypeEquivRight match_eq
    let raw (w : Fin k) : V q := fun j => @ite (Fin 3) (leftIdx G j=w) (Classical.propDecidable _) 1
      (@ite (Fin 3) (rightIdx G j=w) (Classical.propDecidable _) 2 0)
    have raw_eq (w : Fin k) : raw w=shapeSite G w := rawSite w
    have hr (w : Fin k) : raw w∈U := (raw_eq w).symm ▸ hp w
    let rawV (w : Fin k) : U := ⟨raw w,hr w⟩
    have ev (w : Fin k) : rawV w=(⟨shapeSite G w,hp w⟩ : U) := Subtype.ext (raw_eq w)
    let adj0 (x y : V q) : Prop :=
      (@Finset.filter (Fin q) (fun j => x j≠y j) (fun _ => Classical.propDecidable _) Finset.univ).card=1
    let fit0 (c : U→Fin 3) : Prop :=
      c ⟨0,hz⟩=0 ∧ (∀ x y : U, adj0 x.val y.val → c x≠c y) ∧
      (∀ w, L w (c (rawV w))=true) ∧
      ∀ e, c (rawV (markIdx G e))=1 → A e=true
    have fitEq (c : U→Fin 3) : fitsHost G U hz hp A c ↔ fit0 c := by
      unfold fitsHost fit0 adj0
      simp only [rawAdj,ev]
      rfl
    let emb2 := Equiv.subtypeEquivRight fitEq
    refine ⟨emb.trans (F.trans emb2),fun M e => ?_⟩
    exact hF (emb M) e
