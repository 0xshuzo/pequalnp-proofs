import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3385_aux

def loc (w x : Bool) : Fin 18 → Fin 18 :=
  if w then
    if x then ![1,14,3,10,0,7,5,8,6,12,9,11,2,13,17,15,4,16]
    else ![1,10,12,3,5,7,4,14,0,15,17,6,9,13,11,8,2,16]
  else
    if x then id
    else ![0,4,12,15,5,1,6,13,14,11,3,16,7,8,10,9,2,17]

lemma loc_bij : ∀ w x, Function.Bijective (loc w x) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide +kernel

noncomputable def localPerm (w x : Bool) : Equiv.Perm (Fin 18) :=
  Equiv.ofBijective (loc w x) (loc_bij w x)

def next (i : Fin 18) : Fin 18 := ⟨(i.val+1)%18, Nat.mod_lt _ (by decide)⟩

lemma local_disjoint : ∀ x y i j,
    ¬ ((loc false x i = loc true y j ∧ loc false x (next i) = loc true y (next j)) ∨
      (loc false x i = loc true y (next j) ∧ loc false x (next i) = loc true y j)) := by
  decide +kernel

lemma local_start : ∀ w x y, loc w x 0 = loc w y 0 := by decide +kernel

def colors (x y : Bool) : Fin 18 → Fin 3 :=
  if x then ![0,1,2,0,2,1,2,0,1,0,2,0,1,2,1,2,0,1]
  else if y then ![0,1,2,1,1,0,2,2,1,1,2,0,0,0,2,2,0,1]
  else ![0,1,2,1,1,0,2,2,1,0,2,0,0,1,2,2,0,1]

lemma local_coloring : ∀ x y, ¬ (x = true ∧ y = true) → ∀ i,
    colors x y (loc false x i) ≠ colors x y (loc false x (next i)) ∧
    colors x y (loc true y i) ≠ colors x y (loc true y (next i)) := by decide +kernel

lemma local_ends : ∀ w x y z,
    colors x y (loc w z 17) = (if w then 0 else 1) ∧
    colors x y (loc w z 0) = (if w then 1 else 0) := by decide +kernel

lemma no_four : ∀ d : Fin 4 → Fin 3,
    ¬ (d 0 ≠ d 1 ∧ d 0 ≠ d 2 ∧ d 0 ≠ d 3 ∧ d 1 ≠ d 2 ∧ d 1 ≠ d 3 ∧ d 2 ≠ d 3) := by
  decide +kernel

def block (t : ℕ) : Fin t × Fin 18 ≃ Fin (18*t) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm t 18))

lemma block_val {t : ℕ} (b : Fin t) (i : Fin 18) :
    (block t (b,i)).val = i.val + 18 * b.val := rfl

noncomputable def inBlocks {t : ℕ} (w : Bool) (x : Fin t → Bool) :
    Equiv.Perm (Fin t × Fin 18) where
  toFun p := (p.1, localPerm w (x p.1) p.2)
  invFun p := (p.1, (localPerm w (x p.1)).symm p.2)
  left_inv p := by simp
  right_inv p := by simp

noncomputable def encode {t : ℕ} (w : Bool) (x : Fin t → Bool) : Equiv.Perm (Fin (18*t)) :=
  (block t).symm.trans ((inBlocks w x).trans (block t))

lemma encode_at {t : ℕ} (w : Bool) (x : Fin t → Bool) (b : Fin t) (i : Fin 18) :
    encode w x (block t (b,i)) = block t (b, loc w (x b) i) := by
  simp only [encode, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

def Step {n : ℕ} (cyclic : Bool) (i j : Fin n) : Prop :=
  j.val = i.val+1 ∨ (cyclic = true ∧ i.val+1 = n ∧ j.val = 0)

lemma local_shape {t : ℕ} {c : Bool} {a b : Fin t} {i j : Fin 18}
    (h : Step c (block t (a,i)) (block t (b,j))) :
    (b = a ∧ j.val = i.val+1) ∨ (i = 17 ∧ j = 0) := by
  have hi := i.isLt
  have hj := j.isLt
  have ha := a.isLt
  have hb := b.isLt
  unfold Step at h
  simp only [block_val] at h
  rcases h with h | ⟨_, h₁, h₂⟩
  · by_cases hab : b = a
    · exact Or.inl ⟨hab, by subst b; omega⟩
    · have hval : b.val ≠ a.val := fun h => hab (Fin.ext h)
      exact Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · exact Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

lemma next_of_step {i j : Fin 18} (h : j.val = i.val+1) : next i = j := by
  apply Fin.ext
  unfold next
  dsimp
  rw [← h, Nat.mod_eq_of_lt j.isLt]

def site {t : ℕ} (v : Fin (18*t)) : Fin 18 := ((block t).symm v).2

lemma site_block {t : ℕ} (b : Fin t) (i : Fin 18) : site (block t (b,i)) = i := by simp [site]

lemma project {t : ℕ} (w : Bool) (x : Fin t → Bool) {u v : Fin (18*t)} (h : Step true u v) :
    ∃ b : Fin t, ∃ i : Fin 18,
      site (encode w x u) = loc w (x b) i ∧
      site (encode w x v) = loc w (x b) (next i) := by
  obtain ⟨⟨b,i⟩, rfl⟩ := (block t).surjective u
  obtain ⟨⟨b',j⟩, rfl⟩ := (block t).surjective v
  refine ⟨b, i, by rw [encode_at, site_block], ?_⟩
  rw [encode_at, site_block]
  rcases local_shape h with ⟨rfl, hh⟩ | ⟨rfl, rfl⟩
  · rw [next_of_step hh]
  · change loc w (x b') 0 = loc w (x b) 0
    exact local_start w _ _

def Edge {n : ℕ} (p : Equiv.Perm (Fin n)) (u v : Fin n) : Prop :=
  ∃ i j : Fin n, Step true i j ∧ ((p i = u ∧ p j = v) ∨ (p i = v ∧ p j = u))

lemma disjoint {t : ℕ} (x y : Fin t → Bool) (u v : Fin (18*t)) :
    ¬ (Edge (encode false x) u v ∧ Edge (encode true y) u v) := by
  rintro ⟨⟨i,j,hs,ha⟩, ⟨k,l,ht,hb⟩⟩
  obtain ⟨p,a,h₀,h₁⟩ := project false x hs
  obtain ⟨q,b,h₂,h₃⟩ := project true y ht
  have hleft : (loc false (x p) a = site u ∧ loc false (x p) (next a) = site v) ∨
      (loc false (x p) a = site v ∧ loc false (x p) (next a) = site u) := by
    rcases ha with ⟨s,t⟩ | ⟨s,t⟩
    · exact Or.inl ⟨h₀.symm.trans (congrArg site s), h₁.symm.trans (congrArg site t)⟩
    · exact Or.inr ⟨h₀.symm.trans (congrArg site s), h₁.symm.trans (congrArg site t)⟩
  have hright : (loc true (y q) b = site u ∧ loc true (y q) (next b) = site v) ∨
      (loc true (y q) b = site v ∧ loc true (y q) (next b) = site u) := by
    rcases hb with ⟨s,t⟩ | ⟨s,t⟩
    · exact Or.inl ⟨h₂.symm.trans (congrArg site s), h₃.symm.trans (congrArg site t)⟩
    · exact Or.inr ⟨h₂.symm.trans (congrArg site s), h₃.symm.trans (congrArg site t)⟩
  apply local_disjoint (x p) (y q) a b
  rcases hleft with ⟨s₁,t₁⟩ | ⟨s₁,t₁⟩ <;> rcases hright with ⟨s₂,t₂⟩ | ⟨s₂,t₂⟩
  · exact Or.inl ⟨s₁.trans s₂.symm, t₁.trans t₂.symm⟩
  · exact Or.inr ⟨s₁.trans t₂.symm, t₁.trans s₂.symm⟩
  · exact Or.inr ⟨s₁.trans t₂.symm, t₁.trans s₂.symm⟩
  · exact Or.inl ⟨s₁.trans s₂.symm, t₁.trans t₂.symm⟩

def Proper {n : ℕ} (c : Fin n → Fin 3) (p : Equiv.Perm (Fin n)) (cyclic : Bool) : Prop :=
  ∀ i j : Fin n, Step cyclic i j → c (p i) ≠ c (p j)

lemma colorable {t : ℕ} (x y : Fin t → Bool) (b : Bool)
    (h : ∀ i, ¬ (x i = true ∧ y i = true)) :
    ∃ c, Proper c (encode false x) b ∧ Proper c (encode true y) b := by
  let paint : Fin (18*t) → Fin 3 := fun u =>
    let p := (block t).symm u
    colors (x p.1) (y p.1) p.2
  have paint_at (a : Fin t) (i : Fin 18) :
      paint (block t (a,i)) = colors (x a) (y a) i := by simp [paint]
  have valid (w : Bool) : Proper paint (encode w (if w then y else x)) b := by
    intro i j hij
    obtain ⟨⟨a,u⟩, rfl⟩ := (block t).surjective i
    obtain ⟨⟨a',v⟩, rfl⟩ := (block t).surjective j
    simp only [encode_at, paint_at]
    rcases local_shape hij with ⟨he, hn⟩ | ⟨rfl, rfl⟩
    · subst a'
      rw [← next_of_step hn]
      have good := local_coloring (x a) (y a) (h a) u
      cases w
      · exact good.1
      · exact good.2
    · rw [(local_ends w (x a) (y a) ((if w then y else x) a)).1,
        (local_ends w (x a') (y a') ((if w then y else x) a')).2]
      cases w <;> decide
  exact ⟨paint, valid false, valid true⟩

lemma noncolorable {t : ℕ} (x y : Fin t → Bool) (b : Bool)
    {c : Fin (18*t) → Fin 3} (hA : Proper c (encode false x) b)
    (hB : Proper c (encode true y) b) (p : Fin t) (xp : x p = true) (yp : y p = true) :
    False := by
  let d : Fin 18 → Fin 3 := fun i => c (block t (p,i))
  have pair (i j : Fin 18) (h : j.val = i.val+1) :
      d (loc false true i) ≠ d (loc false true j) ∧
      d (loc true true i) ≠ d (loc true true j) := by
    have step : Step b (block t (p,i)) (block t (p,j)) := by
      apply Or.inl
      simp only [block_val, h]
      omega
    constructor
    · simpa only [encode_at, xp, d] using hA _ _ step
    · simpa only [encode_at, yp, d] using hB _ _ step
  have h56 : d 5 ≠ d 6 := (pair 5 6 (by decide)).1
  have h67 : d 6 ≠ d 7 := (pair 6 7 (by decide)).1
  have h78 : d 7 ≠ d 8 := (pair 7 8 (by decide)).1
  have h75 : d 7 ≠ d 5 := (pair 5 6 (by decide)).2
  have h58 : d 5 ≠ d 8 := (pair 6 7 (by decide)).2
  have h86 : d 8 ≠ d 6 := (pair 7 8 (by decide)).2
  exact no_four (fun i => d (![5,6,7,8] i)) ⟨h56,h75.symm,h58,h67,h86.symm,h78⟩

end PEqualNP.Outside.L_lib_3385_aux

theorem PEqualNP.Outside.L_lib_3385 :
    ∀ t : Nat, 0 < t →
  let W := Fin t → Bool
  let N := 18*t
  let order := Equiv.Perm (Fin N)
  let proper := fun (c : Fin N → Fin 3) (p : order) (cyclic : Bool) =>
    ∀ i j : Fin N, (j.val = i.val+1 ∨ (cyclic = true ∧ i.val+1 = N ∧ j.val = 0)) →
      c (p i) ≠ c (p j)
  let edge := fun (p : order) (u v : Fin N) =>
    ∃ i j : Fin N, (j.val = i.val+1 ∨ (i.val+1 = N ∧ j.val = 0)) ∧
      ((p i = u ∧ p j = v) ∨ (p i = v ∧ p j = u))
  ∃ A B : W → order, ∀ x y,
    (∀ u v, ¬(edge (A x) u v ∧ edge (B y) u v)) ∧ ∀ cyclic : Bool,
    (∀ i, ¬(x i = true ∧ y i = true)) ↔
      ∃ c, proper c (A x) cyclic ∧ proper c (B y) cyclic := by
  intro t _
  refine ⟨PEqualNP.Outside.L_lib_3385_aux.encode false,
    PEqualNP.Outside.L_lib_3385_aux.encode true, fun x y => ⟨?_, ?_⟩⟩
  · intro u v
    rintro ⟨⟨i,j,ha,he⟩,⟨k,l,hb,hf⟩⟩
    have step (i j : Fin (18*t)) (h : j.val = i.val+1 ∨ (i.val+1 = 18*t ∧ j.val = 0)) :
        PEqualNP.Outside.L_lib_3385_aux.Step true i j := by
      rcases h with h | ⟨h₁,h₂⟩
      · exact Or.inl h
      · exact Or.inr ⟨rfl,h₁,h₂⟩
    exact PEqualNP.Outside.L_lib_3385_aux.disjoint x y u v ⟨⟨i,j,step i j ha,he⟩,⟨k,l,step k l hb,hf⟩⟩
  · intro cyclic
    constructor
    · exact PEqualNP.Outside.L_lib_3385_aux.colorable x y cyclic
    · rintro ⟨c,ha,hb⟩ p ⟨xp,yp⟩
      exact PEqualNP.Outside.L_lib_3385_aux.noncolorable x y cyclic ha hb p xp yp
