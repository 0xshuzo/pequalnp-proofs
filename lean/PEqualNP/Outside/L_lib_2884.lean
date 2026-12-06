import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2884

def mid (a b c : Nat) := max (min a b) (min (max a b) c)
theorem mid_mem (a b c : Nat) : mid a b c = a ∨ mid a b c = b ∨ mid a b c = c := by
  simp only [mid]; omega

theorem mid_le (a b c t : Nat) : mid a b c ≤ t → (a ≤ t ∧ b ≤ t) ∨ (a ≤ t ∧ c ≤ t) ∨ (b ≤ t ∧ c ≤ t) := by
  simp only [mid]; omega

theorem le_mid (a b c t : Nat) : t ≤ mid a b c → (t ≤ a ∧ t ≤ b) ∨ (t ≤ a ∧ t ≤ c) ∨ (t ≤ b ∧ t ≤ c) := by
  simp only [mid]; omega

theorem quad (x₁ x₂ y₁ y₂ z₁ z₂ a b : Nat) (l t : Bool)
    (hx : mid x₁ y₁ z₁ = a) (hy : mid x₂ y₂ z₂ = b) :
    ((if l then x₁ ≤ a else a ≤ x₁) ∧ (if t then x₂ ≤ b else b ≤ x₂)) ∨
    ((if l then y₁ ≤ a else a ≤ y₁) ∧ (if t then y₂ ≤ b else b ≤ y₂)) ∨
    ((if l then z₁ ≤ a else a ≤ z₁) ∧ (if t then z₂ ≤ b else b ≤ z₂)) := by
  cases l <;> cases t <;> simp_all [mid] <;> omega

theorem choose_mid (a b x y u v : Nat)
    (h1 : if decide (a ≤ x) then u ≤ a else a ≤ u)
    (h2 : if decide (b ≤ y) then v ≤ b else b ≤ v) :
    mid a x u = a ∧ mid y b v = b := by
  by_cases hx : a ≤ x <;> by_cases hy : b ≤ y <;> simp [hx,hy] at h1 h2 <;> unfold mid <;> omega

def gen {n m} (R : Fin n → Fin m → Prop) (p : Fin n × Fin m) : Prop :=
  ∃ x y z : Fin n × Fin m, R x.1 x.2 ∧ R y.1 y.2 ∧ R z.1 z.2 ∧ p.1.val = mid x.1.val y.1.val z.1.val ∧ p.2.val = mid x.2.val y.2.val z.2.val

def good {n m} (R : Fin n → Fin m → Prop) (a : Fin n) (b : Fin m) : Prop :=
  (∃ y, R a y) ∧ (∃ x, R x b) ∧ ∀ l t : Bool, ∃ x y, R x y ∧ (if l then x ≤ a else a ≤ x) ∧ (if t then y ≤ b else b ≤ y)

theorem characterize {n m} (R : Fin n → Fin m → Prop) (a : Fin n) (b : Fin m) : gen R (a,b) ↔ good R a b := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,h1,h2⟩
    dsimp at h1 h2
    have ex := mid_mem x.1.val y.1.val z.1.val
    have ey := mid_mem x.2.val y.2.val z.2.val
    refine ⟨?_, ?_, ?_⟩
    · rcases ex with h | h | h
      · have : a = x.1 := Fin.ext (h1.trans h); subst a; exact ⟨x.2,hx⟩
      · have : a = y.1 := Fin.ext (h1.trans h); subst a; exact ⟨y.2,hy⟩
      · have : a = z.1 := Fin.ext (h1.trans h); subst a; exact ⟨z.2,hz⟩
    · rcases ey with h | h | h
      · have : b = x.2 := Fin.ext (h2.trans h); subst b; exact ⟨x.1,hx⟩
      · have : b = y.2 := Fin.ext (h2.trans h); subst b; exact ⟨y.1,hy⟩
      · have : b = z.2 := Fin.ext (h2.trans h); subst b; exact ⟨z.1,hz⟩
    · intro l t
      have H := quad x.1.val x.2.val y.1.val y.2.val z.1.val z.2.val a.val b.val l t h1.symm h2.symm
      rcases H with h | h | h
      · exact ⟨x.1,x.2,hx, by cases l <;> simpa using h.1, by cases t <;> simpa using h.2⟩
      · exact ⟨y.1,y.2,hy, by cases l <;> simpa using h.1, by cases t <;> simpa using h.2⟩
      · exact ⟨z.1,z.2,hz, by cases l <;> simpa using h.1, by cases t <;> simpa using h.2⟩
  · rintro ⟨⟨y,hy⟩,⟨x,hx⟩,hq⟩
    obtain ⟨u,v,huv,hu,hv⟩ := hq (decide (a ≤ x)) (decide (b ≤ y))
    have h := choose_mid a.val b.val x.val y.val u.val v.val (by simpa using hu) (by simpa using hv)
    refine ⟨(a,y),(x,b),(u,v),hy,hx,huv, ?_, ?_⟩
    · exact h.1.symm
    · exact h.2.symm

theorem closed {n m} (R : Fin n → Fin m → Prop) (p : Fin n × Fin m) : gen (fun a b => gen R (a,b)) p ↔ gen R p := by
  rcases p with ⟨a,b⟩
  constructor
  · intro h
    apply (characterize R a b).mpr
    have H := (characterize (fun a b => gen R (a,b)) a b).mp h
    rcases H with ⟨⟨y,hy⟩,⟨x,hx⟩,hq⟩
    refine ⟨((characterize R a y).mp hy).1, ((characterize R x b).mp hx).2.1, ?_⟩
    intro l t
    obtain ⟨x,y,hxy,h1,h2⟩ := hq l t
    obtain ⟨u,v,huv,h3,h4⟩ := ((characterize R x y).mp hxy).2.2 l t
    refine ⟨u,v,huv,?_,?_⟩
    · cases l <;> simp_all <;> omega
    · cases t <;> simp_all <;> omega
  · intro h
    exact ⟨(a,b),(a,b),(a,b),h,h,h, by simp [mid], by simp [mid]⟩

end PEqualNP.Outside.L_lib_2884

theorem PEqualNP.Outside.L_lib_2884 : (∀ (n m : Nat) (R : Fin n → Fin m → Prop),
  let mid := fun (a b c : Nat) => max (min a b) (min (max a b) c)
  let op := fun (x y z : Fin n × Fin m) (p : Fin n × Fin m) =>
    p.1.val = mid x.1.val y.1.val z.1.val ∧ p.2.val = mid x.2.val y.2.val z.2.val
  let gen := fun (S : Fin n → Fin m → Prop) (p : Fin n × Fin m) =>
    ∃ x y z, S x.1 x.2 ∧ S y.1 y.2 ∧ S z.1 z.2 ∧ op x y z p
  let H := fun (a : Fin n) (b : Fin m) => gen R (a,b)
  (∀ p, gen H p ↔ H p.1 p.2) ∧
  ∀ (a : Fin n) (b : Fin m), H a b ↔
    (∃ y, R a y) ∧ (∃ x, R x b) ∧
    (∀ l t : Bool, ∃ x y, R x y ∧
      (if l then x ≤ a else a ≤ x) ∧ (if t then y ≤ b else b ≤ y))) := by
  intro n m R
  exact ⟨PEqualNP.Outside.L_lib_2884.closed R, PEqualNP.Outside.L_lib_2884.characterize R⟩
