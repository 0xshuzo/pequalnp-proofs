import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_139320_aux
namespace E3
def R4 (c u v : Bool) : Bool := cond c (u || v) (u && v)
def X5 : Bool → Nat
 | true => 1
 | false => 0
theorem z3 (c u v : Bool) : R4 c u v = R4 c v u := by
 cases c <;> cases u <;> cases v <;> rfl
theorem d12 {c u I8 v : Bool} (h : R4 c u v ≠ R4 c I8 v) :
  R4 c u v = u ∧ R4 c I8 v = I8 ∧ v = !c := by
 cases c <;> cases u <;> cases I8 <;> cases v <;> simp_all [R4]
theorem G53 {c u v I8 D4 : Bool} (h1 : R4 c u v = true) (h2 : R4 c I8 D4 = false) :
  (u = true ∧ I8 = false) ∨ (v = true ∧ D4 = false) := by
 cases c <;> cases u <;> cases v <;> cases I8 <;> cases D4 <;> simp_all [R4]
theorem A2 {u v : Bool} (h : u ≠ v) : (!u) ≠ (!v) := by
 cases u <;> cases v <;> simp_all
def G9 {W : Type} [DecidableEq W] (k : Bool) (w : W) (X : Finset W) : Finset W := cond k X (X.erase w)
theorem Z3 {W : Type} [DecidableEq W] {k : Bool} {w v : W} {X : Finset W} :
  v ∈ G9 k w X ↔ v ∈ X ∧ (v = w → k = true) := by
 cases k
 ·simp only [G9, Bool.cond_false, Finset.mem_erase]
  constructor
  ·rintro ⟨h1, h2⟩
   exact ⟨h2, fun h => absurd h h1⟩
  ·rintro ⟨h1, h2⟩
   exact ⟨fun h => Bool.false_ne_true (h2 h), h1⟩
 ·simp [G9]
theorem K8 {W : Type} [DecidableEq W] (k : Bool) {w : W} {X : Finset W} (h : w ∈ X) :
  (G9 k w X).card + 1 = X.card + X5 k := by
 cases k
 ·simp only [G9, Bool.cond_false, X5, Finset.card_erase_add_one h, Nat.add_zero]
 ·simp only [G9, Bool.cond_true, X5]
theorem f9 {W : Type} [DecidableEq W] (X : Finset W) (w : W) : X.card ≤ (X.erase w).card + 1 := by
 by_cases h : w ∈ X
 ·exact (Finset.card_erase_add_one h).ge
 ·rw [Finset.erase_eq_of_notMem h]
  omega
section U84
variable {W P : Type} [DecidableEq W] (ev : W → P → Bool) (B6 : P → Bool)
def I6 (S : Finset W) (w : W) (x q : P) : Prop :=
 B6 x ≠ B6 q ∧ ev w x ≠ ev w q ∧ ∀ v ∈ S, v ≠ w → ev v x = ev v q
def C7 (S : Finset W) (w : W) (x : P) : Prop := ∃ q, I6 ev B6 S w x q
def E5 (S : Finset W) (i j : W) : Prop :=
  i ≠ j ∧ ∃ x y, C7 ev B6 S i x ∧ C7 ev B6 S j x ∧ C7 ev B6 S i y ∧ C7 ev B6 S j y ∧
    (ev i x ≠ ev i y ∨ ev j x ≠ ev j y)
def w0 (S : Finset W) (w : W) : Prop :=
 ∃ x y, C7 ev B6 S w x ∧ C7 ev B6 S w y ∧ B6 x = B6 y ∧ ev w x ≠ ev w y
def o9 (S C : Finset W) (β : Bool) : Prop :=
 C ⊆ S ∧ (∀ i ∈ C, ∀ j ∈ C, i ≠ j → E5 ev B6 S i j) ∧ (β = true → ∀ i ∈ C, w0 ev B6 S i)
def Sep (S : Finset W) : Prop := ∀ x q, B6 x ≠ B6 q → ∃ w ∈ S, ev w x ≠ ev w q
def P6 (ok : W → Prop) (S S' : Finset W) : Prop :=
 ∃ a z k, a ∈ S ∧ z ∉ S ∧ ok z ∧ (∀ x, ev z x = !ev a x) ∧ S' = insert z (G9 k a S)
def X9 (ok : W → Prop) (S S' : Finset W) : Prop :=
  ∃ a d g c H6 G5, a ∈ S ∧ d ∈ S ∧ a ≠ d ∧ g ∉ S ∧ ok g ∧ (∀ x, ev g x = R4 c (ev a x) (ev d x)) ∧
    S' = insert g (G9 G5 d (G9 H6 a S))
def Closed (ok : W → Prop) (P2 : W) (Q : Finset W → Nat → Nat → Prop) : Prop :=
  (∀ b t, Q {P2} b t) ∧ (∀ S S' b t, P6 ev ok S S' → Q S' b t → Q S b (t + 1)) ∧
    (∀ S S' b t, X9 ev ok S S' → Q S' b t → Q S (b + 1) t)
def R1 (ok : W → Prop) (P2 : W) (S : Finset W) (b t : Nat) : Prop :=
 ∀ Q, Closed ev ok P2 Q → Q S b t
def W8 (S S' : Finset W) (w w' : W) : Prop :=
  (∀ x, C7 ev B6 S w x → C7 ev B6 S' w' x) ∧
    (∀ x y, C7 ev B6 S w x → C7 ev B6 S w y → ev w x ≠ ev w y → ev w' x ≠ ev w' y)
theorem B9 {S S' : Finset W} {i j i' K1 : W} (h : E5 ev B6 S i j) (hi : W8 ev B6 S S' i i')
  (hj : W8 ev B6 S S' j K1) (u6 : i' ≠ K1) : E5 ev B6 S' i' K1 := by
 obtain ⟨-, x, y, h1, h2, C3, g9, h5⟩ := h
 refine ⟨u6, x, y, hi.1 x h1, hj.1 x h2, hi.1 y C3, hj.1 y g9, ?_⟩
 rcases h5 with h5 | h5
 ·exact Or.inl (hi.2 x y h1 C3 h5)
 ·exact Or.inr (hj.2 x y h2 g9 h5)
theorem N0 {S : Finset W} {i j : W} (h : E5 ev B6 S i j) : E5 ev B6 S j i := by
 obtain ⟨u6, x, y, h1, h2, C3, g9, h5⟩ := h
 exact ⟨Ne.symm u6, x, y, h2, h1, g9, C3, h5.symm⟩
theorem o7 {S S' : Finset W} {w w' : W} (h : w0 ev B6 S w) (hw : W8 ev B6 S S' w w') :
  w0 ev B6 S' w' := by
 obtain ⟨x, y, h1, h2, C3, g9⟩ := h
 exact ⟨x, y, hw.1 x h1, hw.1 y h2, C3, hw.2 x y h1 h2 g9⟩
theorem Z1 {S S' C D : Finset W} {β : Bool} (h : o9 ev B6 S C β) (hD : D ⊆ C)
  (I9 : ∀ w ∈ D, w ∈ S' ∧ W8 ev B6 S S' w w) : o9 ev B6 S' D β := by
 refine ⟨fun w hw => (I9 w hw).1, fun i hi j hj hij => ?_, fun hb i hi => ?_⟩
 ·exact B9 ev B6 (h.2.1 i (hD hi) j (hD hj) hij) (I9 i hi).2 (I9 j hj).2 hij
 ·exact o7 ev B6 (h.2.2 hb i (hD hi)) (I9 i hi).2
theorem K9 {S S' C D : Finset W} {β : Bool} {e g : W} (h : o9 ev B6 S C β) (hD : D ⊆ C)
  (I9 : ∀ w ∈ D, w ∈ S' ∧ W8 ev B6 S S' w w) (he : e ∈ C) (H9 : e ∉ D) (hg : g ∈ S')
  (W9 : g ∉ D) (o0 : W8 ev B6 S S' e g) : o9 ev B6 S' (insert g D) β := by
 refine ⟨?_, ?_, ?_⟩
 ·intro w hw
  rcases Finset.mem_insert.1 hw with h1 | hw
  ·exact h1 ▸ hg
  ·exact (I9 w hw).1
 ·intro i O87 j T95 hij
  rcases Finset.mem_insert.1 O87 with h1 | hi <;> rcases Finset.mem_insert.1 T95 with h2 | hj
  ·exact absurd (h1.trans h2.symm) hij
  ·rw [h1] at hij ⊢
   exact B9 ev B6 (h.2.1 e he j (hD hj) (fun C3 => H9 (C3 ▸ hj))) o0 (I9 j hj).2 hij
  ·rw [h2] at hij ⊢
   exact B9 ev B6 (h.2.1 i (hD hi) e he (fun C3 => H9 (C3 ▸ hi))) (I9 i hi).2 o0 hij
  ·exact B9 ev B6 (h.2.1 i (hD hi) j (hD hj) hij) (I9 i hi).2 (I9 j hj).2 hij
 ·intro hb i hi
  rcases Finset.mem_insert.1 hi with h1 | hi
  ·subst h1
   exact o7 ev B6 (h.2.2 hb e he) o0
  ·exact o7 ev B6 (h.2.2 hb i (hD hi)) (I9 i hi).2
theorem w24 {S S' : Finset W} {a d g u : W} {c : Bool}
  (hg : ∀ x, ev g x = R4 c (ev a x) (ev d x)) (j7 : ∀ v ∈ S', v ≠ g → v ∈ S)
  (ha : a ∈ S) (hd : d ∈ S) (X4 : u ≠ a) (C16 : u ≠ d) : W8 ev B6 S S' u u := by
 refine ⟨fun x ⟨q, h1, h2, C3⟩ => ⟨q, h1, h2, fun v hv p5 => ?_⟩, fun x y _ _ h => h⟩
 by_cases Z7 : v = g
 ·subst Z7
  rw [hg, hg, C3 a ha (Ne.symm X4), C3 d hd (Ne.symm C16)]
 ·exact C3 v (j7 v hv Z7) p5
theorem K4 {S S' : Finset W} {a d g : W} {c : Bool}
  (hg : ∀ x, ev g x = R4 c (ev a x) (ev d x)) (hd : d ∈ S) (s9 : d ≠ a)
  (j7 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a) (Y9 : Sep ev B6 S') :
  ∀ x q, I6 ev B6 S a x q → I6 ev B6 S' g x q ∧ ev g x = ev a x ∧ ev g q = ev a q ∧ ev d x = !c := by
 intro x q ⟨h1, h2, C3⟩
 have k5 : ev d x = ev d q := C3 d hd s9
 have S2 : ev g x ≠ ev g q := by
  obtain ⟨w, hw, u6⟩ := Y9 x q h1
  by_cases V7 : w = g
  ·exact V7 ▸ u6
  ·exact absurd (C3 w (j7 w hw V7).1 (j7 w hw V7).2) u6
 rw [hg, hg, k5] at S2
 obtain ⟨e1, e2, V1⟩ := d12 S2
 refine ⟨⟨h1, ?_, fun v hv Z7 => C3 v (j7 v hv Z7).1 (j7 v hv Z7).2⟩, ?_, ?_, ?_⟩
 ·rw [hg, hg, k5]; exact S2
 ·rw [hg, k5]; exact e1
 ·rw [hg]; exact e2
 ·rw [k5]; exact V1
theorem L5 {S S' : Finset W} {a d g : W} {c : Bool}
  (hg : ∀ x, ev g x = R4 c (ev a x) (ev d x)) (hd : d ∈ S) (s9 : d ≠ a)
  (j7 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a) (Y9 : Sep ev B6 S') : W8 ev B6 S S' a g := by
 have H := K4 ev B6 hg hd s9 j7 Y9
 refine ⟨fun x ⟨q, hq⟩ => ⟨q, (H x q hq).1⟩, fun x y ⟨q, hq⟩ ⟨r, L4⟩ u6 => ?_⟩
 rw [(H x q hq).2.1, (H y r L4).2.1]
 exact u6
theorem m36 {S S' : Finset W} {a d g : W} {c : Bool}
  (hg : ∀ x, ev g x = R4 c (ev a x) (ev d x)) (ha : a ∈ S) (hd : d ∈ S) (Z0 : a ≠ d)
  (j7 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a ∧ v ≠ d) (Y9 : Sep ev B6 S') : ¬ E5 ev B6 S a d := by
 have k90 := K4 ev B6 hg hd (Ne.symm Z0) (fun v hv Z7 => ⟨(j7 v hv Z7).1, (j7 v hv Z7).2.1⟩) Y9
 have hg' : ∀ x, ev g x = R4 c (ev d x) (ev a x) := fun x => by rw [hg, z3]
 have j76 := K4 ev B6 hg' ha Z0 (fun v hv Z7 => ⟨(j7 v hv Z7).1, (j7 v hv Z7).2.2⟩) Y9
 rintro ⟨-, x, y, ⟨k4, s1⟩, ⟨X0, s2⟩, ⟨j4, u8⟩, ⟨L18, r9⟩, h5⟩
 have e1 := (k90 x k4 s1).2.2.2
 have e2 := (j76 x X0 s2).2.2.2
 have V1 := (k90 y j4 u8).2.2.2
 have f0 := (j76 y L18 r9).2.2.2
 rcases h5 with h5 | h5
 ·exact h5 (e2.trans f0.symm)
 ·exact h5 (e1.trans V1.symm)
theorem w69 {S S' : Finset W} {a z u : W} (z1 : ∀ x, ev z x = !ev a x)
  (j7 : ∀ v ∈ S', v ≠ z → v ∈ S) (ha : a ∈ S) (X4 : u ≠ a) : W8 ev B6 S S' u u := by
 refine ⟨fun x ⟨q, h1, h2, C3⟩ => ⟨q, h1, h2, fun v hv p5 => ?_⟩, fun x y _ _ h => h⟩
 by_cases C6 : v = z
 ·subst C6
  rw [z1, z1, C3 a ha (Ne.symm X4)]
 ·exact C3 v (j7 v hv C6) p5
theorem x66 {S S' : Finset W} {a z : W} (z1 : ∀ x, ev z x = !ev a x)
  (j7 : ∀ v ∈ S', v ≠ z → v ∈ S ∧ v ≠ a) : W8 ev B6 S S' a z := by
 refine ⟨fun x ⟨q, h1, h2, C3⟩ => ⟨q, h1, ?_, fun v hv C6 => C3 v (j7 v hv C6).1 (j7 v hv C6).2⟩,
  fun x y _ _ h => ?_⟩
 ·rw [z1, z1]; exact A2 h2
 ·rw [z1, z1]; exact A2 h
theorem q16 {S S' C : Finset W} {a d g : W} {c H6 G5 β : Bool}
  (hg : ∀ x, ev g x = R4 c (ev a x) (ev d x)) (ha : a ∈ S) (hd : d ∈ S) (Z0 : a ≠ d) (v8 : g ∉ S)
  (J0 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ (v = a → H6 = true) ∧ (v = d → G5 = true))
  (H5 : ∀ v ∈ S, v ≠ a → v ≠ d → v ∈ S') (j0 : g ∈ S')
  (Y9 : Sep ev B6 S') (hC : o9 ev B6 S C β) :
  ∃ C', o9 ev B6 S' C' β ∧ C.card ≤ C'.card + X5 H6 + X5 G5 := by
 have O4 : (C.erase a).erase d ⊆ C := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
 have W9 : g ∉ (C.erase a).erase d := fun h => v8 (hC.1 (O4 h))
 have tail : ∀ w ∈ (C.erase a).erase d, w ∈ S' ∧ W8 ev B6 S S' w w := by
  intro w hw
  obtain ⟨P54, hw⟩ := Finset.mem_erase.1 hw
  obtain ⟨Q6, hw⟩ := Finset.mem_erase.1 hw
  exact ⟨H5 w (hC.1 hw) Q6 P54, w24 ev B6 hg (fun v hv Z7 => (J0 v hv Z7).1) ha hd Q6 P54⟩
 have hg' : ∀ x, ev g x = R4 c (ev d x) (ev a x) := fun x => by rw [hg, z3]
 have t26 := f9 (C.erase a) d
 have t71 := f9 C a
 have d1 := Finset.card_insert_of_notMem W9
 have S69 : a ∉ (C.erase a).erase d := fun h => Finset.notMem_erase a C (Finset.mem_of_mem_erase h)
 have D30 : d ∉ (C.erase a).erase d := Finset.notMem_erase d _
 cases H6 <;> cases G5
 ·have R7 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a := fun v hv Z7 =>
   ⟨(J0 v hv Z7).1, fun h => Bool.false_ne_true ((J0 v hv Z7).2.1 h)⟩
  have t4 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ d := fun v hv Z7 =>
   ⟨(J0 v hv Z7).1, fun h => Bool.false_ne_true ((J0 v hv Z7).2.2 h)⟩
  have w6 := L5 ev B6 hg hd (Ne.symm Z0) R7 Y9
  have TD := L5 ev B6 hg' ha Z0 t4 Y9
  by_cases Q4 : a ∈ C
  ·have d8 : d ∉ C := fun d8 => m36 ev B6 hg ha hd Z0
    (fun v hv Z7 => ⟨(R7 v hv Z7).1, (R7 v hv Z7).2, (t4 v hv Z7).2⟩) Y9 (hC.2.1 a Q4 d d8 Z0)
   refine ⟨_, K9 ev B6 hC O4 tail Q4 S69 j0 W9 w6, ?_⟩
   rw [Finset.erase_eq_of_notMem (fun h => d8 (Finset.mem_of_mem_erase h))] at d1 ⊢
   simp only [X5]
   omega
  ·by_cases d8 : d ∈ C
   ·refine ⟨_, K9 ev B6 hC O4 tail d8 D30 j0 W9 TD, ?_⟩
    rw [Finset.erase_eq_of_notMem Q4] at d1 t26 ⊢
    simp only [X5]
    omega
   ·refine ⟨_, Z1 ev B6 hC O4 tail, ?_⟩
    rw [Finset.erase_eq_of_notMem Q4, Finset.erase_eq_of_notMem d8]
    simp only [X5]
    omega
 ·have R7 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a := fun v hv Z7 =>
   ⟨(J0 v hv Z7).1, fun h => Bool.false_ne_true ((J0 v hv Z7).2.1 h)⟩
  have w6 := L5 ev B6 hg hd (Ne.symm Z0) R7 Y9
  by_cases Q4 : a ∈ C
  ·refine ⟨_, K9 ev B6 hC O4 tail Q4 S69 j0 W9 w6, ?_⟩
   simp only [X5]
   omega
  ·refine ⟨_, Z1 ev B6 hC O4 tail, ?_⟩
   rw [Finset.erase_eq_of_notMem Q4] at t26 ⊢
   simp only [X5]
   omega
 ·have t4 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ d := fun v hv Z7 =>
   ⟨(J0 v hv Z7).1, fun h => Bool.false_ne_true ((J0 v hv Z7).2.2 h)⟩
  have TD := L5 ev B6 hg' ha Z0 t4 Y9
  by_cases d8 : d ∈ C
  ·refine ⟨_, K9 ev B6 hC O4 tail d8 D30 j0 W9 TD, ?_⟩
   simp only [X5]
   omega
  ·refine ⟨_, Z1 ev B6 hC O4 tail, ?_⟩
   rw [Finset.erase_eq_of_notMem (fun h => d8 (Finset.mem_of_mem_erase h))]
   simp only [X5]
   omega
 ·refine ⟨_, Z1 ev B6 hC O4 tail, ?_⟩
  simp only [X5]
  omega
theorem m19 {S S' C : Finset W} {a z : W} {k β : Bool}
  (z1 : ∀ x, ev z x = !ev a x) (ha : a ∈ S) (Z2 : z ∉ S)
  (J0 : ∀ v ∈ S', v ≠ z → v ∈ S ∧ (v = a → k = true))
  (H5 : ∀ v ∈ S, v ≠ a → v ∈ S') (G69 : z ∈ S') (hC : o9 ev B6 S C β) :
  ∃ C', o9 ev B6 S' C' β ∧ C.card ≤ C'.card + X5 k := by
 have O4 : C.erase a ⊆ C := Finset.erase_subset _ _
 have h23 : z ∉ C.erase a := fun h => Z2 (hC.1 (O4 h))
 have tail : ∀ w ∈ C.erase a, w ∈ S' ∧ W8 ev B6 S S' w w := by
  intro w hw
  obtain ⟨Q6, hw⟩ := Finset.mem_erase.1 hw
  exact ⟨H5 w (hC.1 hw) Q6, w69 ev B6 z1 (fun v hv C6 => (J0 v hv C6).1) ha Q6⟩
 have t71 := f9 C a
 have d1 := Finset.card_insert_of_notMem h23
 cases k
 ·have R7 : ∀ v ∈ S', v ≠ z → v ∈ S ∧ v ≠ a := fun v hv C6 =>
   ⟨(J0 v hv C6).1, fun h => Bool.false_ne_true ((J0 v hv C6).2 h)⟩
  by_cases Q4 : a ∈ C
  ·refine ⟨_, K9 ev B6 hC O4 tail Q4 (Finset.notMem_erase a C) G69 h23
    (x66 ev B6 z1 R7), ?_⟩
   simp only [X5]
   omega
  ·refine ⟨_, Z1 ev B6 hC O4 tail, ?_⟩
   rw [Finset.erase_eq_of_notMem Q4]
   simp only [X5]
   omega
 ·refine ⟨_, Z1 ev B6 hC O4 tail, ?_⟩
  simp only [X5]
  omega
def Bound (S : Finset W) (b : Nat) : Prop :=
 Sep ev B6 S ∧ ∀ C β, o9 ev B6 S C β → S.card + C.card + X5 β ≤ b + 2
theorem Q50 (P2 : W) (l9 : ∀ x, ev P2 x = B6 x) (b : Nat) : Bound ev B6 {P2} b := by
 refine ⟨fun x q R5 => ⟨P2, Finset.mem_singleton_self _, by rw [l9, l9]; exact R5⟩, fun C β hC => ?_⟩
 have h1 : C.card ≤ 1 := by
  have := Finset.card_le_card hC.1
  rwa [Finset.card_singleton] at this
 rw [Finset.card_singleton]
 cases β
 ·simp only [X5]
  omega
 ·have a8 : C = ∅ := by
   rw [Finset.eq_empty_iff_forall_notMem]
   intro i hi
   have P49 := Finset.mem_singleton.1 (hC.1 hi)
   obtain ⟨x, y, -, -, I2, u6⟩ := hC.2.2 rfl i hi
   rw [P49, l9, l9] at u6
   exact u6 I2
  subst a8
  simp only [X5, Finset.card_empty]
  omega
theorem o61 (ok : W → Prop) {S S' : Finset W} {b : Nat} (hs : P6 ev ok S S')
    (h : Bound ev B6 S' b) : Bound ev B6 S b := by
  obtain ⟨a, z, k, ha, Z2, -, z1, rfl⟩ := hs
  obtain ⟨Y9, l7⟩ := h
  have M85 : z ∉ G9 k a S := fun h => Z2 (Z3.1 h).1
  have G0 := Finset.card_insert_of_notMem M85
  have o8 := K8 k ha
  refine ⟨fun x q R5 => ?_, fun C β hC => ?_⟩
  · obtain ⟨w, hw, u6⟩ := Y9 x q R5
    rcases Finset.mem_insert.1 hw with h1 | hw
    · subst h1
      exact ⟨a, ha, fun h2 => u6 (by rw [z1, z1, h2])⟩
    · exact ⟨w, (Z3.1 hw).1, u6⟩
  · obtain ⟨C', u4, hle⟩ := m19 ev B6 z1 ha Z2
      (fun v hv C6 => by
        rcases Finset.mem_insert.1 hv with h1 | hv
        · exact absurd h1 C6
        · exact Z3.1 hv)
      (fun v hv e8 => Finset.mem_insert_of_mem (Z3.2 ⟨hv, fun h => absurd h e8⟩))
      (Finset.mem_insert_self _ _) hC
    have := l7 C' β u4
    omega
theorem Y27 (ok : W → Prop) {S S' : Finset W} {b : Nat} (hs : X9 ev ok S S')
    (h : Bound ev B6 S' b) : Bound ev B6 S (b + 1) := by
  obtain ⟨a, d, g, c, H6, G5, ha, hd, Z0, v8, -, hg, rfl⟩ := hs
  obtain ⟨Y9, l7⟩ := h
  have hd' : d ∈ G9 H6 a S := Z3.2 ⟨hd, fun h => absurd h (Ne.symm Z0)⟩
  have W43 : g ∉ G9 G5 d (G9 H6 a S) := fun h => v8 (Z3.1 (Z3.1 h).1).1
  have G0 := Finset.card_insert_of_notMem W43
  have o8 := K8 G5 hd'
  have q88 := K8 H6 ha
  refine ⟨fun x q R5 => ?_, fun C β hC => ?_⟩
  · obtain ⟨w, hw, u6⟩ := Y9 x q R5
    rcases Finset.mem_insert.1 hw with h1 | hw
    · subst h1
      by_cases e1 : ev a x = ev a q
      · by_cases e2 : ev d x = ev d q
        · exact (u6 (by rw [hg, hg, e1, e2])).elim
        · exact ⟨d, hd, e2⟩
      · exact ⟨a, ha, e1⟩
    · exact ⟨w, (Z3.1 (Z3.1 hw).1).1, u6⟩
  · obtain ⟨C', u4, hle⟩ := q16 ev B6 hg ha hd Z0 v8
      (fun v hv Z7 => by
        rcases Finset.mem_insert.1 hv with h1 | hv
        · exact absurd h1 Z7
        · have h2 := Z3.1 hv
          have C3 := Z3.1 h2.1
          exact ⟨C3.1, C3.2, h2.2⟩)
      (fun v hv e8 Z43 => Finset.mem_insert_of_mem
        (Z3.2 ⟨Z3.2 ⟨hv, fun h => absurd h e8⟩, fun h => absurd h Z43⟩))
      (Finset.mem_insert_self _ _) Y9 hC
    have := l7 C' β u4
    omega
theorem m5 (ok : W → Prop) (P2 : W) (l9 : ∀ x, ev P2 x = B6 x) {S : Finset W} {b t : Nat}
    (h : R1 ev ok P2 S b t) : Bound ev B6 S b :=
  h (fun S b _ => Bound ev B6 S b)
    ⟨fun b _ => Q50 ev B6 P2 l9 b, fun _ _ _ _ hs h => o61 ev B6 ok hs h,
      fun _ _ _ _ hs h => Y27 ev B6 ok hs h⟩
def j10 (S : Finset W) : Prop := ∀ x q, B6 x = true → B6 q = false → ∃ w ∈ S, ev w x = true ∧ ev w q = false
theorem G92 (ok : W → Prop) (P2 : W) (l9 : ∀ x, ev P2 x = B6 x) {S : Finset W} {b : Nat}
  (h : R1 ev ok P2 S b 0) : j10 ev B6 S := by
 refine h (fun S _ t => t = 0 → j10 ev B6 S) ⟨?_, ?_, ?_⟩ rfl
 ·intro _ _ _ x q hx hq
  exact ⟨P2, Finset.mem_singleton_self _, by rw [l9]; exact hx, by rw [l9]; exact hq⟩
 ·intro _ _ _ t _ _ a8
  exact absurd a8 (Nat.succ_ne_zero t)
 ·intro S S' _ _ hs A3 a8 x q hx hq
  obtain ⟨a, d, g, c, H6, G5, ha, hd, -, -, -, hg, rfl⟩ := hs
  obtain ⟨w, hw, h1, h2⟩ := A3 a8 x q hx hq
  rcases Finset.mem_insert.1 hw with e | hw
  ·rw [e, hg] at h1 h2
   rcases G53 h1 h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
   ·exact ⟨a, ha, e1, e2⟩
   ·exact ⟨d, hd, e1, e2⟩
  ·exact ⟨w, (Z3.1 (Z3.1 hw).1).1, h1, h2⟩
end U84
end E3
namespace E3
def x4 : Nat := 18446744073709551615
theorem q8 : x4 = 2 ^ 64 - 1 := by decide
theorem c9 (i : Nat) : x4.testBit i = decide (i < 64) := by
 rw [q8]
 exact Nat.testBit_two_pow_sub_one 64 i
def j5 (v r : Nat) : Nat := if v.testBit r then v ^^^ x4 else v
theorem x5 {v r q : Nat} (hq : q < 64) : (j5 v r).testBit q = true ↔ v.testBit q ≠ v.testBit r := by
 unfold j5
 by_cases h : v.testBit r
 ·simp [h, Nat.testBit_xor, c9, hq]
 ·simp [h]
def notM (c : Nat) : Nat := x4 ^^^ (c &&& x4)
theorem R37 (c q : Nat) : (notM c).testBit q = true ↔ q < 64 ∧ c.testBit q = false := by
 unfold notM
 by_cases hq : q < 64
 ·simp [Nat.testBit_xor, Nat.testBit_and, c9, hq]
 ·simp [Nat.testBit_xor, Nat.testBit_and, c9, hq]
def cc (r : Nat) : List Nat → Nat → Nat → Nat
 | [], _, f7 => f7
 | v :: l, M6, f7 => cc r l (M6 ||| j5 v r) (f7 ||| (M6 &&& j5 v r))
theorem A52 (r q : Nat) : ∀ (l : List Nat) (M6 f7 : Nat), f7.testBit q = true → (cc r l M6 f7).testBit q = true
  | [], _, _, h => h
  | v :: l, M6, f7, h => by
    simp only [cc]
    exact A52 r q l _ _ (by simp [Nat.testBit_or, h])
theorem N8 (r q : Nat) : ∀ (l : List Nat) (M6 f7 u : Nat), M6.testBit q = true → u ∈ l →
    (j5 u r).testBit q = true → (cc r l M6 f7).testBit q = true
  | [], _, _, _, _, hu, _ => by simp at hu
  | v :: l, M6, f7, u, h1, hu, h2 => by
    simp only [cc]
    rcases List.mem_cons.1 hu with rfl | hu
    · exact A52 r q l _ _ (by simp [Nat.testBit_or, Nat.testBit_and, h1, h2])
    · exact N8 r q l _ _ u (by simp [Nat.testBit_or, h1]) hu h2
theorem C41 (r q : Nat) : ∀ (l : List Nat) (M6 f7 u v : Nat), u ∈ l → v ∈ l → u ≠ v →
    (j5 u r).testBit q = true → (j5 v r).testBit q = true → (cc r l M6 f7).testBit q = true
  | [], _, _, _, _, hu, _, _, _, _ => by simp at hu
  | w :: l, M6, f7, u, v, hu, hv, i1, h1, h2 => by
    simp only [cc]
    rcases List.mem_cons.1 hu with rfl | hu'
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact absurd rfl i1
      · exact N8 r q l _ _ v (by simp [Nat.testBit_or, h1]) hv' h2
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact N8 r q l _ _ u (by simp [Nat.testBit_or, h2]) hu' h1
      · exact C41 r q l _ _ u v hu' hv' i1 h1 h2
def u9 (S : List Nat) : Nat → Nat → List Nat
 | _, 0 => []
 | r, n + 1 => cc r S 0 0 :: u9 S (r + 1) n
def J9 (T k c r : Nat) : Bool := (j5 T r &&& j5 k r &&& notM c) != 0
def p9 (T k : Nat) : Nat → List Nat → Nat
 | _, [] => 0
 | r, c :: cs => (if J9 T k c r then 2 ^ r else 0) ||| p9 T k (r + 1) cs
theorem o63 (T k : Nat) (S : List Nat) (p : Nat) : ∀ n r, (p9 T k r (u9 S r n)).testBit p = true →
    r ≤ p ∧ p < r + n ∧ J9 T k (cc p S 0 0) p = true := by
  intro n
  induction n with
  | zero => intro r h; simp [u9, p9] at h
  | succ n N3 =>
    intro r h
    simp only [u9, p9, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · rw [Nat.testBit_two_pow] at h
        have e := of_decide_eq_true h
        subst e
        exact ⟨Nat.le_refl _, by omega, by assumption⟩
      · simp at h
    · obtain ⟨h1, h2, C3⟩ := N3 (r + 1) h
      exact ⟨by omega, by omega, C3⟩
def L9 (w : Nat) (x : Fin 64) : Bool := w.testBit x.val
def M7 (T : Nat) (x : Fin 64) : Bool := T.testBit x.val
theorem W2 {T k p : Nat} {S : List Nat} (hk : k ∈ S) (hp : p < 64)
  (h : J9 T k (cc p S 0 0) p = true) : C7 L9 (M7 T) S.toFinset k ⟨p, hp⟩ := by
 unfold J9 at h
 obtain ⟨q, hq⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.1 h)
 simp only [Nat.testBit_and, Bool.and_eq_true] at hq
 obtain ⟨⟨h1, h2⟩, C3⟩ := hq
 obtain ⟨A7, hc⟩ := (R37 _ _).1 C3
 refine ⟨⟨q, A7⟩, ?_, ?_, ?_⟩
 ·show T.testBit p ≠ T.testBit q
  exact fun e => ((x5 A7).1 h1) e.symm
 ·show k.testBit p ≠ k.testBit q
  exact fun e => ((x5 A7).1 h2) e.symm
 ·intro v hv Q33
  show v.testBit p = v.testBit q
  by_contra u6
  have g9 : (j5 v p).testBit q = true := (x5 A7).2 (fun e => u6 e.symm)
  have h5 := C41 p q S 0 0 k v hk (List.mem_toFinset.1 hv) (Ne.symm Q33) h2 g9
  rw [hc] at h5
  exact Bool.false_ne_true h5
def Q2 (s w : Nat) : Bool := (s &&& x4 &&& w) != 0 && (s &&& notM w) != 0
theorem y56 {s w : Nat} (h : Q2 s w = true) : ∃ x y, x < 64 ∧ y < 64 ∧ s.testBit x = true ∧
  s.testBit y = true ∧ w.testBit x ≠ w.testBit y := by
 simp only [Q2, Bool.and_eq_true] at h
 obtain ⟨h1, h2⟩ := h
 obtain ⟨x, hx⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.1 h1)
 obtain ⟨y, hy⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.1 h2)
 simp only [Nat.testBit_and, Bool.and_eq_true, c9, decide_eq_true_eq] at hx hy
 obtain ⟨⟨r95, I4⟩, G80⟩ := hx
 obtain ⟨C28, C53⟩ := hy
 obtain ⟨i24, B61⟩ := (R37 _ _).1 C53
 exact ⟨x, y, I4, i24, r95, C28, by rw [G80, B61]; decide⟩
def x3 (T : Nat) (S : List Nat) (k : Nat) : Nat := p9 T k 0 (u9 S 0 64)
theorem O5 {T k p : Nat} {S : List Nat} (hk : k ∈ S) (h : (x3 T S k).testBit p = true) :
  ∃ hp : p < 64, C7 L9 (M7 T) S.toFinset k ⟨p, hp⟩ := by
 obtain ⟨-, h2, C3⟩ := o63 T k S p 64 0 h
 have hp : p < 64 := by omega
 exact ⟨hp, W2 hk hp C3⟩
def X83 (w s w' s' : Nat) : Bool := Q2 (s &&& s') w || Q2 (s &&& s') w'
theorem j1 {T : Nat} {S : List Nat} {i j : Nat} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
  (h : X83 i (x3 T S i) j (x3 T S j) = true) : E5 L9 (M7 T) S.toFinset i j := by
 have key : ∀ w, Q2 (x3 T S i &&& x3 T S j) w = true → ∃ x y : Fin 64,
   C7 L9 (M7 T) S.toFinset i x ∧ C7 L9 (M7 T) S.toFinset j x ∧
   C7 L9 (M7 T) S.toFinset i y ∧ C7 L9 (M7 T) S.toFinset j y ∧
   w.testBit x.val ≠ w.testBit y.val := by
  intro w hw
  obtain ⟨x, y, hx, hy, E1, z4, u6⟩ := y56 hw
  simp only [Nat.testBit_and, Bool.and_eq_true] at E1 z4
  obtain ⟨_, s1⟩ := O5 hi E1.1
  obtain ⟨_, s2⟩ := O5 hj E1.2
  obtain ⟨_, u8⟩ := O5 hi z4.1
  obtain ⟨_, r9⟩ := O5 hj z4.2
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩, s1, s2, u8, r9, u6⟩
 simp only [X83, Bool.or_eq_true] at h
 rcases h with h | h
 ·obtain ⟨x, y, s1, s2, u8, r9, u6⟩ := key i h
  exact ⟨hij, x, y, s1, s2, u8, r9, Or.inl u6⟩
 ·obtain ⟨x, y, s1, s2, u8, r9, u6⟩ := key j h
  exact ⟨hij, x, y, s1, s2, u8, r9, Or.inr u6⟩
def y6 : List Nat → Bool
 | [] => true
 | x :: l => l.all (fun y => x != y) && y6 l
theorem u37 : ∀ l : List Nat, y6 l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    simp only [y6, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
    exact List.nodup_cons.2 ⟨fun hx => h.1 x hx rfl, u37 l h.2⟩
end E3
namespace w1
open E3
section G31
variable {W P : Type} [DecidableEq W] (ev : W → P → Bool) (B6 : P → Bool)
def Le (S : Finset W) (p q : P) : Prop := ∀ w ∈ S, ev w p = true → ev w q = true
def y0 (S : Finset W) : Nat → P → Prop
 | 0, _ => True
 | n + 1, r => ∃ p q, y0 S n p ∧ B6 p = true ∧ Le ev S p q ∧ B6 q = false ∧ Le ev S q r
theorem R36 {S : Finset W} {p q r : P} (h1 : Le ev S p q) (h2 : Le ev S q r) : Le ev S p r :=
 fun w hw h => h2 w hw (h1 w hw h)
theorem F52 {S : Finset W} (n : Nat) : ∀ {p r : P}, y0 ev B6 S n p → Le ev S p r → y0 ev B6 S n r := by
  cases n with
  | zero => intro _ _ _ _; exact trivial
  | succ n =>
    intro p r h J64
    obtain ⟨P9, q, h1, h2, C3, g9, h5⟩ := h
    exact ⟨P9, q, h1, h2, C3, g9, R36 ev h5 J64⟩
theorem L8 {S : Finset W} : ∀ (n m : Nat) {r : P}, m ≤ n → y0 ev B6 S n r → y0 ev B6 S m r
  | 0, m, r, hm, _ => by
    have : m = 0 := by omega
    subst this; exact trivial
  | n + 1, m, r, hm, h => by
    by_cases e : m = n + 1
    · subst e; exact h
    · obtain ⟨p, q, h1, h2, C3, g9, h5⟩ := h
      exact L8 n m (by omega) (F52 ev B6 n h1 (R36 ev C3 h5))
theorem g60 {S S' : Finset W} (N4 : ∀ p q, Le ev S p q → Le ev S' p q) :
    ∀ (n : Nat) {r : P}, y0 ev B6 S n r → y0 ev B6 S' n r
  | 0, _, _ => trivial
  | n + 1, _, h => by
    obtain ⟨p, q, h1, h2, C3, g9, h5⟩ := h
    exact ⟨p, q, g60 N4 n h1, h2, N4 _ _ C3, g9, N4 _ _ h5⟩
theorem T9 {S : Finset W} {a z : W} {k : Bool} (z1 : ∀ x, ev z x = !ev a x) {p q : P}
  (h : Le ev S p q) (e : ev a p = ev a q) : Le ev (insert z (G9 k a S)) p q := by
 intro w hw hp
 rcases Finset.mem_insert.1 hw with h1 | hw
 ·subst h1
  rw [z1] at hp ⊢
  rw [← e]; exact hp
 ·exact h w (Z3.1 hw).1 hp
theorem z5 {S : Finset W} {a z : W} {k : Bool} (z1 : ∀ x, ev z x = !ev a x) (ha : a ∈ S) :
    ∀ (n : Nat) {r : P}, y0 ev B6 S n r → ev a r = false → y0 ev B6 (insert z (G9 k a S)) n r
  | 0, _, _, _ => trivial
  | n + 1, r, h, L4 => by
    obtain ⟨p, q, h1, h2, C3, g9, h5⟩ := h
    have hq : ev a q = false := by
      cases e : ev a q
      · rfl
      · rw [h5 a ha e] at L4; exact absurd L4 Bool.noConfusion
    have hp : ev a p = false := by
      cases e : ev a p
      · rfl
      · rw [C3 a ha e] at hq; exact absurd hq Bool.noConfusion
    exact ⟨p, q, z5 z1 ha n h1 hp, h2, T9 ev z1 C3 (hp.trans hq.symm),
      g9, T9 ev z1 h5 (hq.trans L4.symm)⟩
theorem J58 {S : Finset W} {a z : W} {k : Bool} (z1 : ∀ x, ev z x = !ev a x) (ha : a ∈ S) :
    ∀ (n : Nat) {r : P}, y0 ev B6 S n r → ev a r = true →
      ∃ i j, n ≤ i + j + 1 ∧ (∃ s, y0 ev B6 (insert z (G9 k a S)) i s) ∧ y0 ev B6 (insert z (G9 k a S)) j r
  | 0, r, _, _ => ⟨0, 0, by omega, ⟨r, trivial⟩, trivial⟩
  | n + 1, r, h, L4 => by
    obtain ⟨p, q, h1, h2, C3, g9, h5⟩ := h
    cases e : ev a p
    · exact ⟨n, 0, by omega, ⟨p, z5 ev B6 z1 ha n h1 e⟩, trivial⟩
    · have eq : ev a q = true := C3 a ha e
      obtain ⟨i, j, hij, hs, hj⟩ := J58 z1 ha n h1 e
      exact ⟨i, j + 1, by omega, hs, ⟨p, q, hj, h2, T9 ev z1 C3 (e.trans eq.symm), g9,
        T9 ev z1 h5 (eq.trans L4.symm)⟩⟩
theorem q84 {c u v I8 D4 : Bool} (h1 : u = true → I8 = true) (h2 : v = true → D4 = true)
  (h : R4 c u v = true) : R4 c I8 D4 = true := by
 cases c <;> cases u <;> cases v <;> cases I8 <;> cases D4 <;> simp_all [R4]
theorem d38 (ok : W → Prop) (P2 : W) (l9 : ∀ x, ev P2 x = B6 x) {S : Finset W} {b t : Nat}
  (h : R1 ev ok P2 S b t) : ∀ r, ¬ y0 ev B6 S (2 ^ t) r := by
 refine h (fun S _ t => ∀ r, ¬ y0 ev B6 S (2 ^ t) r) ⟨?_, ?_, ?_⟩
 ·intro _ t r hd
  have h1 := L8 ev B6 (2 ^ t) 1 (Nat.one_le_two_pow) hd
  obtain ⟨p, q, -, h2, C3, g9, -⟩ := h1
  have := C3 P2 (Finset.mem_singleton_self _) (by rw [l9]; exact h2)
  rw [l9, g9] at this
  exact Bool.noConfusion this
 ·intro S S' _ t hs A3 r hd
  obtain ⟨a, z, k, ha, -, -, z1, rfl⟩ := hs
  cases e : ev a r
  ·exact A3 r (L8 ev B6 _ _ (by rw [Nat.pow_succ]; omega) (z5 ev B6 z1 ha _ hd e))
  ·obtain ⟨i, j, hij, ⟨s, hs⟩, hj⟩ := J58 ev B6 z1 ha _ hd e
   rw [Nat.pow_succ] at hij
   by_cases hi : 2 ^ t ≤ i
   ·exact A3 s (L8 ev B6 _ _ hi hs)
   ·exact A3 r (L8 ev B6 _ _ (by omega) hj)
 ·intro S S' _ t hs A3 r hd
  obtain ⟨a, d, g, c, H6, G5, ha, hd', -, -, -, hg, rfl⟩ := hs
  refine A3 r (g60 ev B6 ?_ _ hd)
  intro p q hpq w hw hp
  rcases Finset.mem_insert.1 hw with e | hw
  ·subst e
   rw [hg] at hp ⊢
   exact q84 (hpq a ha) (hpq d hd') hp
  ·exact hpq w (Z3.1 (Z3.1 hw).1).1 hp
end G31
abbrev G4 := Nat × Nat × Nat × Nat × Nat
theorem M8 (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or a b i
theorem Y2 (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and a b i
theorem t5 (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor a b i
theorem m0 (a m i : Nat) : (Nat.shiftLeft a m).testBit i = (decide (i ≥ m) && a.testBit (i - m)) :=
 Nat.testBit_shiftLeft a
theorem m79 (a m i : Nat) : (Nat.shiftRight a m).testBit i = a.testBit (m + i) := Nat.testBit_shiftRight a
def Z4 (Y m : Nat) : Nat := Nat.lor Y (Nat.shiftLeft Y m)
def Q5 (Y m : Nat) : Nat := Nat.lor Y (Nat.shiftRight Y m)
def M9 (s : Nat) : Nat → Nat → Nat
 | 0, X => X
 | k + 1, X => Z4 (M9 s k X) (s * 2 ^ k)
def X3 (s : Nat) : Nat → Nat → Nat
 | 0, X => X
 | k + 1, X => Q5 (X3 s k X) (s * 2 ^ k)
def z9 (X : Nat) : Nat := Z4 (Z4 (Z4 (Z4 (Z4 (Z4 X 1) 2) 4) 8) 16) 32
def F8 (X : Nat) : Nat := Z4 (Z4 (Z4 (Z4 (Z4 (Z4 X 64) 128) 256) 512) 1024) 2048
def l8 (X : Nat) : Nat := Q5 (Q5 (Q5 (Q5 (Q5 (Q5 X 1) 2) 4) 8) 16) 32
def X55 (X : Nat) : Nat := Q5 (Q5 (Q5 (Q5 (Q5 (Q5 X 64) 128) 256) 512) 1024) 2048
theorem W87 (s X : Nat) (k : Nat) : ∀ i, (M9 s k X).testBit i = true ↔
    ∃ j, j < 2 ^ k ∧ s * j ≤ i ∧ X.testBit (i - s * j) = true := by
  induction k with
  | zero =>
    intro i
    simp only [M9, Nat.pow_zero]
    constructor
    · intro h; exact ⟨0, by omega, by simp, by simpa using h⟩
    · rintro ⟨j, hj, -, h⟩
      have : j = 0 := by omega
      subst this; simpa using h
  | succ k N3 =>
    intro i
    simp only [M9, Z4, M8, m0, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, N3]
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    constructor
    · rintro (⟨j, hj, h1, h2⟩ | ⟨a8, j, hj, h1, h2⟩)
      · exact ⟨j, by omega, h1, h2⟩
      · refine ⟨j + 2 ^ k, by omega, ?_, ?_⟩
        · rw [Nat.mul_add]; omega
        · rw [Nat.mul_add, show i - (s * j + s * 2 ^ k) = i - s * 2 ^ k - s * j by omega]; exact h2
    · rintro ⟨j, hj, h1, h2⟩
      by_cases f3 : j < 2 ^ k
      · exact Or.inl ⟨j, f3, h1, h2⟩
      · obtain ⟨K1, rfl⟩ : ∃ K1, j = K1 + 2 ^ k := ⟨j - 2 ^ k, by omega⟩
        rw [Nat.mul_add] at h1 h2
        refine Or.inr ⟨by omega, K1, by omega, by omega, ?_⟩
        rw [show i - s * 2 ^ k - s * K1 = i - (s * K1 + s * 2 ^ k) by omega]; exact h2
theorem x13 (s X : Nat) (k : Nat) : ∀ i, (X3 s k X).testBit i = true ↔
    ∃ j, j < 2 ^ k ∧ X.testBit (i + s * j) = true := by
  induction k with
  | zero =>
    intro i
    simp only [X3, Nat.pow_zero]
    constructor
    · intro h; exact ⟨0, by omega, by simpa using h⟩
    · rintro ⟨j, hj, h⟩
      have : j = 0 := by omega
      subst this; simpa using h
  | succ k N3 =>
    intro i
    simp only [X3, Q5, M8, m79, Bool.or_eq_true, N3]
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    constructor
    · rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩)
      · exact ⟨j, by omega, h⟩
      · refine ⟨j + 2 ^ k, by omega, ?_⟩
        rw [Nat.mul_add, show i + (s * j + s * 2 ^ k) = s * 2 ^ k + i + s * j by omega]; exact h
    · rintro ⟨j, hj, h⟩
      by_cases f3 : j < 2 ^ k
      · exact Or.inl ⟨j, f3, h⟩
      · obtain ⟨K1, rfl⟩ : ∃ K1, j = K1 + 2 ^ k := ⟨j - 2 ^ k, by omega⟩
        refine Or.inr ⟨K1, by omega, ?_⟩
        rw [Nat.mul_add, show i + (s * K1 + s * 2 ^ k) = s * 2 ^ k + i + s * K1 by omega] at h; exact h
theorem i67 (X i : Nat) : (z9 X).testBit i = true ↔ ∃ j, j < 64 ∧ j ≤ i ∧ X.testBit (i - j) = true := by
 have h := W87 1 X 6 i
 simp only [Nat.one_mul] at h
 exact h
theorem a84 (X i : Nat) : (F8 X).testBit i = true ↔
  ∃ j, j < 64 ∧ 64 * j ≤ i ∧ X.testBit (i - 64 * j) = true := W87 64 X 6 i
theorem X2 (X i : Nat) : (l8 X).testBit i = true ↔ ∃ j, j < 64 ∧ X.testBit (i + j) = true := by
 have h := x13 1 X 6 i
 simp only [Nat.one_mul] at h
 exact h
theorem x31 (X i : Nat) : (X55 X).testBit i = true ↔ ∃ j, j < 64 ∧ X.testBit (i + 64 * j) = true :=
 x13 64 X 6 i
def O0 (w : Nat) : Nat → Nat → Nat
 | _, 0 => 0
 | x, n + 1 => Nat.lor (cond (w.testBit x) (2 ^ (64 * x)) 0) (O0 w (x + 1) n)
def w7 (w : Nat) : Nat := O0 w 0 64
theorem d48 (w : Nat) : ∀ (n x i : Nat), (O0 w x n).testBit i = true ↔
    ∃ y, x ≤ y ∧ y < x + n ∧ i = 64 * y ∧ w.testBit y = true
  | 0, x, i => by
    constructor
    · intro h; simp [O0] at h
    · rintro ⟨y, h1, h2, -, -⟩; exact absurd h2 (by omega)
  | n + 1, x, i => by
    simp only [O0, M8, Bool.or_eq_true, d48 w n (x + 1) i]
    constructor
    · rintro (h | ⟨y, h1, h2, C3, g9⟩)
      · cases hw : w.testBit x
        · rw [hw] at h; simp at h
        · rw [hw] at h
          simp only [Bool.cond_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
          exact ⟨x, by omega, by omega, h.symm, hw⟩
      · exact ⟨y, by omega, by omega, C3, g9⟩
    · rintro ⟨y, h1, h2, C3, g9⟩
      by_cases e : y = x
      · subst e
        left
        rw [g9]
        simp only [Bool.cond_true, Nat.testBit_two_pow, decide_eq_true_eq]
        exact C3.symm
      · exact Or.inr ⟨y, by omega, by omega, C3, g9⟩
theorem a4 (w i : Nat) : (w7 w).testBit i = (decide (i < 4096) && decide (i % 64 = 0) && w.testBit (i / 64)) := by
 apply Bool.eq_iff_iff.2
 rw [w7, d48]
 simp only [Bool.and_eq_true, decide_eq_true_eq]
 constructor
 ·rintro ⟨y, -, h2, rfl, g9⟩
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rwa [show 64 * y / 64 = y by omega]
 ·rintro ⟨⟨h1, h2⟩, C3⟩
  exact ⟨i / 64, by omega, by omega, by omega, C3⟩
def Z76 (n : Nat) : Nat := Nat.pow 2 n - 1
theorem I60 (n i : Nat) : (Z76 n).testBit i = decide (i < n) := Nat.testBit_two_pow_sub_one n i
def U0 : Nat := Z76 4096
theorem V8 (i : Nat) : U0.testBit i = decide (i < 4096) := I60 4096 i
def K7 : Nat := U0 / x4
theorem b40 : K7 = w7 x4 := by decide +kernel
theorem r6 (i : Nat) : K7.testBit i = (decide (i < 4096) && decide (i % 64 = 0)) := by
 rw [b40, a4, c9]
 by_cases h : i < 4096
 ·have : i / 64 < 64 := by omega
  simp [h, this]
 ·simp [h]
def Good (e : G4) : Prop :=
  ∀ i, e.2.1.testBit i = (decide (i < 4096) && e.1.testBit (i / 64)) ∧
    e.2.2.1.testBit i = (decide (i < 4096) && e.1.testBit (i % 64)) ∧
    e.2.2.2.1.testBit i = (decide (i < 4096) && decide (i % 64 = 0) && e.1.testBit (i / 64)) ∧
    e.2.2.2.2.testBit i = (decide (i < 4096) && (e.1.testBit (i / 64) != e.1.testBit (i % 64)))
def m3 (w r c s : Nat) : G4 := (w, r, c, s, Nat.xor r c)
def F6 (w s : Nat) : G4 := m3 w (z9 s) (F8 w) s
def mkD (w : Nat) : G4 := F6 w (w7 w)
theorem d5 {w r c s : Nat}
  (L4 : ∀ i, r.testBit i = (decide (i < 4096) && w.testBit (i / 64)))
  (hc : ∀ i, c.testBit i = (decide (i < 4096) && w.testBit (i % 64)))
  (hs : ∀ i, s.testBit i = (decide (i < 4096) && decide (i % 64 = 0) && w.testBit (i / 64))) :
  Good (m3 w r c s) := by
 intro i
 refine ⟨L4 i, hc i, hs i, ?_⟩
 show (Nat.xor r c).testBit i = (decide (i < 4096) && (w.testBit (i / 64) != w.testBit (i % 64)))
 rw [t5, L4, hc]
 cases decide (i < 4096) <;> cases w.testBit (i / 64) <;> cases w.testBit (i % 64) <;> rfl
theorem K44 {w k : Nat} (hw : w < 2 ^ 64) (hk : 64 ≤ k) : w.testBit k = false :=
 Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) hk))
theorem O8 {w : Nat} (hw : w < 2 ^ 64) : Good (mkD w) := by
 apply d5
 ·intro i
  apply Bool.eq_iff_iff.2
  rw [i67]
  simp only [a4, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  ·rintro ⟨j, hj, w33, ⟨h1, h2⟩, C3⟩
   have e : (i - j) / 64 = i / 64 := by omega
   rw [e] at C3
   exact ⟨by omega, C3⟩
  ·rintro ⟨h1, h2⟩
   refine ⟨i % 64, by omega, by omega, ⟨by omega, by omega⟩, ?_⟩
   rwa [show (i - i % 64) / 64 = i / 64 by omega]
 ·intro i
  apply Bool.eq_iff_iff.2
  rw [a84]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  ·rintro ⟨j, hj, w33, h⟩
   have N4 : i - 64 * j < 64 := by
    by_contra hc
    rw [K44 hw (by omega)] at h
    exact Bool.noConfusion h
   rw [show i - 64 * j = i % 64 by omega] at h
   exact ⟨by omega, h⟩
  ·rintro ⟨h1, h2⟩
   refine ⟨i / 64, by omega, by omega, ?_⟩
   rwa [show i - 64 * (i / 64) = i % 64 by omega]
 ·exact a4 w
def I7 (a : G4) : G4 := m3 (Nat.xor a.1 x4) (Nat.xor a.2.1 U0) (Nat.xor a.2.2.1 U0) (Nat.xor a.2.2.2.1 K7)
def T2 (c : Bool) (a d : G4) : G4 :=
 cond c (m3 (Nat.lor a.1 d.1) (Nat.lor a.2.1 d.2.1) (Nat.lor a.2.2.1 d.2.2.1) (Nat.lor a.2.2.2.1 d.2.2.2.1))
  (m3 (Nat.land a.1 d.1) (Nat.land a.2.1 d.2.1) (Nat.land a.2.2.1 d.2.2.1) (Nat.land a.2.2.2.1 d.2.2.2.1))
theorem Z36 {a : G4} (h : Good a) : Good (I7 a) := by
 apply d5
 ·intro i
  simp only [t5, (h i).1, V8, c9]
  by_cases hi : i < 4096
  ·have : i / 64 < 64 := by omega
   simp [hi, this]
  ·simp [hi]
 ·intro i
  simp only [t5, (h i).2.1, V8, c9]
  by_cases hi : i < 4096
  ·have : i % 64 < 64 := by omega
   simp [hi, this]
  ·simp [hi]
 ·intro i
  simp only [t5, (h i).2.2.1, r6, c9]
  by_cases hi : i < 4096
  ·have : i / 64 < 64 := by omega
   by_cases h2 : i % 64 = 0 <;> simp [hi, this, h2]
  ·simp [hi]
theorem U35 (c : Bool) {a d : G4} (ha : Good a) (hd : Good d) : Good (T2 c a d) := by
 cases c
 ·apply d5
  ·intro i; simp only [Y2, (ha i).1, (hd i).1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [Y2, (ha i).2.1, (hd i).2.1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [Y2, (ha i).2.2.1, (hd i).2.2.1]
   cases decide (i < 4096) <;> cases decide (i % 64 = 0) <;> simp
 ·apply d5
  ·intro i; simp only [M8, (ha i).1, (hd i).1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [M8, (ha i).2.1, (hd i).2.1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [M8, (ha i).2.2.1, (hd i).2.2.1]
   cases decide (i < 4096) <;> cases decide (i % 64 = 0) <;> simp
theorem f5 {e : G4} (h : Good e) (i : Nat) : e.2.2.2.2.testBit i = true ↔
  i < 4096 ∧ e.1.testBit (i / 64) ≠ e.1.testBit (i % 64) := by
 rw [(h i).2.2.2]; simp [bne_iff_ne]
theorem g6 {e : G4} (h : Good e) (i : Nat) : (Nat.land e.2.1 e.2.2.2.2).testBit i = true ↔
  i < 4096 ∧ e.1.testBit (i / 64) = true ∧ e.1.testBit (i % 64) = false := by
 rw [Y2, (h i).1, (h i).2.2.2]
 by_cases hi : i < 4096
 ·simp only [hi, decide_true, Bool.true_and, true_and]
  cases e.1.testBit (i / 64) <;> cases e.1.testBit (i % 64) <;> simp
 ·simp [hi]
theorem a73 {e : G4} (h : Good e) (i : Nat) : (Nat.land e.2.2.1 e.2.2.2.2).testBit i = true ↔
  i < 4096 ∧ e.1.testBit (i % 64) = true ∧ e.1.testBit (i / 64) = false := by
 rw [Y2, (h i).2.1, (h i).2.2.2]
 by_cases hi : i < 4096
 ·simp only [hi, decide_true, Bool.true_and, true_and]
  cases e.1.testBit (i / 64) <;> cases e.1.testBit (i % 64) <;> simp
 ·simp [hi]
def acc : List G4 → Nat → Nat → Nat × Nat
 | [], M6, f7 => (M6, f7)
 | e :: l, M6, f7 => acc l (Nat.lor M6 e.2.2.2.2) (Nat.lor f7 (Nat.land M6 e.2.2.2.2))
theorem W96 (i : Nat) : ∀ (l : List G4) (M6 f7 : Nat), f7.testBit i = true → (acc l M6 f7).2.testBit i = true
 | [], _, _, h => h
 | _ :: l, _, _, h => W96 i l _ _ (by rw [M8, h]; rfl)
theorem T3 (i : Nat) : ∀ (l : List G4) (M6 f7 : Nat) (u : G4), M6.testBit i = true → u ∈ l →
    u.2.2.2.2.testBit i = true → (acc l M6 f7).2.testBit i = true
  | [], _, _, _, _, hu, _ => by simp at hu
  | v :: l, M6, f7, u, h1, hu, h2 => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact W96 i l _ _ (by rw [M8, Y2, h1, h2]; simp)
    · exact T3 i l _ _ u (by rw [M8, h1]; rfl) hu h2
theorem M5 (i : Nat) : ∀ (l : List G4) (M6 f7 : Nat) (u v : G4), u ∈ l → v ∈ l → u ≠ v →
    u.2.2.2.2.testBit i = true → v.2.2.2.2.testBit i = true → (acc l M6 f7).2.testBit i = true
  | [], _, _, _, _, hu, _, _, _, _ => by simp at hu
  | w :: l, M6, f7, u, v, hu, hv, i1, h1, h2 => by
    rcases List.mem_cons.1 hu with rfl | hu'
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact absurd rfl i1
      · exact T3 i l _ _ v (by rw [M8, h1, Bool.or_true]) hv' h2
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact T3 i l _ _ u (by rw [M8, h2, Bool.or_true]) hu' h1
      · exact M5 i l _ _ u v hu' hv' i1 h1 h2
def nl : List G4 → Nat → Nat
 | [], a => a
 | e :: l, a => nl l (Nat.lor a (Nat.land e.2.1 e.2.2.2.2))
def J7 : List G4 → Nat → Nat
 | [], a => a
 | e :: l, a => J7 l (Nat.lor a (Nat.land e.2.2.1 e.2.2.2.2))
theorem O69 (i : Nat) : ∀ (l : List G4) (a : Nat), a.testBit i = true → (nl l a).testBit i = true
 | [], _, h => h
 | _ :: l, _, h => O69 i l _ (by rw [M8, h]; rfl)
theorem j3 (i : Nat) : ∀ (l : List G4) (a : Nat) (u : G4), u ∈ l →
    (Nat.land u.2.1 u.2.2.2.2).testBit i = true → (nl l a).testBit i = true
  | [], _, _, hu, _ => by simp at hu
  | v :: l, a, u, hu, h => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact O69 i l _ (by rw [M8, h, Bool.or_true])
    · exact j3 i l _ u hu h
theorem E78 (i : Nat) : ∀ (l : List G4) (a : Nat), a.testBit i = true → (J7 l a).testBit i = true
 | [], _, h => h
 | _ :: l, _, h => E78 i l _ (by rw [M8, h]; rfl)
theorem g95 (i : Nat) : ∀ (l : List G4) (a : Nat) (u : G4), u ∈ l →
    (Nat.land u.2.2.1 u.2.2.2.2).testBit i = true → (J7 l a).testBit i = true
  | [], _, _, hu, _ => by simp at hu
  | v :: l, a, u, hu, h => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact E78 i l _ (by rw [M8, h, Bool.or_true])
    · exact g95 i l _ u hu h
theorem z25 (i : Nat) (l : List G4) (h : (nl l 0).testBit i = false) (u : G4) (hu : u ∈ l) :
  (Nat.land u.2.1 u.2.2.2.2).testBit i = false := by
 cases e : (Nat.land u.2.1 u.2.2.2.2).testBit i
 ·rfl
 ·rw [j3 i l 0 u hu e] at h; exact absurd h Bool.noConfusion
theorem R40 (i : Nat) (l : List G4) (h : (J7 l 0).testBit i = false) (u : G4) (hu : u ∈ l) :
  (Nat.land u.2.2.1 u.2.2.2.2).testBit i = false := by
 cases e : (Nat.land u.2.2.1 u.2.2.2.2).testBit i
 ·rfl
 ·rw [g95 i l 0 u hu e] at h; exact absurd h Bool.noConfusion
theorem r5 {a b : Nat} (h : Nat.beq (Nat.land a b) a = false) : ∃ i, a.testBit i = true ∧ b.testBit i = false := by
 obtain ⟨i, hi⟩ := Nat.exists_testBit_ne_of_ne (Nat.ne_of_beq_eq_false h)
 refine ⟨i, ?_⟩
 rw [Y2] at hi
 revert hi
 cases a.testBit i <;> cases b.testBit i <;> simp
def t27 (sh y : Nat) : Bool := !(Nat.beq y 0) && !(Nat.beq y sh)
def s0 (sh a : Nat) : Bool := t27 sh (Nat.land sh a)
theorem F9 {sh a : Nat} (h : s0 sh a = true) : ∃ p P9, sh.testBit p = true ∧ sh.testBit P9 = true ∧
  a.testBit p = true ∧ a.testBit P9 = false := by
 simp only [s0, t27, Bool.and_eq_true, Bool.not_eq_true'] at h
 obtain ⟨p, hp⟩ := Nat.exists_testBit_of_ne_zero (Nat.ne_of_beq_eq_false h.1)
 obtain ⟨P9, F7⟩ := Nat.exists_testBit_ne_of_ne (Nat.ne_of_beq_eq_false h.2)
 rw [Y2] at hp F7
 refine ⟨p, P9, ?_⟩
 revert hp F7
 cases sh.testBit p <;> cases a.testBit p <;> cases sh.testBit P9 <;> cases a.testBit P9 <;> simp
def I1 (u f7 : Nat) : Nat := Nat.land (l8 (Nat.xor u (Nat.land u f7))) K7
def i8 (TD e : G4) (f7 : Nat) : Nat := I1 (Nat.land TD.2.2.2.2 e.2.2.2.2) f7
def Q7 (sh a b : Nat) : Bool := s0 sh a || s0 sh b
def pr (p P9 : G4 × Nat) : Bool := Q7 (Nat.land p.2 P9.2) p.1.2.2.2.1 P9.1.2.2.2.1
def p6 (TD : G4) (p : G4 × Nat) : Bool :=
 s0 (Nat.land p.2 TD.2.2.2.1) p.1.2.2.2.1 || s0 (Nat.land p.2 (Nat.xor TD.2.2.2.1 K7)) p.1.2.2.2.1
def U9 {α : Type} : List α → Nat → List α
 | [], _ => []
 | w :: l, m => cond (Nat.beq (Nat.land m 1) 1) (w :: U9 l (Nat.shiftRight m 1)) (U9 l (Nat.shiftRight m 1))
theorem C2 {α : Type} : ∀ (l : List α) (m : Nat), (U9 l m).Sublist l
  | [], _ => List.Sublist.slnil
  | w :: l, m => by
    simp only [U9]
    cases Nat.beq (Nat.land m 1) 1
    · exact (C2 l _).cons w
    · exact (C2 l _).cons_cons w
def C4 {α : Type} (f : α → α → Bool) : List α → Bool
 | [] => true
 | p :: l => l.all (f p) && C4 f l
theorem x6 {α : Type} (f : α → α → Bool) : ∀ (L : List α), C4 f L = true → ∀ p ∈ L, ∀ P9 ∈ L, p ≠ P9 →
    f p P9 = true ∨ f P9 p = true
  | [], _, p, hp, _, _, _ => by simp at hp
  | p0 :: l, h, p, hp, P9, F7, u6 => by
    simp only [C4, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases List.mem_cons.1 hp with e1 | hp1 <;> rcases List.mem_cons.1 F7 with e2 | hp2
    · exact (u6 (by rw [e1, e2])).elim
    · rw [e1]; exact Or.inl (h1 P9 hp2)
    · rw [e2]; exact Or.inr (h1 p hp1)
    · exact x6 f l h2 p hp1 P9 hp2 u6
def t78 (TD : G4) (L : List G4) (b : Nat) (β : Bool) (C : List (G4 × Nat)) : Bool :=
 Nat.blt (b + 2) (L.length + C.length + X5 β) && C4 pr C && (!β || C.all (p6 TD))
def F0 (TD : G4) (L : List G4) (b : Nat) (β : Bool) (m : Nat) : Bool :=
 t78 TD L b β ((U9 L m).map (fun e => (e, i8 TD e (acc L 0 0).2)))
def M0 (TD : G4) (M6 : Nat) : Bool := !(Nat.beq (Nat.land TD.2.2.2.2 M6) TD.2.2.2.2)
def D0 (k7 M23 : Nat) : Bool := !(Nat.beq (Nat.land k7 M23) k7)
def b4 (TD : G4) (L : List G4) (t : Nat) : Bool :=
 Nat.beq t 0 && D0 (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0)
def a59 (GE X : Nat) : Nat := Nat.land (l8 (Nat.land GE (F8 X))) K7
def E0 (LE Y : Nat) : Nat := Nat.land (X55 (Nat.land LE (z9 Y))) x4
def G3 (LE GE O1 NT E : Nat) : Nat := E0 LE (Nat.land (a59 GE (Nat.land E O1)) NT)
def v5 (LE GE O1 NT : Nat) : Nat → Nat → Nat
 | 0, E => E
 | n + 1, E => v5 LE GE O1 NT n (G3 LE GE O1 NT E)
def F48 (LE GE O1 NT t : Nat) : Bool := !(Nat.beq (v5 LE GE O1 NT (2 ^ t) x4) 0)
def o5 (TD : G4) (L : List G4) (t : Nat) : Bool :=
 F48 (Nat.xor U0 (nl L 0)) (Nat.xor U0 (J7 L 0)) TD.1 (Nat.xor TD.2.2.2.1 K7) t
def b9 (L : List G4) (b : Nat) : Bool := Nat.blt (b + 1) L.length
section C15
variable {T : Nat} {TD : G4} {L : List G4}
theorem x9 {v : Nat} (h : v ∈ (L.map Prod.fst).toFinset) : ∃ e ∈ L, e.1 = v := by
 rw [List.mem_toFinset, List.mem_map] at h; exact h
theorem W2 (I9 : TD.1 = T) (A1 : Good TD) (hL : ∀ e ∈ L, Good e) {e : G4} (he : e ∈ L) {p : Nat}
  (h : (i8 TD e (acc L 0 0).2).testBit p = true) :
  p < 4096 ∧ p % 64 = 0 ∧ ∀ hp : p / 64 < 64, C7 L9 (M7 T) (L.map Prod.fst).toFinset e.1 ⟨p / 64, hp⟩ := by
 unfold i8 I1 at h
 simp only [Y2, r6, Bool.and_eq_true, decide_eq_true_eq] at h
 obtain ⟨h1, hp1, hp2⟩ := h
 refine ⟨hp1, hp2, fun hp => ?_⟩
 obtain ⟨j, hj, t9⟩ := (X2 _ _).1 h1
 simp only [t5, Y2] at t9
 have e1 : (p + j) / 64 = p / 64 := by omega
 have e2 : (p + j) % 64 = j := by omega
 have hu : TD.2.2.2.2.testBit (p + j) = true ∧ e.2.2.2.2.testBit (p + j) = true ∧
   (acc L 0 0).2.testBit (p + j) = false := by
  revert t9
  cases TD.2.2.2.2.testBit (p + j) <;> cases e.2.2.2.2.testBit (p + j) <;>
   cases (acc L 0 0).2.testBit (p + j) <;> simp
 obtain ⟨J8, P8, l6⟩ := hu
 rw [f5 A1, e1, e2, I9] at J8
 have F4 := (f5 (hL e he) _).1 P8
 rw [e1, e2] at F4
 refine ⟨⟨j, hj⟩, J8.2, F4.2, fun v hv V5 => ?_⟩
 obtain ⟨e', l0, rfl⟩ := x9 hv
 show e'.1.testBit (p / 64) = e'.1.testBit j
 by_contra u6
 have C3 : e'.2.2.2.2.testBit (p + j) = true := by
  rw [f5 (hL e' l0), e1, e2]; exact ⟨J8.1, u6⟩
 have S4 : e' ≠ e := fun a8 => V5 (by rw [a8])
 rw [M5 (p + j) L 0 0 e' e l0 he S4 C3 P8] at l6
 exact Bool.noConfusion l6
theorem j1 (I9 : TD.1 = T) (A1 : Good TD) (hL : ∀ e ∈ L, Good e) {e e' : G4} (he : e ∈ L) (l0 : e' ∈ L)
    (u6 : e.1 ≠ e'.1) (h : pr (e, i8 TD e (acc L 0 0).2) (e', i8 TD e' (acc L 0 0).2) = true) :
    E5 L9 (M7 T) (L.map Prod.fst).toFinset e.1 e'.1 := by
  have key : ∀ f : G4, Good f → s0 (Nat.land (i8 TD e (acc L 0 0).2) (i8 TD e' (acc L 0 0).2)) f.2.2.2.1 = true →
      ∃ x y : Fin 64, C7 L9 (M7 T) (L.map Prod.fst).toFinset e.1 x ∧
        C7 L9 (M7 T) (L.map Prod.fst).toFinset e'.1 x ∧
        C7 L9 (M7 T) (L.map Prod.fst).toFinset e.1 y ∧
        C7 L9 (M7 T) (L.map Prod.fst).toFinset e'.1 y ∧ f.1.testBit x.val ≠ f.1.testBit y.val := by
    intro f hf hv
    obtain ⟨p, P9, h1, h2, C3, g9⟩ := F9 hv
    rw [Y2, Bool.and_eq_true] at h1 h2
    obtain ⟨l1, Y5, b8⟩ := W2 I9 A1 hL he h1.1
    obtain ⟨-, -, H7⟩ := W2 I9 A1 hL l0 h1.2
    obtain ⟨M6, f7, Q1⟩ := W2 I9 A1 hL he h2.1
    obtain ⟨-, -, r3⟩ := W2 I9 A1 hL l0 h2.2
    have k4 : p / 64 < 64 := by omega
    have X0 : P9 / 64 < 64 := by omega
    rw [(hf p).2.2.1] at C3
    rw [(hf P9).2.2.1] at g9
    simp only [l1, Y5, M6, f7, decide_true, Bool.true_and] at C3 g9
    refine ⟨⟨p / 64, k4⟩, ⟨P9 / 64, X0⟩, b8 k4, H7 k4, Q1 X0, r3 X0, ?_⟩
    show f.1.testBit (p / 64) ≠ f.1.testBit (P9 / 64)
    rw [C3, g9]; exact Bool.noConfusion
  unfold pr Q7 at h
  dsimp only at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨x, y, s1, s2, u8, r9, hd⟩ := key e (hL e he) h
    exact ⟨u6, x, y, s1, s2, u8, r9, Or.inl hd⟩
  · obtain ⟨x, y, s1, s2, u8, r9, hd⟩ := key e' (hL e' l0) h
    exact ⟨u6, x, y, s1, s2, u8, r9, Or.inr hd⟩
theorem M16 (I9 : TD.1 = T) (A1 : Good TD) (hL : ∀ e ∈ L, Good e) {e : G4} (he : e ∈ L)
  (h : p6 TD (e, i8 TD e (acc L 0 0).2) = true) : w0 L9 (M7 T) (L.map Prod.fst).toFinset e.1 := by
 unfold p6 at h
 dsimp only at h
 rw [Bool.or_eq_true] at h
 rcases h with h | h
 ·obtain ⟨p, P9, h1, h2, C3, g9⟩ := F9 h
  rw [Y2, Bool.and_eq_true] at h1 h2
  obtain ⟨l1, Y5, b8⟩ := W2 I9 A1 hL he h1.1
  obtain ⟨M6, f7, Q1⟩ := W2 I9 A1 hL he h2.1
  have k4 : p / 64 < 64 := by omega
  have X0 : P9 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [(A1 p).2.2.1] at t1
  rw [(A1 P9).2.2.1] at t2
  rw [(hL e he p).2.2.1] at C3
  rw [(hL e he P9).2.2.1] at g9
  simp only [l1, Y5, M6, f7, decide_true, Bool.true_and, I9] at C3 g9 t1 t2
  refine ⟨⟨p / 64, k4⟩, ⟨P9 / 64, X0⟩, b8 k4, Q1 X0, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (P9 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (P9 / 64)
   rw [C3, g9]; exact Bool.noConfusion
 ·obtain ⟨p, P9, h1, h2, C3, g9⟩ := F9 h
  rw [Y2, Bool.and_eq_true] at h1 h2
  obtain ⟨l1, Y5, b8⟩ := W2 I9 A1 hL he h1.1
  obtain ⟨M6, f7, Q1⟩ := W2 I9 A1 hL he h2.1
  have k4 : p / 64 < 64 := by omega
  have X0 : P9 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [t5, (A1 p).2.2.1, r6] at t1
  rw [t5, (A1 P9).2.2.1, r6] at t2
  rw [(hL e he p).2.2.1] at C3
  rw [(hL e he P9).2.2.1] at g9
  simp only [l1, Y5, M6, f7, decide_true, Bool.true_and, I9, Bool.xor_true, Bool.not_eq_true'] at C3 g9 t1 t2
  refine ⟨⟨p / 64, k4⟩, ⟨P9 / 64, X0⟩, b8 k4, Q1 X0, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (P9 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (P9 / 64)
   rw [C3, g9]; exact Bool.noConfusion
theorem S8 (ok : Nat → Prop) (t : Nat) (I9 : TD.1 = T) (A1 : Good TD) (hL : ∀ e ∈ L, Good e)
  (R0 : (L.map Prod.fst).Nodup) {b : Nat} {β : Bool} {m : Nat} (h : F0 TD L b β m = true) :
  ¬ R1 L9 ok T (L.map Prod.fst).toFinset b t := by
 intro L4
 have X7 := m5 L9 (M7 T) ok T (fun _ => rfl) L4
 unfold F0 t78 at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨⟨s7, R8⟩, k3⟩ := h
 have Q9 := C2 L m
 have n0 : ((U9 L m).map Prod.fst).Nodup := R0.sublist (Q9.map Prod.fst)
 have O2 : ∀ i ∈ ((U9 L m).map Prod.fst).toFinset, ∃ e ∈ U9 L m, e.1 = i := by
  intro i hi; rw [List.mem_toFinset, List.mem_map] at hi; exact hi
 have l7 : o9 L9 (M7 T) (L.map Prod.fst).toFinset ((U9 L m).map Prod.fst).toFinset β := by
  refine ⟨fun w hw => ?_, ?_, ?_⟩
  ·obtain ⟨e, he, rfl⟩ := O2 w hw
   exact List.mem_toFinset.2 (List.mem_map_of_mem (Q9.subset he))
  ·intro i hi j hj hij
   obtain ⟨x2, E9, rfl⟩ := O2 i hi
   obtain ⟨U6, W5, rfl⟩ := O2 j hj
   have u6 : (x2, i8 TD x2 (acc L 0 0).2) ≠ (U6, i8 TD U6 (acc L 0 0).2) :=
    fun a8 => hij (by rw [(Prod.mk.inj a8).1])
   rcases x6 pr _ R8 _ (List.mem_map_of_mem (f := fun e => (e, i8 TD e (acc L 0 0).2)) E9)
    _ (List.mem_map_of_mem (f := fun e => (e, i8 TD e (acc L 0 0).2)) W5) u6 with h1 | h1
   ·exact j1 I9 A1 hL (Q9.subset E9) (Q9.subset W5) hij h1
   ·exact N0 L9 (M7 T) (j1 I9 A1 hL (Q9.subset W5) (Q9.subset E9) (Ne.symm hij) h1)
  ·intro hb i hi
   obtain ⟨x2, E9, rfl⟩ := O2 i hi
   rw [hb] at k3
   simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at k3
   exact M16 I9 A1 hL (Q9.subset E9)
    (k3 _ (List.mem_map_of_mem (f := fun e => (e, i8 TD e (acc L 0 0).2)) E9))
 have h1 := X7.2 _ β l7
 rw [List.toFinset_card_of_nodup R0, List.toFinset_card_of_nodup n0, List.length_map, List.length_map] at h1
 have h2 : b + 2 < L.length + ((U9 L m).map (fun e => (e, i8 TD e (acc L 0 0).2))).length + X5 β := by
  rw [← Nat.blt_eq]; exact s7
 rw [List.length_map] at h2
 omega
theorem K0 (ok : Nat → Prop) (b t : Nat) (I9 : TD.1 = T) (A1 : Good TD) (hL : ∀ e ∈ L, Good e)
  (h : b4 TD L t = true) : ¬ R1 L9 ok T (L.map Prod.fst).toFinset b t := by
 intro L4
 unfold b4 D0 at h
 rw [Bool.and_eq_true, Bool.not_eq_true'] at h
 obtain ⟨P1, h⟩ := h
 have A51 : t = 0 := Nat.eq_of_beq_eq_true P1
 subst A51
 have hm := G92 L9 (M7 T) ok T (fun _ => rfl) L4
 obtain ⟨i, h1, h2⟩ := r5 h
 obtain ⟨d7, W0, K66⟩ := (g6 A1 i).1 h1
 rw [I9] at W0 K66
 obtain ⟨w, hw, j2, Q84⟩ := hm ⟨i / 64, by omega⟩ ⟨i % 64, by omega⟩ W0 K66
 obtain ⟨e, he, rfl⟩ := x9 hw
 have C3 := (g6 (hL e he) i).2 ⟨d7, j2, Q84⟩
 rw [j3 i L 0 e he C3] at h2
 exact Bool.noConfusion h2
theorem t72 (hL : ∀ e ∈ L, Good e) {i x y : Nat} (hi : i < 4096) (hx : i / 64 = x) (hy : i % 64 = y)
  (m9 : x < 64) (T4 : y < 64) (h : (Nat.xor U0 (nl L 0)).testBit i = true) :
  Le L9 (L.map Prod.fst).toFinset ⟨x, m9⟩ ⟨y, T4⟩ := by
 subst hx hy
 rw [t5, V8] at h
 simp only [hi, decide_true, Bool.true_xor, Bool.not_eq_true'] at h
 intro w hw h1
 obtain ⟨e, he, rfl⟩ := x9 hw
 have a8 := z25 i L h e he
 show e.1.testBit (i % 64) = true
 cases e2 : e.1.testBit (i % 64)
 ·rw [(g6 (hL e he) i).2 ⟨hi, h1, e2⟩] at a8; exact absurd a8 Bool.noConfusion
 ·rfl
theorem h72 (hL : ∀ e ∈ L, Good e) {i x y : Nat} (hi : i < 4096) (hx : i / 64 = x) (hy : i % 64 = y)
  (m9 : x < 64) (T4 : y < 64) (h : (Nat.xor U0 (J7 L 0)).testBit i = true) :
  Le L9 (L.map Prod.fst).toFinset ⟨y, T4⟩ ⟨x, m9⟩ := by
 subst hx hy
 rw [t5, V8] at h
 simp only [hi, decide_true, Bool.true_xor, Bool.not_eq_true'] at h
 intro w hw h1
 obtain ⟨e, he, rfl⟩ := x9 hw
 have a8 := R40 i L h e he
 show e.1.testBit (i / 64) = true
 cases e2 : e.1.testBit (i / 64)
 ·rw [(a73 (hL e he) i).2 ⟨hi, h1, e2⟩] at a8; exact absurd a8 Bool.noConfusion
 ·rfl
def Inv (L : List G4) (T E j : Nat) : Prop :=
  (∀ i, 64 ≤ i → E.testBit i = false) ∧
    ∀ r (L4 : r < 64), E.testBit r = true → y0 L9 (M7 T) (L.map Prod.fst).toFinset j ⟨r, L4⟩
theorem c91 (I9 : TD.1 = T) (A1 : Good TD) (hL : ∀ e ∈ L, Good e) {E j : Nat} (M74 : Inv L T E j) :
  Inv L T (G3 (Nat.xor U0 (nl L 0)) (Nat.xor U0 (J7 L 0)) TD.1 (Nat.xor TD.2.2.2.1 K7) E) (j + 1) := by
 refine ⟨fun i hi => ?_, fun r L4 h => ?_⟩
 ·unfold G3 E0
  rw [Y2, c9]
  simp only [show ¬ i < 64 by omega, decide_false, Bool.and_false]
 unfold G3 E0 at h
 rw [Y2, Bool.and_eq_true] at h
 obtain ⟨i3, y2, z40⟩ := (x31 _ _).1 h.1
 rw [Y2, Bool.and_eq_true] at z40
 obtain ⟨J14, Z50⟩ := z40
 have U62 : r + 64 * i3 < 4096 := by omega
 have Z11 := t72 hL U62 (show (r + 64 * i3) / 64 = i3 by omega) (show (r + 64 * i3) % 64 = r by omega) y2 L4 J14
 obtain ⟨K1, Y21, l69, t98⟩ := (i67 _ _).1 Z50
 rw [Y2, Bool.and_eq_true] at t98
 obtain ⟨I3, N85⟩ := t98
 rw [t5, (A1 _).2.2.1, r6] at N85
 have g67 : decide (r + 64 * i3 - K1 < 4096) = true ∧ decide ((r + 64 * i3 - K1) % 64 = 0) = true ∧
   TD.1.testBit ((r + 64 * i3 - K1) / 64) = false := by
  revert N85
  cases decide (r + 64 * i3 - K1 < 4096) <;> cases decide ((r + 64 * i3 - K1) % 64 = 0) <;>
   cases TD.1.testBit ((r + 64 * i3 - K1) / 64) <;> simp
 obtain ⟨q61, G50, P7⟩ := g67
 have J49 := of_decide_eq_true q61
 have f68 := of_decide_eq_true G50
 have x2 : r + 64 * i3 - K1 = 64 * i3 := by omega
 rw [x2] at I3 P7
 rw [show 64 * i3 / 64 = i3 by omega, I9] at P7
 unfold a59 at I3
 rw [Y2, Bool.and_eq_true] at I3
 obtain ⟨m21, -⟩ := I3
 obtain ⟨p, hp, hP⟩ := (X2 _ _).1 m21
 rw [Y2, Bool.and_eq_true] at hP
 obtain ⟨K86, t9⟩ := hP
 have l36 : 64 * i3 + p < 4096 := by omega
 have F72 := h72 hL l36 (show (64 * i3 + p) / 64 = i3 by omega) (show (64 * i3 + p) % 64 = p by omega) y2 hp K86
 obtain ⟨k, hk, S58, P36⟩ := (a84 _ _).1 t9
 rw [Y2, Bool.and_eq_true] at P36
 obtain ⟨o1, m4⟩ := P36
 have s7 : 64 * i3 + p - 64 * k < 64 := by
  by_contra hc
  rw [M74.1 _ (by omega)] at o1
  exact Bool.noConfusion o1
 rw [show 64 * i3 + p - 64 * k = p by omega] at o1 m4
 rw [I9] at m4
 exact ⟨⟨p, hp⟩, ⟨i3, y2⟩, M74.2 p hp o1, m4, F72, P7, Z11⟩
theorem R45 (I9 : TD.1 = T) (A1 : Good TD) (hL : ∀ e ∈ L, Good e) :
    ∀ (n : Nat) {E j : Nat}, Inv L T E j →
      Inv L T (v5 (Nat.xor U0 (nl L 0)) (Nat.xor U0 (J7 L 0)) TD.1 (Nat.xor TD.2.2.2.1 K7) n E) (j + n)
  | 0, _, _, h => h
  | n + 1, E, j, h => by
    have := R45 I9 A1 hL n (c91 I9 A1 hL h)
    rw [show j + 1 + n = j + (n + 1) by omega] at this
    exact this
theorem O74 (ok : Nat → Prop) (b t : Nat) (I9 : TD.1 = T) (A1 : Good TD) (hL : ∀ e ∈ L, Good e)
  (h : o5 TD L t = true) : ¬ R1 L9 ok T (L.map Prod.fst).toFinset b t := by
 intro b7
 have hI : Inv L T x4 0 := ⟨fun i hi => by rw [c9]; exact decide_eq_false (by omega), fun _ _ _ => trivial⟩
 have N1 := R45 I9 A1 hL (2 ^ t) hI
 rw [Nat.zero_add] at N1
 unfold o5 F48 at h
 rw [Bool.not_eq_true'] at h
 obtain ⟨r, x1⟩ := Nat.exists_testBit_of_ne_zero (Nat.ne_of_beq_eq_false h)
 have L4 : r < 64 := by
  by_contra hc
  rw [N1.1 r (by omega)] at x1
  exact Bool.noConfusion x1
 exact d38 L9 (M7 T) ok T (fun _ => rfl) b7 ⟨r, L4⟩ (N1.2 r L4 x1)
theorem w5 (ok : Nat → Prop) (b t : Nat) (R0 : (L.map Prod.fst).Nodup)
    (h : b9 L b = true) : ¬ R1 L9 ok T (L.map Prod.fst).toFinset b t := by
  intro L4
  have X7 := m5 L9 (M7 T) ok T (fun _ => rfl) L4
  have l7 : o9 L9 (M7 T) (L.map Prod.fst).toFinset ∅ true :=
    ⟨Finset.empty_subset _, fun i hi => absurd hi (Finset.notMem_empty i),
      fun _ i hi => absurd hi (Finset.notMem_empty i)⟩
  have h1 := X7.2 ∅ true l7
  rw [List.toFinset_card_of_nodup R0, List.length_map, Finset.card_empty] at h1
  unfold b9 at h
  rw [Nat.blt_eq] at h
  simp only [X5] at h1
  omega
end C15
end w1
namespace L3
def T6 : Nat := 2 ^ 64 - 1
theorem U8 (p : Nat) : T6.testBit p = decide (p < 64) := Nat.testBit_two_pow_sub_one 64 p
theorem y8 : T6 < 2 ^ 64 := by unfold T6; omega
theorem k75 (a : Nat) (ha : a < 2 ^ 64) : T6 ^^^ a < 2 ^ 64 := Nat.xor_lt_two_pow y8 ha
theorem f1 (y : Nat) (hy : y < 2 ^ 64) : y &&& T6 = y := by
 unfold T6; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hy]
def bitsOf : List Bool → Nat
 | [] => 0
 | b :: l => cond b 1 0 + 2 * bitsOf l
theorem q62 : ∀ (l : List Bool) (n : Nat), (bitsOf l).testBit n = l.getD n false
  | [], n => by simp [bitsOf]
  | b :: l, 0 => by
      have h : (cond b 1 0 + 2 * bitsOf l) % 2 = cond b 1 0 := by cases b <;> simp only [cond] <;> omega
      simp only [bitsOf, Nat.testBit_zero, h, List.getD_cons_zero]
      cases b <;> rfl
  | b :: l, n + 1 => by
      have h : (cond b 1 0 + 2 * bitsOf l) / 2 = bitsOf l := by cases b <;> simp only [cond] <;> omega
      rw [bitsOf, Nat.testBit_succ, h, List.getD_cons_succ, q62 l n]
theorem t29 : ∀ (l : List Bool), bitsOf l < 2 ^ l.length
  | [] => by simp [bitsOf]
  | b :: l => by
      have := t29 l
      rw [bitsOf, List.length_cons, Nat.pow_succ]
      generalize 2 ^ l.length = m at *
      cases b <;> simp only [cond] <;> omega
theorem getD_eq (l : List Bool) (n : Nat) : l.getD n false = (l[n]?).getD false := by
 rw [List.getD_eq_getElem?_getD]
def U4 (i : Nat) : Nat := ((List.range 64).filter (fun p => p.testBit i)).foldr (fun p acc => acc ||| (1 <<< p)) 0
def S6 : List Nat := (List.range 6).map U4
theorem K34 : ∀ i < 6, U4 i = bitsOf ((List.range 64).map (fun p => p.testBit i)) := by
 decide +kernel
theorem z90 (i : Nat) (hi : i < 6) : U4 i < 2 ^ 64 := by
 rw [K34 i hi]
 have := t29 ((List.range 64).map (fun p => p.testBit i))
 simpa using this
theorem b83 (i : Nat) (hi : i < 6) (p : Nat) (hp : p < 64) : (U4 i).testBit p = p.testBit i := by
 rw [K34 i hi, q62, getD_eq, List.getElem?_map, List.getElem?_range hp]; rfl
theorem r4 : ∀ v ∈ S6, v < 2 ^ 64 := by
 intro v hv
 simp only [S6, List.mem_map, List.mem_range] at hv
 obtain ⟨i, hi, rfl⟩ := hv
 exact z90 i hi
open PEqualNP.CircuitLowerBounds in
def r8 : GateOp → List Nat → Nat
 | GateOp.and, xs => xs.foldr (fun x y => x &&& y) T6
 | GateOp.or, xs => xs.foldr (fun x y => x ||| y) 0
 | GateOp.not, xs => T6 ^^^ xs.headD 0
 | _, _ => 0
open PEqualNP.CircuitLowerBounds in
def x7 (w : List Nat) (g : Gate) : List Nat := w ++ [r8 g.op (g.inputs.map fun i => w.getD i 0)]
open PEqualNP.CircuitLowerBounds in
def q0 (i2 : List Gate) : List Nat := i2.foldl x7 S6
open PEqualNP.CircuitLowerBounds in
def j6 (op : GateOp) : Prop := op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not
def K6 (p : Nat) : List Bool := List.ofFn (fun i : Fin 6 => p.testBit i)
theorem J57 : ∀ p < 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => p.testBit i) = p := by
 simp only [PEqualNP.MetaComplexity.tableIndex, Fin.sum_univ_six]
 decide +kernel
theorem R35 (p : Nat) (hp : p < 64) : ∀ xs : List Nat,
    (xs.foldr (fun x y => x &&& y) T6).testBit p = (xs.map fun v => v.testBit p).all id
  | [] => by simp [U8, hp]
  | x :: xs => by
      rw [List.foldr_cons, Nat.testBit_and, R35 p hp xs]; simp
theorem W12 (p : Nat) : ∀ xs : List Nat,
    (xs.foldr (fun x y => x ||| y) 0).testBit p = (xs.map fun v => v.testBit p).any id
  | [] => by simp
  | x :: xs => by
      rw [List.foldr_cons, Nat.testBit_or, W12 p xs]; simp
open PEqualNP.CircuitLowerBounds in
theorem n19 (op : GateOp) (U1 : j6 op) (xs : List Nat) (p : Nat) (hp : p < 64) :
  (r8 op xs).testBit p = op.eval (xs.map fun v => v.testBit p) := by
 rcases U1 with rfl | rfl | rfl
 ·exact R35 p hp xs
 ·exact W12 p xs
 ·show (T6 ^^^ xs.headD 0).testBit p = !((xs.map fun v => v.testBit p).headD false)
  rw [Nat.testBit_xor, U8, decide_eq_true hp]
  cases xs <;> simp
theorem F80 : ∀ xs : List Nat, xs.foldr (fun x y => x &&& y) T6 < 2 ^ 64
 | [] => y8
 | x :: xs => Nat.and_lt_two_pow x (F80 xs)
theorem r63 : ∀ xs : List Nat, (∀ v ∈ xs, v < 2 ^ 64) → xs.foldr (fun x y => x ||| y) 0 < 2 ^ 64
 | [], _ => by decide
 | x :: xs, h => Nat.or_lt_two_pow (h x (by simp)) (r63 xs (fun v hv => h v (by simp [hv])))
open PEqualNP.CircuitLowerBounds in
theorem m6 (op : GateOp) (xs : List Nat) (h : ∀ v ∈ xs, v < 2 ^ 64) : r8 op xs < 2 ^ 64 := by
  cases op with
  | and => exact F80 xs
  | or => exact r63 xs h
  | not =>
    apply k75
    cases xs with
    | nil => show 0 < 2 ^ 64; decide
    | cons x xs => exact h x (by simp)
  | mod m => show 0 < 2 ^ 64; decide
  | maj => show 0 < 2 ^ 64; decide
theorem Y0 (w : List Nat) (p i : Nat) : (w.getD i 0).testBit p = (w.map fun v => v.testBit p).getD i false := by
 rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
 cases w[i]? <;> simp
theorem N7 (w : List Nat) (hw : ∀ v ∈ w, v < 2 ^ 64) (i : Nat) : w.getD i 0 < 2 ^ 64 := by
 rw [List.getD_eq_getElem?_getD]
 cases h : w[i]? with
 | none => show 0 < 2 ^ 64; decide
 | some v => exact hw v (List.mem_of_getElem? h)
open PEqualNP.CircuitLowerBounds in
theorem A9 (p : Nat) (hp : p < 64) : ∀ (i2 : List Gate) (w : List Nat) (w' : List Bool),
    (∀ g ∈ i2, j6 g.op) → w.map (fun v => v.testBit p) = w' → (∀ v ∈ w, v < 2 ^ 64) →
    (i2.foldl x7 w).map (fun v => v.testBit p) =
      i2.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w' ∧
    ∀ v ∈ i2.foldl x7 w, v < 2 ^ 64
  | [], w, w', _, h, N4 => ⟨h, N4⟩
  | g :: i2, w, w', U1, h, N4 => by
      rw [List.foldl_cons, List.foldl_cons]
      apply A9 p hp i2
      · exact fun g' hg' => U1 g' (by simp [hg'])
      · rw [x7, List.map_append, h, List.map_cons, List.map_nil,
          n19 g.op (U1 g (by simp)) _ p hp, List.map_map]
        congr 3
        apply List.map_congr_left
        intro i _
        simp only [Function.comp, Y0, h]
      · intro v hv
        rw [x7, List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact N4 v hv
        · apply m6
          intro x hx
          simp only [List.mem_map] at hx
          obtain ⟨i, _, rfl⟩ := hx
          exact N7 w N4 i
theorem c50 (p : Nat) (hp : p < 64) : S6.map (fun v => v.testBit p) = K6 p := by
 simp only [S6, List.map_map, K6]
 have : ∀ i ∈ List.range 6, ((fun v : Nat => v.testBit p) ∘ U4) i = p.testBit i := by
  intro i hi; exact b83 i (List.mem_range.mp hi) p hp
 rw [List.map_congr_left this]
 rfl
theorem y4 (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : ∀ p < 64, x.testBit p = y.testBit p) :
  x = y := by
 apply Nat.eq_of_testBit_eq
 intro p
 rcases Nat.lt_or_ge p 64 with hp | hp
 ·exact h p hp
 ·rw [Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hp)),
   Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hp))]
open PEqualNP.CircuitLowerBounds in
theorem A23 (T s : Nat) (I9 : T < 2 ^ 64)
    (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x => T.testBit (PEqualNP.MetaComplexity.tableIndex x)) s) :
    ∃ (i2 : List Gate) (o : Nat), (∀ g ∈ i2, j6 g.op ∧ g.inputs.length ≤ 2) ∧ i2.length ≤ s ∧
      (q0 i2).getD o 0 = T ∧ ∀ v ∈ q0 i2, v < 2 ^ 64 := by
  obtain ⟨C, w2, z2, I0⟩ := h
  have U1 : ∀ g ∈ C.gates, j6 g.op := by
    intro g hg
    have := (w2 g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact this
  have s7 := (A9 0 (by decide) C.gates S6 _ U1 rfl r4).2
  refine ⟨C.gates, C.output, fun g hg => ⟨U1 g hg, (w2 g hg).2⟩, z2, ?_, s7⟩
  apply y4 _ _ (N7 _ s7 _) I9
  intro p hp
  have hw := (A9 p hp C.gates S6 (K6 p) U1 (c50 p hp) r4).1
  have he : C.eval (K6 p) = T.testBit (PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => p.testBit i)) :=
    I0 (fun i : Fin 6 => p.testBit i)
  rw [J57 p hp] at he
  rw [← he, Y0]
  show _ = (C.wires (K6 p)).getD C.output false
  unfold Circuit.wires
  rw [← hw]
abbrev c8 := PEqualNP.CircuitLowerBounds.GateOp × List Nat
def V3 (g : c8) : Nat := r8 g.1 g.2
def z8 (L : List c8) : List Nat := L.map V3
def p7 : List Nat → List c8 → Prop
 | _, [] => True
 | A, g :: L => (∀ x ∈ g.2, x ∈ A ∨ x = 0 ∨ x = T6) ∧ p7 (A ++ [V3 g]) L
open PEqualNP.CircuitLowerBounds in
def D7 : List Nat → List Gate → List c8
 | _, [] => []
 | w, g :: i2 => (g.op, g.inputs.map fun i => w.getD i 0) :: D7 (x7 w g) i2
open PEqualNP.CircuitLowerBounds in
theorem v3 : ∀ (i2 : List Gate) (w : List Nat),
    p7 w (D7 w i2) ∧ w ++ z8 (D7 w i2) = i2.foldl x7 w ∧ (D7 w i2).length = i2.length ∧
    ∀ g ∈ D7 w i2, ∃ C9 ∈ i2, g.1 = C9.op ∧ g.2.length = C9.inputs.length
  | [], w => ⟨trivial, by simp [z8, D7], rfl, by simp [D7]⟩
  | g :: i2, w => by
      obtain ⟨h1, h2, C3, g9⟩ := v3 i2 (x7 w g)
      refine ⟨⟨?_, h1⟩, ?_, by simp [D7, C3], ?_⟩
      · intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨i, _, rfl⟩ := hx
        rw [List.getD_eq_getElem?_getD]
        cases h : w[i]? with
        | none => exact Or.inr (Or.inl rfl)
        | some v => exact Or.inl (List.mem_of_getElem? h)
      · rw [List.foldl_cons, ← h2, D7, z8, List.map_cons, x7]
        simp [z8, V3]
      · intro g' hg'
        simp only [D7, List.mem_cons] at hg'
        rcases hg' with rfl | hg'
        · exact ⟨g, by simp, rfl, by simp⟩
        · obtain ⟨C9, V9, e1, e2⟩ := g9 g' hg'
          exact ⟨C9, by simp [V9], e1, e2⟩
theorem X22 (T : Nat) (n4 : T ≠ 0)
    (i2 : List PEqualNP.CircuitLowerBounds.Gate) (o : Nat)
    (hg : ∀ g ∈ i2, j6 g.op ∧ g.inputs.length ≤ 2) (W7 : (q0 i2).getD o 0 = T) :
    ∃ L : List c8, p7 S6 L ∧ L.length = i2.length ∧ (∀ g ∈ L, j6 g.1 ∧ g.2.length ≤ 2) ∧
      T ∈ S6 ++ z8 L := by
  obtain ⟨h1, h2, C3, g9⟩ := v3 i2 S6
  refine ⟨D7 S6 i2, h1, C3, ?_, ?_⟩
  · intro g hg'
    obtain ⟨C9, V9, e1, e2⟩ := g9 g hg'
    rw [e1, e2]; exact hg C9 V9
  · rw [h2]
    rw [q0, List.getD_eq_getElem?_getD] at W7
    cases h : (i2.foldl x7 S6)[o]? with
    | none => rw [h] at W7; exact absurd W7.symm n4
    | some v => rw [h] at W7; subst W7; exact List.mem_of_getElem? h
open PEqualNP.CircuitLowerBounds in
def u7 : List Nat → List c8 → Prop
  | _, [] => True
  | A, g :: L => V3 g ∉ A ∧ (V3 g ≠ 0 ∧ V3 g ≠ T6) ∧
      ((∃ x y, (g.1 = GateOp.and ∨ g.1 = GateOp.or) ∧ g.2 = [x, y] ∧ x ∈ A ∧ y ∈ A ∧ x ≠ y ∧ x ≠ T6 ^^^ y) ∨
       (∃ x, g.1 = GateOp.not ∧ g.2 = [x] ∧ x ∈ A)) ∧
      (L = [] ∨ ∃ g' ∈ L, V3 g ∈ g'.2) ∧ u7 (A ++ [V3 g]) L
def Q3 (C : List Nat) (u : Nat) : Prop := u ∈ C ∨ u = 0 ∨ u = T6
open PEqualNP.CircuitLowerBounds in
def f2 : c8 → c8
 | (GateOp.not, xs) => (GateOp.not, [xs.headD 0])
 | g => g
def C5 (C : List Nat) (u : Nat) : Bool := decide (u ∈ C) || u == 0 || u == T6
def l4 (T u : Nat) (R : List c8) : Bool := (R.isEmpty && u == T) || R.any (fun g' => decide (u ∈ g'.2))
def T7 (T : Nat) : List Nat → List c8 → List c8
  | _, [] => []
  | C, g :: L =>
    if C5 C (V3 g) then T7 T C L
    else if l4 T (V3 g) (T7 T (C ++ [V3 g]) L) then f2 g :: T7 T (C ++ [V3 g]) L
    else T7 T (C ++ [V3 g]) L
theorem s5 (T : Nat) (C : List Nat) (g : c8) (L : List c8) : T7 T C (g :: L) =
  if C5 C (V3 g) then T7 T C L
  else if l4 T (V3 g) (T7 T (C ++ [V3 g]) L) then f2 g :: T7 T (C ++ [V3 g]) L
  else T7 T (C ++ [V3 g]) L := rfl
theorem a6 (C : List Nat) (u : Nat) : C5 C u = true ↔ Q3 C u := by
 simp [C5, Q3, or_assoc]
theorem d9 (T u : Nat) (R : List c8) : l4 T u R = true ↔ (R = [] ∧ u = T) ∨ ∃ g' ∈ R, u ∈ g'.2 := by
 simp [l4, List.any_eq_true]
open PEqualNP.CircuitLowerBounds in
theorem B8 (g : c8) : V3 (f2 g) = V3 g := by
 obtain ⟨o, l⟩ := g
 cases o <;> rfl
theorem N6 (T : Nat) : ∀ (L : List c8) (C : List Nat), (T7 T C L).length ≤ L.length
  | [], _ => by simp [T7]
  | g :: L, C => by
      rw [s5]
      have h1 := N6 T L C
      have h2 := N6 T L (C ++ [V3 g])
      split
      · simp; omega
      · split
        · simp; omega
        · simp; omega
theorem M1 (T : Nat) : ∀ (L : List c8) (C : List Nat), T7 T C L ≠ [] →
    (z8 (T7 T C L)).getLast? = some T
  | [], _, h => absurd rfl h
  | g :: L, C, h => by
      rw [s5] at h ⊢
      split
      · rw [if_pos (by assumption)] at h; exact M1 T L C h
      · rw [if_neg (by assumption)] at h
        split
        · rename_i hk
          rw [d9] at hk
          cases b7 : T7 T (C ++ [V3 g]) L with
          | nil =>
            rw [b7] at hk
            rcases hk with ⟨_, hu⟩ | ⟨g', hg', _⟩
            · simp [z8, B8, hu]
            · simp at hg'
          | cons E95 R =>
            have := M1 T L (C ++ [V3 g]) (by rw [b7]; simp)
            rw [b7] at this
            simpa [z8, List.getLast?_cons_cons] using this
        · rw [if_neg (by assumption)] at h; exact M1 T L _ h
theorem v74 {C : List Nat} {x : Nat} (u : Nat) (h : Q3 C x) : Q3 (C ++ [u]) x := by
 rcases h with h | h | h
 ·exact Or.inl (List.mem_append_left _ h)
 ·exact Or.inr (Or.inl h)
 ·exact Or.inr (Or.inr h)
theorem B5 {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) {x : Nat} (h : Q3 C x) : x < 2 ^ 64 := by
 rcases h with h | rfl | rfl
 ·exact hC x h
 ·exact Nat.two_pow_pos 64
 ·exact y8
theorem S9 (T : Nat) (Q0 : T ≠ 0) (X8 : T ≠ T6) : ∀ (L : List c8) (C D : List Nat), p7 D L →
    (∀ x ∈ D, Q3 C x) → T ∈ D ++ z8 L → T7 T C L = [] → T ∈ C
  | [], C, D, _, hD, I9, _ => by
      simp [z8] at I9
      rcases hD T I9 with h | h | h
      · exact h
      · exact absurd h Q0
      · exact absurd h X8
  | g :: L, C, D, ⟨_, hw⟩, hD, I9, h => by
      have e47 : T ∈ (D ++ [V3 g]) ++ z8 L := by simpa [z8] using I9
      rw [s5] at h
      split at h
      · rename_i hd
        rw [a6] at hd
        apply S9 T Q0 X8 L C _ hw _ e47 h
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hD x hx
        · rw [List.mem_singleton] at hx; subst hx; exact hd
      · split at h
        · cases h
        · rename_i hk
          have hC := S9 T Q0 X8 L (C ++ [V3 g]) _ hw (fun x hx => by
            rcases List.mem_append.mp hx with hx | hx
            · exact v74 _ (hD x hx)
            · rw [List.mem_singleton] at hx; subst hx; exact Or.inl (List.mem_append_right _ (by simp))) e47 h
          rcases List.mem_append.mp hC with hC | hC
          · exact hC
          · rw [List.mem_singleton] at hC
            exact absurd ((d9 _ _ _).mpr (Or.inl ⟨h, hC.symm⟩)) hk
theorem k8 (y : Nat) (hy : y < 2 ^ 64) (p : Nat) (hp : 64 ≤ p) : y.testBit p = false :=
 Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hp))
theorem J11 (y : Nat) (hy : y < 2 ^ 64) : T6 &&& y = y := by
 rw [Nat.and_comm]; exact f1 y hy
theorem B67 (y : Nat) (hy : y < 2 ^ 64) : T6 ||| y = T6 := by
 apply Nat.eq_of_testBit_eq; intro p
 rw [Nat.testBit_or, U8]
 rcases Nat.lt_or_ge p 64 with h | h
 ·simp [h]
 ·simp [Nat.not_lt.mpr h, k8 y hy p h]
theorem X31 (y : Nat) (hy : y < 2 ^ 64) : (T6 ^^^ y) &&& y = 0 := by
 apply Nat.eq_of_testBit_eq; intro p
 rw [Nat.testBit_and, Nat.testBit_xor, U8, Nat.zero_testBit]
 rcases Nat.lt_or_ge p 64 with h | h
 ·cases y.testBit p <;> simp [h]
 ·simp [Nat.not_lt.mpr h, k8 y hy p h]
theorem z50 (y : Nat) (hy : y < 2 ^ 64) : (T6 ^^^ y) ||| y = T6 := by
 apply Nat.eq_of_testBit_eq; intro p
 rw [Nat.testBit_or, Nat.testBit_xor, U8]
 rcases Nat.lt_or_ge p 64 with h | h
 ·cases y.testBit p <;> simp [h]
 ·simp [Nat.not_lt.mpr h, k8 y hy p h]
theorem y74 {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) (x y : Nat) (hx : Q3 C x) (hy : Q3 C y)
  (hu : ¬ Q3 C (x &&& y)) : x ∈ C ∧ y ∈ C ∧ x ≠ y ∧ x ≠ T6 ^^^ y := by
 have X1 := B5 hC hx
 have w4 := B5 hC hy
 refine ⟨?_, ?_, ?_, ?_⟩
 ·rcases hx with h | rfl | rfl
  ·exact h
  ·exact absurd (Or.inr (Or.inl (Nat.zero_and y))) hu
  ·exact absurd (by rw [J11 y w4]; exact hy) hu
 ·rcases hy with h | rfl | rfl
  ·exact h
  ·exact absurd (Or.inr (Or.inl (Nat.and_zero x))) hu
  ·exact absurd (by rw [f1 x X1]; exact hx) hu
 ·rintro rfl; exact hu (by rw [Nat.and_self]; exact hx)
 ·intro e; subst e; exact hu (Or.inr (Or.inl (X31 y w4)))
theorem y62 {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) (x y : Nat) (hx : Q3 C x) (hy : Q3 C y)
  (hu : ¬ Q3 C (x ||| y)) : x ∈ C ∧ y ∈ C ∧ x ≠ y ∧ x ≠ T6 ^^^ y := by
 have X1 := B5 hC hx
 have w4 := B5 hC hy
 refine ⟨?_, ?_, ?_, ?_⟩
 ·rcases hx with h | rfl | rfl
  ·exact h
  ·exact absurd (by rw [Nat.zero_or]; exact hy) hu
  ·exact absurd (Or.inr (Or.inr (B67 y w4))) hu
 ·rcases hy with h | rfl | rfl
  ·exact h
  ·exact absurd (by rw [Nat.or_zero]; exact hx) hu
  ·exact absurd (Or.inr (Or.inr (by rw [Nat.or_comm]; exact B67 x X1))) hu
 ·rintro rfl; exact hu (by rw [Nat.or_self]; exact hx)
 ·intro e; subst e; exact hu (Or.inr (Or.inr (z50 y w4)))
theorem q95 {C : List Nat} (x : Nat) (hx : Q3 C x) (hu : ¬ Q3 C (T6 ^^^ x)) : x ∈ C := by
 rcases hx with h | rfl | rfl
 ·exact h
 ·exact absurd (Or.inr (Or.inr (Nat.xor_zero T6))) hu
 ·exact absurd (Or.inr (Or.inl (Nat.xor_self T6))) hu
open PEqualNP.CircuitLowerBounds in
theorem shape {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) (g : c8) (U1 : j6 g.1) (N4 : g.2.length ≤ 2)
    (H5 : ∀ x ∈ g.2, Q3 C x) (hu : ¬ Q3 C (V3 g)) :
    (∃ x y, ((f2 g).1 = GateOp.and ∨ (f2 g).1 = GateOp.or) ∧ (f2 g).2 = [x, y] ∧ x ∈ C ∧ y ∈ C ∧
      x ≠ y ∧ x ≠ T6 ^^^ y) ∨ (∃ x, (f2 g).1 = GateOp.not ∧ (f2 g).2 = [x] ∧ x ∈ C) := by
  obtain ⟨o, l⟩ := g
  simp only at U1 N4 H5
  rcases U1 with rfl | rfl | rfl
  · rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
    · exact absurd (Or.inr (Or.inr rfl)) hu
    · exfalso; apply hu
      show Q3 C (x &&& T6)
      rw [f1 x (B5 hC (H5 x (by simp)))]; exact H5 x (by simp)
    · left
      have e : V3 (GateOp.and, [x, y]) = x &&& y := by
        show x &&& (y &&& T6) = x &&& y
        rw [f1 y (B5 hC (H5 y (by simp)))]
      rw [e] at hu
      exact ⟨x, y, Or.inl rfl, rfl, y74 hC x y (H5 x (by simp)) (H5 y (by simp)) hu⟩
    · simp at N4
  · rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
    · exact absurd (Or.inr (Or.inl rfl)) hu
    · exfalso; apply hu
      show Q3 C (x ||| 0)
      rw [Nat.or_zero]; exact H5 x (by simp)
    · left
      have e : V3 (GateOp.or, [x, y]) = x ||| y := by
        show x ||| (y ||| 0) = x ||| y
        rw [Nat.or_zero]
      rw [e] at hu
      exact ⟨x, y, Or.inr rfl, rfl, y62 hC x y (H5 x (by simp)) (H5 y (by simp)) hu⟩
    · simp at N4
  · right
    refine ⟨l.headD 0, rfl, rfl, q95 _ ?_ hu⟩
    cases l with
    | nil => exact Or.inr (Or.inl rfl)
    | cons x l => exact H5 x (by simp)
theorem h9 (T : Nat) : ∀ (L : List c8) (C D B : List Nat), p7 D L → (∀ x ∈ D, Q3 C x) →
    (∀ g ∈ L, j6 g.1 ∧ g.2.length ≤ 2) → (∀ v ∈ C, v < 2 ^ 64) → (∀ x ∈ B, x ∈ C) →
    (∀ x ∈ C, (∃ g ∈ T7 T C L, x ∈ g.2) → x ∈ B) → u7 B (T7 T C L)
  | [], _, _, _, _, _, _, _, _, _ => trivial
  | g :: L, C, D, B, ⟨j2, hw⟩, hD, hg, hC, g7, X7 => by
      have H5 : ∀ x ∈ g.2, Q3 C x := by
        intro x hx
        rcases j2 x hx with h | h | h
        · exact hD x h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have T8 : ∀ g' ∈ L, j6 g'.1 ∧ g'.2.length ≤ 2 := fun g' hg' => hg g' (by simp [hg'])
      rw [s5] at X7 ⊢
      split
      · rename_i hd
        rw [if_pos hd] at X7
        rw [a6] at hd
        apply h9 T L C _ B hw _ T8 hC g7 X7
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hD x hx
        · rw [List.mem_singleton] at hx; subst hx; exact hd
      · rename_i hd
        rw [if_neg hd] at X7
        have D8 : ¬ Q3 C (V3 g) := fun h => hd ((a6 _ _).mpr h)
        have w81 : ∀ x ∈ D ++ [V3 g], Q3 (C ++ [V3 g]) x := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact v74 _ (hD x hx)
          · rw [List.mem_singleton] at hx; subst hx; exact Or.inl (List.mem_append_right _ (by simp))
        have u4 : ∀ v ∈ C ++ [V3 g], v < 2 ^ 64 := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact hC v hv
          · rw [List.mem_singleton] at hv; subst hv
            exact m6 _ _ (fun x hx => B5 hC (H5 x hx))
        split
        · rename_i hk
          rw [if_pos hk] at X7
          rw [d9] at hk
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [B8]; exact fun h => D8 (Or.inl (g7 _ h))
          · rw [B8]; exact ⟨fun h => D8 (Or.inr (Or.inl h)), fun h => D8 (Or.inr (Or.inr h))⟩
          · have y9 : ∀ x ∈ (f2 g).2, x ∈ C → x ∈ B := fun x hx M71 =>
              X7 x M71 ⟨f2 g, List.mem_cons_self .., hx⟩
            rcases shape hC g (hg g (by simp)).1 (hg g (by simp)).2 H5 D8 with
              ⟨x, y, U1, h2, hx, hy, I2, hc⟩ | ⟨x, U1, h2, hx⟩
            · exact Or.inl ⟨x, y, U1, h2, y9 x (by simp [h2]) hx, y9 y (by simp [h2]) hy, I2, hc⟩
            · exact Or.inr ⟨x, U1, h2, y9 x (by simp [h2]) hx⟩
          · rw [B8]
            rcases hk with ⟨h, _⟩ | h
            · exact Or.inl h
            · exact Or.inr h
          · rw [B8]
            apply h9 T L (C ++ [V3 g]) _ (B ++ [V3 g]) hw w81 T8 u4
            · intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact List.mem_append_left _ (g7 x hx)
              · exact List.mem_append_right _ hx
            · intro x hx L4
              rcases List.mem_append.mp hx with hx | hx
              · obtain ⟨g', hg', f82⟩ := L4
                exact List.mem_append_left _ (X7 x hx ⟨g', List.mem_cons_of_mem _ hg', f82⟩)
              · exact List.mem_append_right _ hx
        · rename_i hk
          rw [if_neg hk] at X7
          apply h9 T L (C ++ [V3 g]) _ B hw w81 T8 u4
          · intro x hx; exact List.mem_append_left _ (g7 x hx)
          · intro x hx L4
            rcases List.mem_append.mp hx with hx | hx
            · exact X7 x hx L4
            · rw [List.mem_singleton] at hx; subst hx
              exact absurd ((d9 _ _ _).mpr (Or.inr L4)) hk
theorem normalize (T : Nat) (n4 : T ≠ 0 ∧ T ≠ 2 ^ 64 - 1) (L : List c8) (U2 : p7 S6 L)
    (hg : ∀ g ∈ L, j6 g.1 ∧ g.2.length ≤ 2) (I9 : T ∈ S6 ++ z8 L) :
    ∃ u0 : List c8, u7 S6 u0 ∧ u0.length ≤ L.length ∧
      ((u0 = [] ∧ T ∈ S6) ∨ (z8 u0).getLast? = some T) := by
  have g4 : ∀ x ∈ S6, Q3 S6 x := fun x hx => Or.inl hx
  refine ⟨T7 T S6 L, h9 T L S6 S6 S6 U2 g4 hg r4 (fun x hx => hx) (fun x hx _ => hx),
    N6 T L S6, ?_⟩
  by_cases he : T7 T S6 L = []
  · exact Or.inl ⟨he, S9 T n4.1 n4.2 L S6 S6 U2 g4 I9 he⟩
  · exact Or.inr (M1 T L S6 he)
end L3
namespace L3
open E3
def F1 (w : Nat) : Prop := w < 2 ^ 64 ∧ w ≠ 0 ∧ w ≠ x4
abbrev B7 (T : Nat) (S : List Nat) (b t : Nat) : Prop := R1 L9 F1 T S.toFinset b t
section f86
variable {W P : Type} [DecidableEq W] (ev : W → P → Bool) (ok : W → Prop) (P2 : W)
theorem K5 (b t : Nat) : R1 ev ok P2 {P2} b t := fun _ A3 => A3.1 b t
theorem t6 {S S' : Finset W} {b t : Nat} (hs : P6 ev ok S S') (h : R1 ev ok P2 S' b t) :
  R1 ev ok P2 S b (t + 1) := fun Q A3 => A3.2.1 S S' b t hs (h Q A3)
theorem A4 {S S' : Finset W} {b t : Nat} (hs : X9 ev ok S S') (h : R1 ev ok P2 S' b t) :
  R1 ev ok P2 S (b + 1) t := fun Q A3 => A3.2.2 S S' b t hs (h Q A3)
theorem w20 {S : Finset W} {b t : Nat} (h : R1 ev ok P2 S b t) :
  ∀ b', b ≤ b' → R1 ev ok P2 S b' t := by
 refine h (fun S b t => ∀ b', b ≤ b' → R1 ev ok P2 S b' t) ⟨?_, ?_, ?_⟩
 ·intro b t b' _
  exact K5 ev ok P2 b' t
 ·intro S S' b t hs A3 b' hb
  exact t6 ev ok P2 hs (A3 b' hb)
 ·intro S S' b t hs A3 b' hb
  obtain ⟨m8, rfl⟩ : ∃ m8, b' = m8 + 1 := ⟨b' - 1, by omega⟩
  exact A4 ev ok P2 hs (A3 m8 (by omega))
theorem d28 {S : Finset W} {b t : Nat} (h : R1 ev ok P2 S b t) :
    S = {P2} ∨ (∃ t' S', t = t' + 1 ∧ P6 ev ok S S' ∧ R1 ev ok P2 S' b t') ∨
      (∃ b' S', b = b' + 1 ∧ X9 ev ok S S' ∧ R1 ev ok P2 S' b' t) := by
  refine (h (fun S b t => (S = {P2} ∨ (∃ t' S', t = t' + 1 ∧ P6 ev ok S S' ∧ R1 ev ok P2 S' b t') ∨
      (∃ b' S', b = b' + 1 ∧ X9 ev ok S S' ∧ R1 ev ok P2 S' b' t)) ∧ R1 ev ok P2 S b t)
    ⟨?_, ?_, ?_⟩).1
  · intro b t
    exact ⟨Or.inl rfl, K5 ev ok P2 b t⟩
  · intro S S' b t hs A3
    exact ⟨Or.inr (Or.inl ⟨t, S', rfl, hs, A3.2⟩), t6 ev ok P2 hs A3.2⟩
  · intro S S' b t hs A3
    exact ⟨Or.inr (Or.inr ⟨b, S', rfl, hs, A3.2⟩), A4 ev ok P2 hs A3.2⟩
end f86
def n6 (T : Nat) (L : List c8) (v : Nat) : Bool := L.any (fun g => decide (v ∈ g.2)) || v == T
open PEqualNP.CircuitLowerBounds in
def C8 (g : c8) : Bool :=
 match g.1 with
 | GateOp.not => true
 | _ => false
def a9 : List c8 → Nat
 | [] => 0
 | g :: L => cond (C8 g) 1 0 + a9 L
def w3 : List c8 → Nat
 | [] => 0
 | g :: L => cond (C8 g) 0 1 + w3 L
theorem t8 : ∀ L : List c8, w3 L + a9 L = L.length
  | [] => rfl
  | g :: L => by
      have := t8 L
      simp only [w3, a9, List.length_cons]
      cases C8 g <;> simp only [cond] <;> omega
theorem y5 (T : Nat) (g : c8) (L : List c8) (v : Nat) :
  n6 T (g :: L) v = (decide (v ∈ g.2) || n6 T L v) := by
 simp only [n6, List.any_cons, Bool.or_assoc]
theorem k92 : x4 = T6 := by rw [q8]; rfl
theorem e40 (T : Nat) (L : List c8) (A : List Nat) (x y u : Nat) (o : PEqualNP.CircuitLowerBounds.GateOp)
    (hu : n6 T L u = true) :
    ((A ++ [u]).filter (n6 T L)).toFinset =
      insert u (G9 (n6 T L y) y (G9 (n6 T L x) x (A.filter (n6 T ((o, [x, y]) :: L))).toFinset)) := by
  ext v
  simp only [Finset.mem_insert, Z3, List.mem_toFinset, List.mem_filter, List.mem_append,
    List.mem_singleton]
  rw [y5]
  constructor
  · rintro ⟨hv | rfl, h⟩
    · exact Or.inr ⟨⟨⟨hv, by rw [h, Bool.or_true]⟩, fun e => e ▸ h⟩, fun e => e ▸ h⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨⟨⟨hv, h1⟩, h2⟩, C3⟩)
    · exact ⟨Or.inr rfl, hu⟩
    · refine ⟨Or.inl hv, ?_⟩
      by_cases ex : v = x
      · subst ex; exact h2 rfl
      · by_cases t13 : v = y
        · subst t13; exact C3 rfl
        · have e : decide (v ∈ [x, y]) = false := by simp [ex, t13]
          rw [e, Bool.false_or] at h1
          exact h1
theorem r85 (T : Nat) (L : List c8) (A : List Nat) (x u : Nat) (o : PEqualNP.CircuitLowerBounds.GateOp)
    (hu : n6 T L u = true) :
    ((A ++ [u]).filter (n6 T L)).toFinset =
      insert u (G9 (n6 T L x) x (A.filter (n6 T ((o, [x]) :: L))).toFinset) := by
  ext v
  simp only [Finset.mem_insert, Z3, List.mem_toFinset, List.mem_filter, List.mem_append,
    List.mem_singleton]
  rw [y5]
  constructor
  · rintro ⟨hv | rfl, h⟩
    · exact Or.inr ⟨⟨hv, by rw [h, Bool.or_true]⟩, fun e => e ▸ h⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨⟨hv, h1⟩, h2⟩)
    · exact ⟨Or.inr rfl, hu⟩
    · refine ⟨Or.inl hv, ?_⟩
      by_cases ex : v = x
      · subst ex; exact h2 rfl
      · have e : decide (v ∈ [x]) = false := by simp [ex]
        rw [e, Bool.false_or] at h1
        exact h1
theorem k1 (T : Nat) (L : List c8) (A : List Nat) (o : PEqualNP.CircuitLowerBounds.GateOp) (l : List Nat)
  (x : Nat) (hx : x ∈ A) (X1 : x ∈ l) : x ∈ (A.filter (n6 T ((o, l) :: L))).toFinset := by
 rw [List.mem_toFinset, List.mem_filter, y5]
 exact ⟨hx, by simp [X1]⟩
theorem last_cons (T : Nat) (g : c8) (L : List c8) (h : (z8 (g :: L)).getLast? = some T) :
  (L = [] ∧ V3 g = T) ∨ (z8 L).getLast? = some T := by
 cases L with
 | nil => left; simpa [z8] using h
 | cons g' L => right; simpa [z8, List.getLast?_cons_cons] using h
theorem v7 (T : Nat) : ∀ (L : List c8) (A : List Nat), u7 A L → (∀ v ∈ A, v < 2 ^ 64) →
    ((L = [] ∧ T ∈ A) ∨ (z8 L).getLast? = some T) →
    R1 L9 F1 T (A.filter (n6 T L)).toFinset (w3 L) (a9 L)
  | [], A, _, _, N4 => by
      have I9 : T ∈ A := by
        rcases N4 with ⟨_, h⟩ | h
        · exact h
        · simp [z8] at h
      have e : (A.filter (n6 T [])).toFinset = {T} := by
        ext v
        simp only [List.mem_toFinset, List.mem_filter, Finset.mem_singleton, n6, List.any_nil, Bool.false_or,
          beq_iff_eq]
        constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨I9, rfl⟩
      rw [e]
      exact K5 L9 F1 T _ _
  | g :: L, A, ⟨r92, ⟨a8, hm⟩, T94, k40, w22⟩, g4, N4 => by
      have y41 : (L = [] ∧ V3 g = T) ∨ (z8 L).getLast? = some T := by
        rcases N4 with ⟨h, _⟩ | h
        · exact absurd h (List.cons_ne_nil _ _)
        · exact last_cons T g L h
      have hu : n6 T L (V3 g) = true := by
        rcases k40 with h | ⟨g', hg', hv⟩
        · rcases y41 with ⟨_, e⟩ | h'
          · simp [n6, e]
          · subst h; simp [z8] at h'
        · simp only [n6, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
          exact Or.inl ⟨g', hg', hv⟩
      have hlast : (L = [] ∧ T ∈ A ++ [V3 g]) ∨ (z8 L).getLast? = some T := by
        rcases y41 with ⟨h, e⟩ | h
        · exact Or.inl ⟨h, by rw [e]; simp⟩
        · exact Or.inr h
      obtain ⟨o, l⟩ := g
      have e9 : ∀ (s7 : V3 (o, l) < 2 ^ 64), F1 (V3 (o, l)) := fun s7 =>
        ⟨s7, a8, by rw [k92]; exact hm⟩
      rcases T94 with ⟨x, y, F3, N75, hx, hy, I2, _⟩ | ⟨x, F3, m46, hx⟩
      · simp only at F3 N75
        subst N75
        have s7 : V3 (o, [x, y]) < 2 ^ 64 := m6 _ _ (by
          intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl
          · exact g4 _ hx
          · exact g4 _ hy)
        have j9 : ∀ v ∈ A ++ [V3 (o, [x, y])], v < 2 ^ 64 := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact g4 v hv
          · rw [List.mem_singleton] at hv; rw [hv]; exact s7
        have d2 := v7 T L (A ++ [V3 (o, [x, y])]) w22 j9 hlast
        rw [e40 T L A x y _ o hu] at d2
        have J3 : w3 ((o, [x, y]) :: L) = w3 L + 1 := by
          rcases F3 with rfl | rfl <;> simp only [w3, C8, cond] <;> omega
        have j8 : a9 ((o, [x, y]) :: L) = a9 L := by
          rcases F3 with rfl | rfl <;> simp only [a9, C8, cond] <;> omega
        rw [J3, j8]
        have v8 : V3 (o, [x, y]) ∉ (A.filter (n6 T ((o, [x, y]) :: L))).toFinset := by
          rw [List.mem_toFinset, List.mem_filter]
          exact fun h => r92 h.1
        rcases F3 with rfl | rfl
        · refine A4 L9 F1 T ⟨x, y, _, false, _, _, k1 T L A _ _ x hx (by simp),
            k1 T L A _ _ y hy (by simp), I2, v8, e9 s7, ?_, rfl⟩ d2
          intro i
          show (x &&& (y &&& T6)).testBit i.val = (x.testBit i.val && y.testBit i.val)
          rw [Nat.testBit_and, Nat.testBit_and, U8, decide_eq_true i.isLt, Bool.and_true]
        · refine A4 L9 F1 T ⟨x, y, _, true, _, _, k1 T L A _ _ x hx (by simp),
            k1 T L A _ _ y hy (by simp), I2, v8, e9 s7, ?_, rfl⟩ d2
          intro i
          show (x ||| (y ||| 0)).testBit i.val = (x.testBit i.val || y.testBit i.val)
          rw [Nat.or_zero, Nat.testBit_or]
      · simp only at F3 m46
        subst m46
        subst F3
        have s7 : V3 (PEqualNP.CircuitLowerBounds.GateOp.not, [x]) < 2 ^ 64 := k75 x (g4 x hx)
        have j9 : ∀ v ∈ A ++ [V3 (PEqualNP.CircuitLowerBounds.GateOp.not, [x])], v < 2 ^ 64 := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact g4 v hv
          · rw [List.mem_singleton] at hv; rw [hv]; exact s7
        have d2 := v7 T L _ w22 j9 hlast
        rw [r85 T L A x _ _ hu] at d2
        have J3 : w3 ((PEqualNP.CircuitLowerBounds.GateOp.not, [x]) :: L) = w3 L := by
          simp only [w3, C8, cond]; omega
        have j8 : a9 ((PEqualNP.CircuitLowerBounds.GateOp.not, [x]) :: L) = a9 L + 1 := by
          simp only [a9, C8, cond]; omega
        rw [J3, j8]
        have v8 : V3 (PEqualNP.CircuitLowerBounds.GateOp.not, [x]) ∉
            (A.filter (n6 T ((PEqualNP.CircuitLowerBounds.GateOp.not, [x]) :: L))).toFinset := by
          rw [List.mem_toFinset, List.mem_filter]
          exact fun h => r92 h.1
        refine t6 L9 F1 T ⟨x, _, _, k1 T L A _ _ x hx (by simp), v8, e9 s7, ?_, rfl⟩ d2
        intro i
        show (T6 ^^^ x).testBit i.val = !x.testBit i.val
        rw [Nat.testBit_xor, U8, decide_eq_true i.isLt]
        cases x.testBit i.val <;> rfl
end L3
namespace L3
open E3
def Y7 (S : List Nat) (g : Nat) : Bool := S.any (fun v => v == g) || g == 0 || g == x4
def G1 (k : Bool) (w : Nat) (S : List Nat) : List Nat := cond k S (S.filter (fun v => v != w))
def O3 (c : Bool) (a d : Nat) : Nat := cond c (a ||| d) (a &&& d)
def U5 (S : List Nat) (a : Nat) : List (List Nat) :=
 cond (Y7 S (a ^^^ x4)) [] [G1 false a S ++ [a ^^^ x4], S ++ [a ^^^ x4]]
def r7 (S : List Nat) : List (List Nat) := S.flatMap (U5 S)
def pairs : List Nat → List (Nat × Nat)
 | [] => []
 | a :: l => l.map (fun d => (a, d)) ++ pairs l
def b5 (S : List Nat) (a d g : Nat) : List (List Nat) :=
 [false, true].flatMap (fun G5 => [false, true].map (fun H6 => G1 G5 d (G1 H6 a S) ++ [g]))
def n9 (S : List Nat) (a d : Nat) (c : Bool) : List (List Nat) :=
 cond (Y7 S (O3 c a d)) [] (b5 S a d (O3 c a d))
def l5 (S : List Nat) : List (List Nat) :=
 (pairs S).flatMap (fun p => n9 S p.1 p.2 false ++ n9 S p.1 p.2 true)
def S7 (S : List Nat) (b t : Nat) : List (List Nat × Nat × Nat) :=
  (match t with
    | 0 => []
    | t' + 1 => (r7 S).map (fun c => (c, b, t'))) ++
  (match b with
    | 0 => []
    | b' + 1 => (l5 S).map (fun c => (c, b', t)))
theorem l68 {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : ∀ i : Fin 64, x.testBit i.val = y.testBit i.val) :
  x = y := y4 x y hx hy (fun p hp => h ⟨p, hp⟩)
theorem x26 : x4 < 2 ^ 64 := by rw [k92]; exact y8
theorem J70 {S : List Nat} {g : Nat} (hg : g ∉ S) (a8 : g ≠ 0) (hm : g ≠ x4) : Y7 S g = false := by
 cases hb : Y7 S g
 ·rfl
 ·exfalso
  simp only [Y7, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hb
  rcases hb with (⟨v, hv, rfl⟩ | h) | h
  ·exact hg hv
  ·exact a8 h
  ·exact hm h
theorem U3 (k : Bool) (w : Nat) (S : List Nat) : (G1 k w S).toFinset = G9 k w S.toFinset := by
 cases k
 ·ext v
  simp only [G1, G9, cond, List.mem_toFinset, List.mem_filter, Finset.mem_erase, bne_iff_ne, ne_eq]
  exact and_comm
 ·rfl
theorem L0 (l : List Nat) (z : Nat) : (l ++ [z]).toFinset = insert z l.toFinset := by
 ext v
 simp [or_comm]
theorem c90 (H6 G5 : Bool) (a d : Nat) (X : Finset Nat) : G9 H6 a (G9 G5 d X) = G9 G5 d (G9 H6 a X) := by
 ext v
 simp only [Z3]
 constructor <;> rintro ⟨⟨h1, h2⟩, C3⟩ <;> exact ⟨⟨h1, C3⟩, h2⟩
theorem l76 : ∀ (S : List Nat) (a d : Nat), a ∈ S → d ∈ S → a ≠ d → (a, d) ∈ pairs S ∨ (d, a) ∈ pairs S
  | [], _, _, ha, _, _ => by simp at ha
  | x :: l, a, d, ha, hd, Z0 => by
      simp only [pairs, List.mem_append, List.mem_map, Prod.mk.injEq]
      rcases List.mem_cons.1 ha with rfl | ha'
      · rcases List.mem_cons.1 hd with rfl | hd'
        · exact absurd rfl Z0
        · exact Or.inl (Or.inl ⟨d, hd', rfl, rfl⟩)
      · rcases List.mem_cons.1 hd with rfl | hd'
        · exact Or.inr (Or.inl ⟨a, ha', rfl, rfl⟩)
        · rcases l76 l a d ha' hd' Z0 with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h)
theorem F82 (c : Bool) (a d i : Nat) : (O3 c a d).testBit i = R4 c (a.testBit i) (d.testBit i) := by
 cases c
 ·simp only [O3, R4, cond, Nat.testBit_and]
 ·simp only [O3, R4, cond, Nat.testBit_or]
theorem G85 (c : Bool) {a d : Nat} (ha : a < 2 ^ 64) (hd : d < 2 ^ 64) : O3 c a d < 2 ^ 64 := by
 cases c
 ·exact Nat.and_lt_two_pow a hd
 ·exact Nat.or_lt_two_pow ha hd
theorem X77 (c : Bool) (a d : Nat) : O3 c a d = O3 c d a := by
 cases c
 ·exact Nat.and_comm a d
 ·exact Nat.or_comm a d
theorem b45 (S : List Nat) (a d g : Nat) (H6 G5 : Bool) : G1 G5 d (G1 H6 a S) ++ [g] ∈ b5 S a d g := by
 cases H6 <;> cases G5 <;> simp [b5]
theorem I39 {S : List Nat} (i5 : ∀ w ∈ S, w < 2 ^ 64) {S' : Finset Nat}
  (h : P6 L9 F1 S.toFinset S') : ∃ c ∈ r7 S, c.toFinset = S' := by
 obtain ⟨a, z, k, ha, z1, e9, I0, rfl⟩ := h
 have ha' := List.mem_toFinset.1 ha
 have f88 := i5 a ha'
 have s41 : z = a ^^^ x4 := by
  apply l68 e9.1 (Nat.xor_lt_two_pow f88 x26)
  intro i
  have := I0 i
  simp only [L9] at this
  rw [this, Nat.testBit_xor, c9, decide_eq_true i.isLt]
  cases a.testBit i.val <;> rfl
 subst s41
 have hb := J70 (S := S) (fun h => z1 (List.mem_toFinset.2 h)) e9.2.1 e9.2.2
 refine ⟨G1 k a S ++ [a ^^^ x4], List.mem_flatMap.2 ⟨a, ha', ?_⟩, ?_⟩
 ·unfold U5
  rw [hb]
  cases k <;> simp [G1]
 ·rw [L0, U3]
theorem J51 {S : List Nat} (i5 : ∀ w ∈ S, w < 2 ^ 64) {S' : Finset Nat}
  (h : X9 L9 F1 S.toFinset S') : ∃ c ∈ l5 S, c.toFinset = S' := by
 obtain ⟨a, d, g, c, H6, G5, ha, hd, Z0, hg, e9, I0, rfl⟩ := h
 have ha' := List.mem_toFinset.1 ha
 have hd' := List.mem_toFinset.1 hd
 have Z26 : g = O3 c a d := by
  apply l68 e9.1 (G85 c (i5 a ha') (i5 d hd'))
  intro i
  have := I0 i
  simp only [L9] at this
  rw [this, F82]
 subst Z26
 have hb := J70 (S := S) (fun h => hg (List.mem_toFinset.2 h)) e9.2.1 e9.2.2
 have hc : ∀ (x y : Nat), O3 c x y = O3 c a d → Y7 S (O3 c x y) = false →
   ∀ H6 G5, G1 G5 y (G1 H6 x S) ++ [O3 c a d] ∈ n9 S x y false ++ n9 S x y true := by
  intro x y e T25 H6 G5
  cases c
  ·apply List.mem_append_left
   unfold n9
   rw [T25, ← e]
   exact b45 S x y _ H6 G5
  ·apply List.mem_append_right
   unfold n9
   rw [T25, ← e]
   exact b45 S x y _ H6 G5
 rcases l76 S a d ha' hd' Z0 with hp | hp
 ·refine ⟨G1 G5 d (G1 H6 a S) ++ [O3 c a d], List.mem_flatMap.2 ⟨(a, d), hp, hc a d rfl hb H6 G5⟩, ?_⟩
  rw [L0, U3, U3]
 ·have e := X77 c d a
  refine ⟨G1 H6 a (G1 G5 d S) ++ [O3 c a d], List.mem_flatMap.2 ⟨(d, a), hp, hc d a e (by rw [e]; exact hb) G5 H6⟩, ?_⟩
  rw [L0, U3, U3, c90]
def Y8 (x : Nat) : List Nat → List Nat
 | [] => [x]
 | y :: l => cond (Nat.ble x y) (x :: y :: l) (y :: Y8 x l)
def X6 : List Nat → List Nat
 | [] => []
 | x :: l => Y8 x (X6 l)
theorem S82 (x v : Nat) : ∀ l : List Nat, v ∈ Y8 x l ↔ v = x ∨ v ∈ l
  | [] => by simp [Y8]
  | y :: l => by
      unfold Y8
      cases Nat.ble x y
      · simp only [cond, List.mem_cons, S82 x v l]
        tauto
      · simp only [cond, List.mem_cons]
theorem C74 (v : Nat) : ∀ l : List Nat, v ∈ X6 l ↔ v ∈ l
  | [] => Iff.rfl
  | x :: l => by
      simp only [X6, S82, C74 v l, List.mem_cons]
theorem M35 (l : List Nat) : (X6 l).toFinset = l.toFinset := by
 ext v
 simp only [List.mem_toFinset, C74]
abbrev G8 := List Nat × Nat × Nat
def nth : List G8 → Nat → Option G8
 | [], _ => none
 | e :: _, 0 => some e
 | _ :: l, n + 1 => nth l n
theorem nth_mem : ∀ (l : List G8) (n : Nat) (e : G8), nth l n = some e → e ∈ l
  | [], _, _, h => by simp [nth] at h
  | x :: l, 0, e, h => by
      simp only [nth, Option.some.injEq] at h
      subst h; exact List.mem_cons_self ..
  | x :: l, n + 1, e, h => List.mem_cons_of_mem _ (nth_mem l n e h)
def b6 (D : List G8) (i : Nat) (k : G8) : Bool :=
 match nth D i with
 | some e => decide (e = (X6 k.1, k.2.1, k.2.2))
 | none => false
def P5 : List Nat → List (List Nat)
 | [] => [[]]
 | a :: l => P5 l ++ (P5 l).map (fun s => a :: s)
theorem l2 (p : Nat → Bool) : ∀ l : List Nat, l.filter p ∈ P5 l
  | [] => by simp [P5]
  | a :: l => by
      rw [List.filter_cons]
      cases p a
      · exact List.mem_append_left _ (l2 p l)
      · exact List.mem_append_right _ (List.mem_map.2 ⟨_, l2 p l, rfl⟩)
def Y3 (B : Nat) : List G8 := (P5 S6).flatMap (fun R => (List.range (B + 1)).map (fun t => (R, B - t, t)))
end L3
namespace n7
open E3 w1 L3
def R2 (k : Bool) (w : Nat) (L : List G4) : List G4 := cond k L (L.filter (fun e => !(Nat.beq e.1 w)))
theorem y7 (a w : Nat) : (!(Nat.beq a w)) = (a != w) := by
 cases h : Nat.beq a w
 ·have h' := Nat.ne_of_beq_eq_false h
  simp [h']
 ·have h' := Nat.eq_of_beq_eq_true h
  subst h'
  simp
theorem i0 (k : Bool) (w : Nat) (L : List G4) : (R2 k w L).map Prod.fst = G1 k w (L.map Prod.fst) := by
 cases k
 ·show (L.filter _).map Prod.fst = (L.map Prod.fst).filter _
  rw [List.filter_map]
  exact congrArg (List.map Prod.fst) (List.filter_congr (fun e _ => y7 e.1 w))
 ·rfl
def Z8 (S : List Nat) (g : Nat) : Bool := S.any (fun v => Nat.beq v g) || Nat.beq g 0 || Nat.beq g x4
theorem V65 (a b : Nat) : Nat.beq a b = (a == b) := by
 cases h : Nat.beq a b
 ·have h' := Nat.ne_of_beq_eq_false h
  simp [h']
 ·have h' := Nat.eq_of_beq_eq_true h
  subst h'
  simp
theorem a7 (S : List Nat) (g : Nat) : Z8 S g = Y7 S g := by
 simp only [Z8, Y7, V65]
theorem J5 {k : Bool} {w : Nat} {L : List G4} {e : G4} (h : e ∈ R2 k w L) : e ∈ L := by
 cases k
 ·exact (List.mem_filter.1 h).1
 ·exact h
theorem Z6 {α β γ δ : Type} (F : α → List β) (G : β → γ) (f : α → δ) (F' : δ → List γ)
    (h : ∀ a, (F a).map G = F' (f a)) : ∀ l : List α, (l.flatMap F).map G = (l.map f).flatMap F'
  | [] => rfl
  | a :: l => by
    simp only [List.flatMap_cons, List.map_append, List.map_cons, h, Z6 F G f F' h l]
def J4 (L : List G4) (a : G4) : List (List G4) :=
 cond (Z8 (L.map Prod.fst) (a.1 ^^^ x4)) [] [R2 false a.1 L ++ [I7 a], L ++ [I7 a]]
def G7 (L : List G4) : List (List G4) := L.flatMap (J4 L)
theorem l46 (L : List G4) (a : G4) : (J4 L a).map (List.map Prod.fst) = U5 (L.map Prod.fst) a.1 := by
 unfold J4 U5
 rw [a7]
 cases Y7 (L.map Prod.fst) (a.1 ^^^ x4)
 ·simp only [Bool.cond_false, List.map_cons, List.map_nil, List.map_append, i0]
  rfl
 ·rfl
theorem D57 (L : List G4) : (G7 L).map (List.map Prod.fst) = r7 (L.map Prod.fst) :=
 Z6 _ _ _ _ (l46 L) L
def a5 : List G4 → List (G4 × G4)
 | [] => []
 | a :: l => l.map (fun d => (a, d)) ++ a5 l
theorem m90 : ∀ L : List G4, (a5 L).map (fun p => (p.1.1, p.2.1)) = pairs (L.map Prod.fst)
  | [] => rfl
  | a :: l => by
    simp only [a5, pairs, List.map_append, List.map_map, List.map_cons, m90 l]
    rfl
theorem i9 : ∀ (L : List G4) (p : G4 × G4), p ∈ a5 L → p.1 ∈ L ∧ p.2 ∈ L
  | [], _, h => by simp [a5] at h
  | a :: l, p, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
      exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hd⟩
    · have := i9 l p h
      exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩
def A6 (L : List G4) (a d g : G4) : List (List G4) :=
 [false, true].flatMap (fun G5 => [false, true].map (fun H6 => R2 G5 d.1 (R2 H6 a.1 L) ++ [g]))
def N5 (L : List G4) (a d : G4) (c : Bool) : List (List G4) :=
 cond (Z8 (L.map Prod.fst) (O3 c a.1 d.1)) [] (A6 L a d (T2 c a d))
def q6 (L : List G4) : List (List G4) :=
 (a5 L).flatMap (fun p => N5 L p.1 p.2 false ++ N5 L p.1 p.2 true)
theorem R3 (c : Bool) (a d : G4) : (T2 c a d).1 = O3 c a.1 d.1 := by
 cases c <;> rfl
theorem T59 (L : List G4) (a d g : G4) : (A6 L a d g).map (List.map Prod.fst) = b5 (L.map Prod.fst) a.1 d.1 g.1 := by
 simp only [A6, b5, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.map_append,
  List.append_nil, i0]
theorem q74 (L : List G4) (a d : G4) (c : Bool) :
  (N5 L a d c).map (List.map Prod.fst) = n9 (L.map Prod.fst) a.1 d.1 c := by
 unfold N5 n9
 rw [a7]
 cases Y7 (L.map Prod.fst) (O3 c a.1 d.1)
 ·simp only [Bool.cond_false]
  rw [T59, R3]
 ·rfl
theorem D84 (L : List G4) : (q6 L).map (List.map Prod.fst) = l5 (L.map Prod.fst) := by
 unfold q6 l5
 rw [← m90]
 exact Z6 (fun p : G4 × G4 => N5 L p.1 p.2 false ++ N5 L p.1 p.2 true) (List.map Prod.fst)
  (fun p : G4 × G4 => (p.1.1, p.2.1))
  (fun p : Nat × Nat => n9 (L.map Prod.fst) p.1 p.2 false ++ n9 (L.map Prod.fst) p.1 p.2 true)
  (fun p => by rw [List.map_append, q74, q74]) _
def Y6 (L : List G4) (b t : Nat) : List (List G4 × Nat × Nat) :=
  (match t with
    | 0 => []
    | t' + 1 => (G7 L).map (fun c => (c, b, t'))) ++
  (match b with
    | 0 => []
    | b' + 1 => (q6 L).map (fun c => (c, b', t)))
theorem P85 (L : List G4) (b t : Nat) :
    (Y6 L b t).map (fun k => (k.1.map Prod.fst, k.2)) = S7 (L.map Prod.fst) b t := by
  unfold Y6 S7
  rw [List.map_append]
  congr 1
  · cases t with
    | zero => rfl
    | succ t' =>
      show List.map _ (List.map (fun c => (c, b, t')) (G7 L)) =
        List.map (fun c => (c, b, t')) (r7 (L.map Prod.fst))
      rw [← D57, List.map_map, List.map_map]
      rfl
  · cases b with
    | zero => rfl
    | succ b' =>
      show List.map _ (List.map (fun c => (c, b', t)) (q6 L)) =
        List.map (fun c => (c, b', t)) (l5 (L.map Prod.fst))
      rw [← D84, List.map_map, List.map_map]
      rfl
theorem v54 {L : List G4} (hL : ∀ e ∈ L, Good e) {c : List G4} (hc : c ∈ G7 L) :
  ∀ e ∈ c, Good e := by
 obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
 unfold J4 at hc
 rw [a7] at hc
 cases hb : Y7 (L.map Prod.fst) (a.1 ^^^ x4)
 ·rw [hb] at hc
  simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hc
  intro e he
  rcases hc with rfl | rfl <;> rcases List.mem_append.1 he with he | he
  ·exact hL e (J5 he)
  ·rw [List.mem_singleton.1 he]; exact Z36 (hL a ha)
  ·exact hL e he
  ·rw [List.mem_singleton.1 he]; exact Z36 (hL a ha)
 ·rw [hb] at hc
  simp at hc
theorem k76 {L : List G4} (hL : ∀ e ∈ L, Good e) {a d g : G4} (hg : Good g) {c : List G4}
  (hc : c ∈ A6 L a d g) : ∀ e ∈ c, Good e := by
 obtain ⟨G5, -, hc⟩ := List.mem_flatMap.1 hc
 obtain ⟨H6, -, rfl⟩ := List.mem_map.1 hc
 intro e he
 rcases List.mem_append.1 he with he | he
 ·exact hL e (J5 (J5 he))
 ·rw [List.mem_singleton.1 he]; exact hg
theorem f87 {L : List G4} (hL : ∀ e ∈ L, Good e) {a d : G4} (ha : a ∈ L) (hd : d ∈ L) (cc : Bool)
  {c : List G4} (hc : c ∈ N5 L a d cc) : ∀ e ∈ c, Good e := by
 unfold N5 at hc
 rw [a7] at hc
 cases hb : Y7 (L.map Prod.fst) (O3 cc a.1 d.1)
 ·rw [hb] at hc
  exact k76 hL (U35 cc (hL a ha) (hL d hd)) hc
 ·rw [hb] at hc
  simp at hc
theorem E65 {L : List G4} (hL : ∀ e ∈ L, Good e) {c : List G4} (hc : c ∈ q6 L) :
  ∀ e ∈ c, Good e := by
 obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
 have h2 := i9 L p hp
 rcases List.mem_append.1 hc with hc | hc
 ·exact f87 hL h2.1 h2.2 false hc
 ·exact f87 hL h2.1 h2.2 true hc
theorem c63 {L : List G4} (hL : ∀ e ∈ L, Good e) {b t : Nat} {k : List G4 × Nat × Nat}
    (hk : k ∈ Y6 L b t) : ∀ e ∈ k.1, Good e := by
  unfold Y6 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      exact v54 hL hc
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      exact E65 hL hc
theorem f72 {S : List Nat} {g : Nat} (h : Y7 S g = false) : g ∉ S := by
 intro hg
 have : S.any (fun v => v == g) = true := List.any_eq_true.2 ⟨g, hg, beq_self_eq_true g⟩
 simp only [Y7, this, Bool.true_or] at h
 exact Bool.noConfusion h
theorem V2 : ∀ (l : List Nat) (g : Nat), l.Nodup → g ∉ l → (l ++ [g]).Nodup
  | [], g, _, _ => List.nodup_singleton g
  | x :: l, g, h, hg => by
    rw [List.cons_append]
    have h' := List.nodup_cons.1 h
    refine List.nodup_cons.2 ⟨?_, V2 l g h'.2 (fun hm => hg (List.mem_cons_of_mem _ hm))⟩
    intro hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h'.1 hx
    · exact hg (by rw [← List.mem_singleton.1 hx]; exact List.mem_cons_self ..)
theorem s8 (k : Bool) (w : Nat) (S : List Nat) : (G1 k w S).Sublist S := by
 cases k
 ·exact List.filter_sublist ..
 ·exact List.Sublist.refl _
theorem L41 {L : List G4} (hL : (L.map Prod.fst).Nodup) {b t : Nat} {k : List G4 × Nat × Nat}
    (hk : k ∈ Y6 L b t) : (k.1.map Prod.fst).Nodup := by
  unfold Y6 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
      unfold J4 at hc
      rw [a7] at hc
      cases hb : Y7 (L.map Prod.fst) (a.1 ^^^ x4)
      · rw [hb] at hc
        simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hc
        have hg := f72 hb
        rcases hc with rfl | rfl
        · show ((R2 false a.1 L ++ [I7 a]).map Prod.fst).Nodup
          rw [List.map_append, i0]
          exact V2 _ _ (hL.sublist (s8 _ _ _)) (fun h => hg ((s8 _ _ _).subset h))
        · show ((L ++ [I7 a]).map Prod.fst).Nodup
          rw [List.map_append]
          exact V2 _ _ hL hg
      · rw [hb] at hc
        simp at hc
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      obtain ⟨p, -, hc⟩ := List.mem_flatMap.1 hc
      have key : ∀ cc, c ∈ N5 L p.1 p.2 cc → (c.map Prod.fst).Nodup := by
        intro cc hc
        unfold N5 at hc
        rw [a7] at hc
        cases hb : Y7 (L.map Prod.fst) (O3 cc p.1.1 p.2.1)
        · rw [hb] at hc
          have hg := f72 hb
          obtain ⟨G5, -, hc⟩ := List.mem_flatMap.1 hc
          obtain ⟨H6, -, rfl⟩ := List.mem_map.1 hc
          rw [List.map_append, i0, i0]
          have hs := (s8 G5 p.2.1 _).trans (s8 H6 p.1.1 (L.map Prod.fst))
          refine V2 _ (T2 cc p.1 p.2).1 (hL.sublist hs) ?_
          rw [R3]
          exact fun h => hg (hs.subset h)
        · rw [hb] at hc
          simp at hc
      rcases List.mem_append.1 hc with hc | hc
      · exact key false hc
      · exact key true hc
def G6 : List G4 → Nat
 | [] => 0
 | e :: l => Nat.lor e.2.2.2.2 (G6 l)
theorem t88 (i : Nat) : ∀ (l : List G4) (u : G4), u ∈ l → u.2.2.2.2.testBit i = true → (G6 l).testBit i = true
  | [], _, hu, _ => by simp at hu
  | v :: l, u, hu, h => by
    rw [G6, M8]
    rcases List.mem_cons.1 hu with rfl | hu
    · rw [h, Bool.true_or]
    · rw [t88 i l u hu h, Bool.or_true]
theorem b1 {T : Nat} {TD : G4} {L : List G4} (ok : Nat → Prop) (b t : Nat) (I9 : TD.1 = T) (A1 : Good TD)
  (hL : ∀ e ∈ L, Good e) (h : M0 TD (G6 L) = true) : ¬ R1 L9 ok T (L.map Prod.fst).toFinset b t := by
 intro L4
 have Y9 := (m5 L9 (M7 T) ok T (fun _ => rfl) L4).1
 unfold M0 at h
 rw [Bool.not_eq_true'] at h
 obtain ⟨i, h1, h2⟩ := r5 h
 obtain ⟨d7, W0⟩ := (f5 A1 i).1 h1
 rw [I9] at W0
 obtain ⟨w, hw, u6⟩ := Y9 ⟨i / 64, by omega⟩ ⟨i % 64, by omega⟩ W0
 obtain ⟨e, he, rfl⟩ := x9 hw
 have C3 : e.2.2.2.2.testBit i = true := (f5 (hL e he) i).2 ⟨d7, u6⟩
 rw [t88 i L e he C3] at h2
 exact Bool.noConfusion h2
def W79 (TD : G4) (D : List G8) (L : List G4) (b t c x : Nat) : Bool :=
 match c with
 | 0 => M0 TD (G6 L)
 | 1 => b9 L b
 | 2 => b4 TD L t
 | 3 => o5 TD L t
 | 4 => F0 TD L b false x
 | 5 => F0 TD L b true x
 | _ => b6 D x (L.map Prod.fst, b, t)
def h8 (TD : G4) (D : List G8) (L : List G4) (b t H : Nat) : Bool := W79 TD D L b t (H % 8) (H / 8 % 65536)
theorem P71 {T : Nat} {TD : G4} {D : List G8} {L : List G4} {b t H : Nat} (I9 : TD.1 = T)
    (A1 : Good TD) (hL : ∀ e ∈ L, Good e) (R0 : (L.map Prod.fst).Nodup)
    (hD : ∀ e ∈ D, e = (X6 (L.map Prod.fst), b, t) → ¬ B7 T e.1 e.2.1 e.2.2)
    (h : h8 TD D L b t H = true) : ¬ B7 T (L.map Prod.fst) b t := by
  unfold h8 at h
  generalize H % 8 = c at h
  generalize H / 8 % 65536 = x at h
  match c, h with
  | 0, h => exact b1 F1 b t I9 A1 hL h
  | 1, h => exact w5 F1 b t R0 h
  | 2, h => exact K0 F1 b t I9 A1 hL h
  | 3, h => exact O74 F1 b t I9 A1 hL h
  | 4, h => exact S8 F1 t I9 A1 hL R0 h
  | 5, h => exact S8 F1 t I9 A1 hL R0 h
  | n + 6, h =>
    change b6 D x (L.map Prod.fst, b, t) = true at h
    intro L4
    unfold b6 at h
    cases he : nth D x with
    | none => rw [he] at h; cases h
    | some e =>
      rw [he] at h
      have e1 := of_decide_eq_true h
      apply hD e (nth_mem D _ e he) e1
      rw [e1]
      show R1 L9 F1 T (X6 (L.map Prod.fst)).toFinset b t
      rw [M35]
      exact L4
def n54 (H : Nat) : Nat := cond (Nat.blt (H % 8) 4) (H / 8) (H / 524288)
def U7 (TD : G4) (D : List G8) : List (List G4 × Nat × Nat) → Nat → Bool
 | [], _ => true
 | k :: Q8, H => h8 TD D k.1 k.2.1 k.2.2 H && U7 TD D Q8 (n54 H)
theorem m7 (TD : G4) (D : List G8) : ∀ (Q8 : List (List G4 × Nat × Nat)) (H : Nat), U7 TD D Q8 H = true →
    ∀ k ∈ Q8, ∃ H', h8 TD D k.1 k.2.1 k.2.2 H' = true
  | [], _, _, k, hk => by simp at hk
  | k0 :: Q8, H, h, k, hk => by
    simp only [U7, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hk with rfl | hk
    · exact ⟨_, h.1⟩
    · exact m7 TD D Q8 _ h.2 k hk
theorem d4 : ∀ S : List Nat, (S.map mkD).map Prod.fst = S
 | [] => rfl
 | a :: l => congrArg (List.cons a) (d4 l)
def V0 : List G4 → List (List G4)
 | [] => [[]]
 | a :: l => V0 l ++ (V0 l).map (fun s => a :: s)
theorem D11 : ∀ L : List G4, (V0 L).map (List.map Prod.fst) = P5 (L.map Prod.fst)
  | [] => rfl
  | a :: l => by
    rw [List.map_cons]
    unfold V0 P5
    rw [← D11 l, List.map_append, List.map_map, List.map_map]
    rfl
theorem f4 : ∀ (L R : List G4), R ∈ V0 L → ∀ e ∈ R, e ∈ L
  | [], R, h, e, he => by
    simp only [V0, List.mem_singleton] at h
    subst h; simp at he
  | a :: l, R, h, e, he => by
    rcases List.mem_append.1 h with h | h
    · exact List.mem_cons_of_mem _ (f4 l R h e he)
    · obtain ⟨q5, e6, rfl⟩ := List.mem_map.1 h
      rcases List.mem_cons.1 he with rfl | he
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (f4 l q5 e6 e he)
def y1 : List G4 := S6.map mkD
def f6 (B : Nat) : List (List G4 × Nat × Nat) :=
 (V0 y1).flatMap (fun R => (List.range (B + 1)).map (fun t => (R, B - t, t)))
theorem y35 (B : Nat) : (f6 B).map (fun k => (k.1.map Prod.fst, k.2)) = Y3 B := by
 unfold f6 Y3
 rw [Z6 _ _ (List.map Prod.fst) (fun R => (List.range (B + 1)).map (fun t => (R, B - t, t)))
  (fun R => by rw [List.map_map]; rfl), D11, y1, d4]
theorem h62 {B : Nat} {k : List G4 × Nat × Nat} (hk : k ∈ f6 B) : ∀ e ∈ k.1, Good e := by
 obtain ⟨R, b7, hk⟩ := List.mem_flatMap.1 hk
 obtain ⟨t, -, rfl⟩ := List.mem_map.1 hk
 intro e he
 obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (f4 _ R b7 e he)
 exact O8 (r4 w hw)
theorem d6 : ∀ (L R : List G4), R ∈ V0 L → R.Sublist L
  | [], R, h => by
    simp only [V0, List.mem_singleton] at h
    subst h; exact List.Sublist.slnil
  | a :: l, R, h => by
    rcases List.mem_append.1 h with h | h
    · exact (d6 l R h).cons a
    · obtain ⟨q5, e6, rfl⟩ := List.mem_map.1 h
      exact (d6 l q5 e6).cons_cons a
theorem S38 : S6.Nodup := by decide +kernel
theorem o54 {B : Nat} {k : List G4 × Nat × Nat} (hk : k ∈ f6 B) : (k.1.map Prod.fst).Nodup := by
 obtain ⟨R, b7, hk⟩ := List.mem_flatMap.1 hk
 obtain ⟨t, -, rfl⟩ := List.mem_map.1 hk
 have := (d6 _ R b7).map Prod.fst
 rw [y1, d4] at this
 exact S38.sublist this
end n7
namespace b0
open E3 w1 L3 n7
def D5 (W1 f7 : Nat) (e : G4) : Nat := Nat.land W1 (Nat.xor e.2.2.2.2 (Nat.land e.2.2.2.2 f7))
def D6 (n b' o69 A26 e75 : Nat) : Bool := Nat.blt (b' + 1) (n + 1 - o69) || !(Nat.beq (Nat.land A26 e75) A26)
def z7 (L : List G4) (n b' R6 sd : Nat) (a d g : G4) : List (List G4 × Bool) :=
  [false, true].flatMap (fun G5 => [false, true].map (fun H6 =>
    (R2 G5 d.1 (R2 H6 a.1 L) ++ [g],
      D6 n b' (X5 (!H6) + X5 (!G5)) (Nat.lor (cond H6 0 R6) (cond G5 0 sd)) g.2.2.2.2)))
def N2 (L : List G4) (n b' R6 sd : Nat) (a d : G4) (c : Bool) : List (List G4 × Bool) :=
 cond (Z8 (L.map Prod.fst) (O3 c a.1 d.1)) [] (z7 L n b' R6 sd a d (T2 c a d))
def k2 (L : List G4) (n b' R6 sd : Nat) (a d : G4) : List (List G4 × Bool) :=
 N2 L n b' R6 sd a d false ++ N2 L n b' R6 sd a d true
def E4 (L : List G4) (n b' W1 f7 : Nat) : List (List G4 × Bool) :=
 (a5 L).flatMap (fun p => k2 L n b' (D5 W1 f7 p.1) (D5 W1 f7 p.2) p.1 p.2)
def B3 (t' k7 p3 : Nat) (z : G4) : Bool :=
 Nat.beq t' 0 && !(Nat.beq (Nat.land k7 (Nat.lor p3 (Nat.land z.2.1 z.2.2.2.2))) k7)
def g8 (L : List G4) (n b t' k7 p3 : Nat) (a : G4) : List (List G4 × Bool) :=
  cond (Z8 (L.map Prod.fst) (a.1 ^^^ x4)) []
    [(R2 false a.1 L ++ [I7 a], Nat.blt (b + 1) n || B3 t' k7 p3 (I7 a)),
     (L ++ [I7 a], Nat.blt (b + 1) (n + 1) || B3 t' k7 p3 (I7 a))]
def T0 (L : List G4) (n b t' k7 p3 : Nat) : List (List G4 × Bool) := L.flatMap (g8 L n b t' k7 p3)
def Z5 (L : List G4) (n b t W1 f7 k7 p3 : Nat) : List (List G4 × Nat × Nat × Bool) :=
  (match t with
    | 0 => []
    | t' + 1 => (T0 L n b t' k7 p3).map (fun c => (c.1, b, t', c.2))) ++
  (match b with
    | 0 => []
    | b' + 1 => (E4 L n b' W1 f7).map (fun c => (c.1, b', t, c.2)))
theorem O7 {α β γ : Type} (F : α → List β) (G : β → γ) (F' : α → List γ)
    (h : ∀ a, (F a).map G = F' a) : ∀ l : List α, (l.flatMap F).map G = l.flatMap F'
  | [] => rfl
  | a :: l => by
    simp only [List.flatMap_cons, List.map_append, h, O7 F G F' h l]
theorem K27 (L : List G4) (n b' R6 sd : Nat) (a d g : G4) :
  (z7 L n b' R6 sd a d g).map Prod.fst = A6 L a d g := rfl
theorem O89 (L : List G4) (n b' R6 sd : Nat) (a d : G4) (c : Bool) :
  (N2 L n b' R6 sd a d c).map Prod.fst = N5 L a d c := by
 unfold N2 N5
 cases Z8 (L.map Prod.fst) (O3 c a.1 d.1)
 ·exact K27 L n b' R6 sd a d _
 ·rfl
theorem Q70 (L : List G4) (n b' W1 f7 : Nat) : (E4 L n b' W1 f7).map Prod.fst = q6 L := by
 unfold E4 q6
 exact O7 _ _ _ (fun p => by rw [k2, List.map_append, O89, O89]) _
theorem b18 (L : List G4) (n b t' k7 p3 : Nat) (a : G4) :
  (g8 L n b t' k7 p3 a).map Prod.fst = J4 L a := by
 unfold g8 J4
 cases Z8 (L.map Prod.fst) (a.1 ^^^ x4) <;> rfl
theorem b33 (L : List G4) (n b t' k7 p3 : Nat) : (T0 L n b t' k7 p3).map Prod.fst = G7 L :=
 O7 _ _ _ (b18 L n b t' k7 p3) L
theorem a60 (L : List G4) (n b t W1 f7 k7 p3 : Nat) :
    (Z5 L n b t W1 f7 k7 p3).map (fun k => (k.1, k.2.1, k.2.2.1)) = Y6 L b t := by
  unfold Z5 Y6
  rw [List.map_append]
  congr 1
  · cases t with
    | zero => rfl
    | succ t' =>
      show List.map _ (List.map (fun c => (c.1, b, t', c.2)) (T0 L n b t' k7 p3)) =
        List.map (fun c => (c, b, t')) (G7 L)
      rw [← b33 L n b t' k7 p3, List.map_map, List.map_map]
      rfl
  · cases b with
    | zero => rfl
    | succ b' =>
      show List.map _ (List.map (fun c => (c.1, b', t, c.2)) (E4 L n b' W1 f7)) =
        List.map (fun c => (c, b', t)) (q6 L)
      rw [← Q70 L n b' W1 f7, List.map_map, List.map_map]
      rfl
theorem R63 (w : Nat) : ∀ L : List G4, (L.map Prod.fst).Nodup →
    L.length ≤ (L.filter (fun e => !(Nat.beq e.1 w))).length + 1
  | [], _ => by simp
  | e :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    have N3 := R63 w l h.2
    rw [List.filter_cons]
    by_cases hw : e.1 = w
    · have x8 : ∀ x ∈ l, (!(Nat.beq x.1 w)) = true := by
        intro x hx
        rw [y7]
        simp only [bne_iff_ne, ne_eq]
        intro I4
        exact h.1 (by rw [hw, ← I4]; exact List.mem_map.2 ⟨x, hx, rfl⟩)
      have hb : ¬ ((!(Nat.beq e.1 w)) = true) := by rw [y7, hw]; simp
      rw [if_neg hb, List.filter_eq_self.2 x8, List.length_cons]
    · have hb : (!(Nat.beq e.1 w)) = true := by rw [y7]; simpa using hw
      rw [if_pos hb, List.length_cons, List.length_cons]
      omega
theorem w8 (k : Bool) (w : Nat) (L : List G4) (h : (L.map Prod.fst).Nodup) :
  L.length ≤ (R2 k w L).length + X5 (!k) := by
 cases k
 ·exact R63 w L h
 ·simp [R2, X5]
theorem a34 (k : Bool) (w : Nat) (L : List G4) (h : (L.map Prod.fst).Nodup) : ((R2 k w L).map Prod.fst).Nodup := by
 rw [i0]
 exact h.sublist (s8 _ _ _)
theorem U18 {w : Nat} {L : List G4} {e : G4} (h : e ∈ R2 false w L) : e ∈ L ∧ e.1 ≠ w := by
 have h' := List.mem_filter.1 h
 refine ⟨h'.1, ?_⟩
 have h2 := h'.2
 rw [y7] at h2
 simpa using h2
theorem K15 (i : Nat) : ∀ l : List G4, (G6 l).testBit i = true → ∃ u ∈ l, u.2.2.2.2.testBit i = true
  | [], h => by simp [G6] at h
  | v :: l, h => by
    rw [G6, M8] at h
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact ⟨v, List.mem_cons_self .., h⟩
    · obtain ⟨u, hu, h2⟩ := K15 i l h
      exact ⟨u, List.mem_cons_of_mem _ hu, h2⟩
theorem v89 {TD : G4} {L u0 : List G4} {a g : G4} {i : Nat} (R0 : (L.map Prod.fst).Nodup) (ha : a ∈ L)
  (hs : (D5 TD.2.2.2.2 (acc L 0 0).2 a).testBit i = true) (hg : g.2.2.2.2.testBit i = false)
  (k9 : ∀ e ∈ u0, e = g ∨ (e ∈ L ∧ e.1 ≠ a.1)) : M0 TD (G6 u0) = true := by
 unfold D5 at hs
 rw [Y2, t5, Y2] at hs
 have I9 : TD.2.2.2.2.testBit i = true := by
  revert hs; cases TD.2.2.2.2.testBit i <;> simp
 have g4 : a.2.2.2.2.testBit i = true := by
  revert hs; cases a.2.2.2.2.testBit i <;> simp
 have hC : (acc L 0 0).2.testBit i = false := by
  revert hs; rw [g4]; cases (acc L 0 0).2.testBit i <;> simp
 have D9 : (G6 u0).testBit i = false := by
  cases F3 : (G6 u0).testBit i
  ·rfl
  ·obtain ⟨u, hu, L6⟩ := K15 i u0 F3
   rcases k9 u hu with rfl | ⟨K3, u6⟩
   ·rw [hg] at L6; exact absurd L6 Bool.noConfusion
   ·have X90 : u ≠ a := fun h => u6 (by rw [h])
    rw [M5 i L 0 0 u a K3 ha X90 L6 g4] at hC
    exact absurd hC Bool.noConfusion
 unfold M0
 cases hb : Nat.beq (Nat.land TD.2.2.2.2 (G6 u0)) TD.2.2.2.2
 ·rfl
 ·have he := Nat.eq_of_beq_eq_true hb
  have C3 : (Nat.land TD.2.2.2.2 (G6 u0)).testBit i = TD.2.2.2.2.testBit i := by rw [he]
  rw [Y2, I9, D9] at C3
  exact absurd C3 (by decide)
theorem p74 {TD : G4} {L : List G4} {a d g : G4} {b' : Nat} (R0 : (L.map Prod.fst).Nodup)
  (ha : a ∈ L) (hd : d ∈ L) {c : List G4 × Bool}
  (hc : c ∈ z7 L L.length b' (D5 TD.2.2.2.2 (acc L 0 0).2 a) (D5 TD.2.2.2.2 (acc L 0 0).2 d) a d g)
  (hf : c.2 = true) : b9 c.1 b' = true ∨ M0 TD (G6 c.1) = true := by
 obtain ⟨G5, -, hc⟩ := List.mem_flatMap.1 hc
 obtain ⟨H6, -, rfl⟩ := List.mem_map.1 hc
 simp only [D6, Bool.or_eq_true] at hf
 rcases hf with hf | hf
 ·left
  show Nat.blt (b' + 1) (R2 G5 d.1 (R2 H6 a.1 L) ++ [g]).length = true
  rw [Nat.blt_eq] at hf ⊢
  have h1 := w8 H6 a.1 L R0
  have h2 := w8 G5 d.1 (R2 H6 a.1 L) (a34 H6 a.1 L R0)
  rw [List.length_append, List.length_singleton]
  omega
 ·right
  rw [Bool.not_eq_true'] at hf
  obtain ⟨i, h1, h2⟩ := r5 hf
  rw [M8] at h1
  rcases Bool.or_eq_true_iff.1 h1 with h1 | h1
  ·cases H6
   ·refine v89 R0 ha h1 h2 ?_
    intro e he
    rcases List.mem_append.1 he with he | he
    ·exact Or.inr (U18 (J5 he))
    ·exact Or.inl (List.mem_singleton.1 he)
   ·simp at h1
  ·cases G5
   ·refine v89 R0 hd h1 h2 ?_
    intro e he
    rcases List.mem_append.1 he with he | he
    ·have := U18 he
     exact Or.inr ⟨J5 this.1, this.2⟩
    ·exact Or.inl (List.mem_singleton.1 he)
   ·simp at h1
theorem p99 {TD : G4} {L : List G4} {b' : Nat} (R0 : (L.map Prod.fst).Nodup) {c : List G4 × Bool}
  (hc : c ∈ E4 L L.length b' TD.2.2.2.2 (acc L 0 0).2) (hf : c.2 = true) :
  b9 c.1 b' = true ∨ M0 TD (G6 c.1) = true := by
 obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
 have h2 := i9 L p hp
 have key : ∀ cc, c ∈ N2 L L.length b' (D5 TD.2.2.2.2 (acc L 0 0).2 p.1) (D5 TD.2.2.2.2 (acc L 0 0).2 p.2)
   p.1 p.2 cc → b9 c.1 b' = true ∨ M0 TD (G6 c.1) = true := by
  intro cc hc
  unfold N2 at hc
  cases hb : Z8 (L.map Prod.fst) (O3 cc p.1.1 p.2.1)
  ·rw [hb] at hc
   exact p74 R0 h2.1 h2.2 hc hf
  ·rw [hb] at hc
   simp at hc
 rcases List.mem_append.1 hc with hc | hc
 ·exact key false hc
 ·exact key true hc
theorem D65 (i : Nat) : ∀ (l : List G4) (a : Nat), (nl l a).testBit i = true →
    a.testBit i = true ∨ ∃ u ∈ l, (Nat.land u.2.1 u.2.2.2.2).testBit i = true
  | [], _, h => Or.inl h
  | v :: l, a, h => by
    rcases D65 i l _ h with h | ⟨u, hu, h⟩
    · rw [M8] at h
      rcases Bool.or_eq_true_iff.1 h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨v, List.mem_cons_self .., h⟩
    · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, h⟩
theorem h26 {TD : G4} {L u0 : List G4} {z : G4} {t' : Nat}
  (k9 : ∀ e ∈ u0, e ∈ L ∨ e = z)
  (h : B3 t' (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0) z = true) : b4 TD u0 t' = true := by
 unfold B3 at h
 rw [Bool.and_eq_true, Bool.not_eq_true'] at h
 obtain ⟨P1, h⟩ := h
 obtain ⟨i, h1, h2⟩ := r5 h
 rw [M8, Bool.or_eq_false_iff] at h2
 have D9 : (nl u0 0).testBit i = false := by
  cases F3 : (nl u0 0).testBit i
  ·rfl
  ·rcases D65 i u0 0 F3 with a8 | ⟨u, hu, L6⟩
   ·simp at a8
   ·rcases k9 u hu with K3 | rfl
    ·rw [j3 i L 0 u K3 L6] at h2
     exact absurd h2.1 Bool.noConfusion
    ·rw [L6] at h2
     exact absurd h2.2 Bool.noConfusion
 unfold b4 D0
 rw [P1, Bool.true_and]
 cases hb : Nat.beq (Nat.land (Nat.land TD.2.1 TD.2.2.2.2) (nl u0 0)) (Nat.land TD.2.1 TD.2.2.2.2)
 ·rfl
 ·have he := Nat.eq_of_beq_eq_true hb
  have C3 : (Nat.land (Nat.land TD.2.1 TD.2.2.2.2) (nl u0 0)).testBit i =
    (Nat.land TD.2.1 TD.2.2.2.2).testBit i := by rw [he]
  rw [Y2 (Nat.land TD.2.1 TD.2.2.2.2), h1, D9] at C3
  exact absurd C3 (by decide)
theorem d53 {TD : G4} {L : List G4} {b t' : Nat} (R0 : (L.map Prod.fst).Nodup) {c : List G4 × Bool}
  (hc : c ∈ T0 L L.length b t' (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0)) (hf : c.2 = true) :
  b9 c.1 b = true ∨ b4 TD c.1 t' = true := by
 obtain ⟨a, -, hc⟩ := List.mem_flatMap.1 hc
 unfold g8 at hc
 cases hb : Z8 (L.map Prod.fst) (a.1 ^^^ x4)
 ·rw [hb] at hc
  simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl
  ·change (Nat.blt (b + 1) L.length || B3 t' _ (nl L 0) (I7 a)) = true at hf
   rw [Bool.or_eq_true] at hf
   rcases hf with hf | hf
   ·left
    show Nat.blt (b + 1) (R2 false a.1 L ++ [I7 a]).length = true
    rw [Nat.blt_eq] at hf ⊢
    have h1 := w8 false a.1 L R0
    simp only [X5, Bool.not_false] at h1
    rw [List.length_append, List.length_singleton]
    omega
   ·right
    refine h26 ?_ hf
    intro e he
    rcases List.mem_append.1 he with he | he
    ·exact Or.inl (J5 he)
    ·exact Or.inr (List.mem_singleton.1 he)
  ·change (Nat.blt (b + 1) (L.length + 1) || B3 t' _ (nl L 0) (I7 a)) = true at hf
   rw [Bool.or_eq_true] at hf
   rcases hf with hf | hf
   ·left
    show Nat.blt (b + 1) (L ++ [I7 a]).length = true
    rw [List.length_append, List.length_singleton]
    exact hf
   ·right
    refine h26 ?_ hf
    intro e he
    rcases List.mem_append.1 he with he | he
    ·exact Or.inl he
    ·exact Or.inr (List.mem_singleton.1 he)
 ·rw [hb] at hc
  simp at hc
theorem z68 {TD : G4} {L : List G4} {b t : Nat} (R0 : (L.map Prod.fst).Nodup)
    {k : List G4 × Nat × Nat × Bool}
    (hk : k ∈ Z5 L L.length b t TD.2.2.2.2 (acc L 0 0).2 (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0))
    (hf : k.2.2.2 = true) :
    b9 k.1 k.2.1 = true ∨ M0 TD (G6 k.1) = true ∨ b4 TD k.1 k.2.2.1 = true := by
  unfold Z5 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      rcases d53 R0 hc hf with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      rcases p99 R0 hc hf with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
def w9 {α : Type} : List α → Nat → Option α
 | [], _ => none
 | e :: _, 0 => some e
 | _ :: l, n + 1 => w9 l n
theorem o6 {α : Type} : ∀ (l : List α) (n : Nat) (e : α), w9 l n = some e → e ∈ l
  | [], _, _, h => by simp [w9] at h
  | x :: l, 0, e, h => by
      simp only [w9, Option.some.injEq] at h
      subst h; exact List.mem_cons_self ..
  | x :: l, n + 1, e, h => List.mem_cons_of_mem _ (o6 l n e h)
def u5 (V6 : List (List (List G8))) (x : Nat) : Option G8 :=
  match w9 V6 (x / 128) with
  | some D2 =>
    match w9 D2 (x / 8 % 16) with
    | some A8 => w9 A8 (x % 8)
    | none => none
  | none => none
theorem r61 (V6 : List (List (List G8))) (x : Nat) (e : G8) (h : u5 V6 x = some e) :
  ∃ D2 ∈ V6, ∃ A8 ∈ D2, e ∈ A8 := by
 unfold u5 at h
 split at h
 ·rename_i D2 h2
  split at h
  ·rename_i A8 h1
   exact ⟨D2, o6 _ _ _ h2, A8, o6 _ _ _ h1, o6 _ _ _ h⟩
  ·cases h
 ·cases h
def g2 : List Nat → List Nat → Bool
 | [], [] => true
 | a :: l, b :: m => Nat.beq a b && g2 l m
 | _, _ => false
theorem d68 : ∀ (l m : List Nat), g2 l m = true → l = m
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [g2] at h
  | _ :: _, [], h => by simp [g2] at h
  | a :: l, b :: m, h => by
    simp only [g2, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, d68 l m h.2]
def B2 (e k : G8) : Bool := g2 e.1 k.1 && Nat.beq e.2.1 k.2.1 && Nat.beq e.2.2 k.2.2
theorem a54 {e k : G8} (h : B2 e k = true) : e = k := by
 obtain ⟨S, b, t⟩ := e
 obtain ⟨S', b', t'⟩ := k
 simp only [B2, Bool.and_eq_true] at h
 rw [d68 _ _ h.1.1, Nat.eq_of_beq_eq_true h.1.2, Nat.eq_of_beq_eq_true h.2]
def W4 (V6 : List (List (List G8))) (i : Nat) (k : G8) : Bool :=
 match u5 V6 i with
 | some e => B2 e (X6 k.1, k.2.1, k.2.2)
 | none => false
def o4 (TD : G4) (V6 : List (List (List G8))) (L : List G4) (b t c x : Nat) : Bool :=
 match c with
 | 0 => M0 TD (G6 L)
 | 1 => b9 L b
 | 2 => b4 TD L t
 | 3 => o5 TD L t
 | 4 => F0 TD L b false x
 | 5 => F0 TD L b true x
 | _ => W4 V6 x (L.map Prod.fst, b, t)
def J6 {α : Type} (X : List (List (List α))) : List α := (X.map List.flatten).flatten
def n8 (X : List (List (List (G8 × Nat)))) : List (List (List G8)) := X.map (List.map (List.map Prod.fst))
theorem G35 {α : Type} {X : List (List (List α))} {e : α} : e ∈ J6 X ↔ ∃ f7 ∈ X, ∃ M6 ∈ f7, e ∈ M6 := by
 unfold J6
 rw [List.mem_flatten]
 constructor
 ·rintro ⟨l, N4, he⟩
  obtain ⟨f7, o8, rfl⟩ := List.mem_map.1 N4
  obtain ⟨M6, G0, F31⟩ := List.mem_flatten.1 he
  exact ⟨f7, o8, M6, G0, F31⟩
 ·rintro ⟨f7, o8, M6, G0, he⟩
  exact ⟨f7.flatten, List.mem_map.2 ⟨f7, o8, rfl⟩, List.mem_flatten.2 ⟨M6, G0, he⟩⟩
theorem u14 {X : List (List (List (G8 × Nat)))} {e : G8} (h : ∃ D2 ∈ n8 X, ∃ A8 ∈ D2, e ∈ A8) :
  e ∈ (J6 X).map Prod.fst := by
 obtain ⟨D2, p18, A8, o56, he⟩ := h
 obtain ⟨f7, o8, rfl⟩ := List.mem_map.1 p18
 obtain ⟨M6, G0, rfl⟩ := List.mem_map.1 o56
 obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
 exact List.mem_map.2 ⟨p, G35.2 ⟨f7, o8, M6, G0, hp⟩, rfl⟩
theorem y37 {α : Type} (p : α → Bool) (X : List (List (List α)))
  (h : X.all (fun f7 => f7.all (fun M6 => M6.all p)) = true) : (J6 X).all p = true := by
 rw [List.all_eq_true] at h ⊢
 intro e he
 obtain ⟨f7, o8, M6, G0, he⟩ := G35.1 he
 have h2 := List.all_eq_true.1 (h f7 o8) M6 G0
 exact List.all_eq_true.1 h2 e he
def h46 (W : List (List (List Nat))) (i : Nat) : Nat :=
  match w9 W (i / 64) with
  | some a =>
    match w9 a (i / 8 % 8) with
    | some b => (w9 b (i % 8)).getD 0
    | none => 0
  | none => 0
def z0 (W : List (List (List Nat))) (w : Nat) : Nat → Nat → List Nat
 | 0, _ => []
 | n + 1, v => h46 W (v % 2 ^ w) :: z0 W w n (v / 2 ^ w)
def a65 (W : List (List (List Nat))) (w : Nat) (l : List Nat) : List (G8 × Nat) :=
 l.map (fun e => ((z0 W w (e % 16) (e / 4096), e / 16 % 16, e / 256 % 16), e / 2 ^ (12 + w * (e % 16))))
theorem y67 {T : Nat} {TD : G4} {V6 : List (List (List G8))} {L : List G4} {b t c x : Nat} (I9 : TD.1 = T)
    (A1 : Good TD) (hL : ∀ e ∈ L, Good e) (R0 : (L.map Prod.fst).Nodup)
    (hD : ∀ e, (∃ D2 ∈ V6, ∃ A8 ∈ D2, e ∈ A8) → e = (X6 (L.map Prod.fst), b, t) → ¬ B7 T e.1 e.2.1 e.2.2)
    (h : o4 TD V6 L b t c x = true) : ¬ B7 T (L.map Prod.fst) b t := by
  match c, h with
  | 0, h => exact b1 F1 b t I9 A1 hL h
  | 1, h => exact w5 F1 b t R0 h
  | 2, h => exact K0 F1 b t I9 A1 hL h
  | 3, h => exact O74 F1 b t I9 A1 hL h
  | 4, h => exact S8 F1 t I9 A1 hL R0 h
  | 5, h => exact S8 F1 t I9 A1 hL R0 h
  | n + 6, h =>
    change W4 V6 x (L.map Prod.fst, b, t) = true at h
    intro L4
    unfold W4 at h
    cases he : u5 V6 x with
    | none => rw [he] at h; cases h
    | some e =>
      rw [he] at h
      have e1 := a54 h
      apply hD e (r61 V6 _ e he) e1
      rw [e1]
      show R1 L9 F1 T (X6 (L.map Prod.fst)).toFinset b t
      rw [M35]
      exact L4
def d33 (l3 n H : Nat) : Nat :=
 cond (Nat.blt (H % 8) 4) (H / 8) (cond (Nat.blt (H % 8) 6) (H / 2 ^ (3 + n)) (H / 2 ^ (3 + l3)))
end b0
namespace v9
open E3 w1 L3 n7 b0
def i7 (W : List (List (List Nat))) (w : Nat) : Nat → Nat → List (G8 × Nat)
  | 0, _ => []
  | k + 1, v =>
    (fun e : Nat => ((z0 W w (e % 16) (e / 4096), e / 16 % 16, e / 256 % 16), e / 2 ^ (12 + w * (e % 16))))
      (v / 2 ^ 16 % 2 ^ (v % 2 ^ 16)) :: i7 W w k (v / 2 ^ (16 + v % 2 ^ 16))
def B4 (o : Option Nat) (f : Nat → Option Nat) : Option Nat :=
 match o with
 | none => none
 | some h => f h
theorem q7 {o : Option Nat} {f : Nat → Option Nat} {r : Nat} (h : B4 o f = some r) :
  ∃ x, o = some x ∧ f x = some r := by
 cases o with
 | none => cases h
 | some x => exact ⟨x, rfl, h⟩
def P3 (TD : G4) (V6 : List (List (List G8))) (l3 m : Nat) (L : List G4) (b t H : Nat) : Bool :=
 o4 TD V6 L b t (H % 8) (cond (Nat.blt (H % 8) 6) (H / 8 % 2 ^ m) (H / 8 % 2 ^ l3))
def g5 (TD : G4) (V6 : List (List (List G8))) (l3 : Nat) (S : List Nat) (g : Nat) (L : List G4) (m b t : Nat)
    (f : Bool) (H : Nat) : Option Nat :=
  cond f (some H) (cond (Z8 S g) (some H) (cond (P3 TD V6 l3 m L b t H) (some (d33 l3 m H)) none))
theorem I30 {TD : G4} {V6 : List (List (List G8))} {l3 : Nat} {S : List Nat} {g : Nat} {L : List G4}
  {m b t : Nat} {f : Bool} {H r : Nat} (h : g5 TD V6 l3 S g L m b t f H = some r) :
  f = true ∨ Z8 S g = true ∨ ∃ c x, o4 TD V6 L b t c x = true := by
 cases f
 ·cases hb : Z8 S g
  ·cases hk : P3 TD V6 l3 m L b t H
   ·unfold g5 at h
    rw [hb, hk] at h
    cases h
   ·exact Or.inr (Or.inr ⟨_, _, hk⟩)
  ·exact Or.inr (Or.inl rfl)
 ·exact Or.inl rfl
theorem i55 {f b : Bool} {P : Prop} (hb : b = false) (e : f = true ∨ b = true ∨ P) : f = true ∨ P := by
 rcases e with e | e | e
 ·exact Or.inl e
 ·rw [hb] at e; cases e
 ·exact Or.inr e
def P4 (L : List G4) (a d g : G4) (H6 G5 : Bool) : List G4 := R2 G5 d.1 (R2 H6 a.1 L) ++ [g]
def q9 (n b' R6 sd : Nat) (g : G4) (H6 G5 : Bool) : Bool :=
 D6 n b' (X5 (!H6) + X5 (!G5)) (Nat.lor (cond H6 0 R6) (cond G5 0 sd)) g.2.2.2.2
def V4 (TD : G4) (V6 : List (List (List G8))) (l3 : Nat) (L : List G4) (n b t' k7 p3 : Nat) :
    List G4 → Nat → Option Nat
  | [], H => some H
  | a :: l, H =>
    B4 (g5 TD V6 l3 (L.map Prod.fst) (a.1 ^^^ x4) (R2 false a.1 L ++ [I7 a]) n b t'
        (Nat.blt (b + 1) n || B3 t' k7 p3 (I7 a)) H) fun H1 =>
    B4 (g5 TD V6 l3 (L.map Prod.fst) (a.1 ^^^ x4) (L ++ [I7 a]) (n + 1) b t'
        (Nat.blt (b + 1) (n + 1) || B3 t' k7 p3 (I7 a)) H1) fun H2 =>
    V4 TD V6 l3 L n b t' k7 p3 l H2
theorem n15 {TD : G4} {V6 : List (List (List G8))} {l3 : Nat} {L : List G4} {n b t' k7 p3 : Nat} :
    ∀ (l : List G4) (H r : Nat), V4 TD V6 l3 L n b t' k7 p3 l H = some r →
    ∀ a ∈ l, ∀ k ∈ g8 L n b t' k7 p3 a, k.2 = true ∨ ∃ cc x, o4 TD V6 k.1 b t' cc x = true
  | [], _, _, _, a, ha, _, _ => by simp at ha
  | a0 :: l, H, r, h, a, ha, k, hk => by
    unfold V4 at h
    obtain ⟨H1, h1, h⟩ := q7 h
    obtain ⟨H2, h2, C3⟩ := q7 h
    rcases List.mem_cons.1 ha with rfl | ha
    · unfold g8 at hk
      cases hb : Z8 (L.map Prod.fst) (a.1 ^^^ x4)
      · rw [hb] at hk
        simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hk
        rcases hk with rfl | rfl
        · exact i55 hb (I30 h1)
        · exact i55 hb (I30 h2)
      · rw [hb] at hk
        simp at hk
    · exact n15 l H2 r C3 a ha k hk
theorem L85 {o : Option Nat} (h : o.isSome = true) : ∃ r, o = some r := by
 cases o with
 | none => cases h
 | some r => exact ⟨r, rfl⟩
def o3 (x k m : Nat) : Nat := Nat.lor (Nat.land x m) (Nat.shiftLeft (Nat.xor x (Nat.land x m)) k)
theorem b58 (x k m p : Nat) : (o3 x k m).testBit p = true ↔
  (x.testBit p = true ∧ m.testBit p = true) ∨ (k ≤ p ∧ x.testBit (p - k) = true ∧ m.testBit (p - k) = false) := by
 unfold o3
 rw [M8, Y2, m0, t5, Y2]
 cases x.testBit p <;> cases m.testBit p <;> cases x.testBit (p - k) <;> cases m.testBit (p - k) <;> simp
def H8 (g w x : Nat) : Prop :=
 ∀ p, x.testBit p = true ↔ (p < 4096 ∧ p % (64 * g) < g ∧ w.testBit (g * (p / (64 * g)) + p % (64 * g)) = true)
theorem g3 {g h w x m : Nat} (hx : H8 g w x) (hm : ∀ p, m.testBit p = true ↔ (p < 4096 ∧ p % (64 * g) < h))
    (J97 : h < g)
    (t34 : ∀ p, p < 4096 → p % (64 * g) < h →
      p % (64 * h) < h ∧ h * (p / (64 * h)) + p % (64 * h) = g * (p / (64 * g)) + p % (64 * g))
    (r47 : ∀ p, p < 4096 → p % (64 * h) < h → ¬ p % (64 * g) < h →
      63 * h ≤ p ∧ (p - 63 * h) % (64 * g) < g ∧ h ≤ (p - 63 * h) % (64 * g) ∧
      g * ((p - 63 * h) / (64 * g)) + (p - 63 * h) % (64 * g) = h * (p / (64 * h)) + p % (64 * h))
    (G99 : ∀ p, 63 * h ≤ p → p - 63 * h < 4096 → (p - 63 * h) % (64 * g) < g → ¬ (p - 63 * h) % (64 * g) < h →
      p < 4096 ∧ p % (64 * h) < h ∧
      g * ((p - 63 * h) / (64 * g)) + (p - 63 * h) % (64 * g) = h * (p / (64 * h)) + p % (64 * h)) :
    H8 h w (o3 x (63 * h) m) := by
  intro p
  have i47 : m.testBit (p - 63 * h) = false ↔ ¬ (p - 63 * h < 4096 ∧ (p - 63 * h) % (64 * g) < h) := by
    rw [← hm]; simp
  rw [b58, hx p, hx (p - 63 * h), hm p, i47]
  constructor
  · rintro (⟨⟨h1, -, C3⟩, -, h5⟩ | ⟨a8, ⟨h1, h2, C3⟩, g9⟩)
    · obtain ⟨e1, e2⟩ := t34 p h1 h5
      exact ⟨h1, e1, by rw [e2]; exact C3⟩
    · have S3 : ¬ (p - 63 * h) % (64 * g) < h := fun s6 => g9 ⟨h1, s6⟩
      obtain ⟨e1, e2, V1⟩ := G99 p a8 h1 h2 S3
      exact ⟨e1, e2, by rw [← V1]; exact C3⟩
  · rintro ⟨h1, h2, C3⟩
    by_cases c : p % (64 * g) < h
    · obtain ⟨-, e2⟩ := t34 p h1 c
      exact Or.inl ⟨⟨h1, by omega, by rw [← e2]; exact C3⟩, h1, c⟩
    · obtain ⟨e1, e2, V1, f0⟩ := r47 p h1 h2 c
      exact Or.inr ⟨e1, ⟨by omega, e2, by rw [f0]; exact C3⟩, fun s6 => absurd s6.2 (by omega)⟩
def p8 (G h : Nat) : Nat → Nat
 | 0 => 0
 | n + 1 => Nat.lor (2 ^ h - 1) (Nat.shiftLeft (p8 G h n) G)
theorem I5 (G h : Nat) (s6 : h ≤ G) : ∀ n p, (p8 G h n).testBit p = true ↔ (p < G * n ∧ p % G < h)
  | 0, p => by simp [p8]
  | n + 1, p => by
    rw [p8, M8, m0, Nat.testBit_two_pow_sub_one, Nat.mul_succ]
    by_cases hp : p < G
    · rw [Nat.mod_eq_of_lt hp]
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
      constructor
      · rintro (h1 | ⟨h1, -⟩)
        · exact ⟨by omega, h1⟩
        · omega
      · rintro ⟨-, h2⟩; exact Or.inl h2
    · have e : p % G = (p - G) % G := Nat.mod_eq_sub_mod (by omega)
      rw [e]
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, I5 G h s6 n (p - G)]
      constructor
      · rintro (h1 | ⟨-, h2, C3⟩)
        · omega
        · exact ⟨by omega, C3⟩
      · rintro ⟨h1, h2⟩; exact Or.inr ⟨by omega, by omega, h2⟩
theorem P62 : ∀ p, (p8 4096 32 1).testBit p = true ↔ (p < 4096 ∧ p % (64 * 64) < 32) :=
 I5 4096 32 (by decide) 1
theorem c24 : ∀ p, (p8 2048 16 2).testBit p = true ↔ (p < 4096 ∧ p % (64 * 32) < 16) :=
 I5 2048 16 (by decide) 2
theorem p21 : ∀ p, (p8 1024 8 4).testBit p = true ↔ (p < 4096 ∧ p % (64 * 16) < 8) :=
 I5 1024 8 (by decide) 4
theorem x17 : ∀ p, (p8 512 4 8).testBit p = true ↔ (p < 4096 ∧ p % (64 * 8) < 4) :=
 I5 512 4 (by decide) 8
theorem O25 : ∀ p, (p8 256 2 16).testBit p = true ↔ (p < 4096 ∧ p % (64 * 4) < 2) :=
 I5 256 2 (by decide) 16
theorem V81 : ∀ p, (p8 128 1 32).testBit p = true ↔ (p < 4096 ∧ p % (64 * 2) < 1) :=
 I5 128 1 (by decide) 32
def y3 (w : Nat) : Nat :=
 o3 (o3 (o3 (o3 (o3 (o3 w (63 * 32) (p8 4096 32 1)) (63 * 16) (p8 2048 16 2)) (63 * 8) (p8 1024 8 4))
  (63 * 4) (p8 512 4 8)) (63 * 2) (p8 256 2 16)) (63 * 1) (p8 128 1 32)
theorem R39 {w : Nat} (hw : w < 2 ^ 64) : y3 w = w7 w := by
 have a8 : H8 64 w w := by
  intro p
  by_cases hp : p < 64
  ·rw [show 64 * (p / (64 * 64)) + p % (64 * 64) = p by omega]
   exact ⟨fun h => ⟨by omega, by omega, h⟩, fun h => h.2.2⟩
  ·rw [K44 hw (by omega)]
   simp only [Bool.false_eq_true, false_iff]
   rintro ⟨h1, h2, -⟩
   omega
 have h1 := g3 a8 P62 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have h2 := g3 h1 c24 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have C3 := g3 h2 p21 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have g9 := g3 C3 x17 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have h5 := g3 g9 O25 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have S3 := g3 h5 V81 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 apply Nat.eq_of_testBit_eq
 intro p
 apply Bool.eq_iff_iff.2
 unfold y3
 rw [S3 p, a4]
 simp only [Bool.and_eq_true, decide_eq_true_eq]
 constructor
 ·rintro ⟨l1, Y5, b8⟩
  exact ⟨⟨l1, by omega⟩, by rw [show p / 64 = 1 * (p / (64 * 1)) + p % (64 * 1) by omega]; exact b8⟩
 ·rintro ⟨⟨l1, Y5⟩, b8⟩
  exact ⟨l1, by omega, by rw [show 1 * (p / (64 * 1)) + p % (64 * 1) = p / 64 by omega]; exact b8⟩
def w92 (w : Nat) : G4 := F6 w (y3 w)
theorem M10 : ∀ (S : List Nat), (∀ w ∈ S, w < 2 ^ 64) → S.map w92 = S.map mkD
  | [], _ => rfl
  | w :: S, h => by
    rw [List.map_cons, List.map_cons, M10 S (fun v hv => h v (List.mem_cons_of_mem _ hv))]
    show F6 w (y3 w) :: _ = F6 w (w7 w) :: _
    rw [R39 (h w (List.mem_cons_self ..))]
end v9
namespace v9
open E3 w1 L3 n7 b0
def Sub (x y : Nat) : Prop := ∀ i, x.testBit i = true → y.testBit i = true
section M22
variable {T : Nat} {TD : G4} {L : List G4}
theorem S0 (I9 : TD.1 = T) (A1 : Good TD) (hL : ∀ e ∈ L, Good e) {f7 : Nat} (o8 : Sub (acc L 0 0).2 f7)
  {e : G4} (he : e ∈ L) {p : Nat} (h : (i8 TD e f7).testBit p = true) :
  p < 4096 ∧ p % 64 = 0 ∧ ∀ hp : p / 64 < 64, C7 L9 (M7 T) (L.map Prod.fst).toFinset e.1 ⟨p / 64, hp⟩ := by
 unfold i8 I1 at h
 simp only [Y2, r6, Bool.and_eq_true, decide_eq_true_eq] at h
 obtain ⟨h1, hp1, hp2⟩ := h
 refine ⟨hp1, hp2, fun hp => ?_⟩
 obtain ⟨j, hj, t9⟩ := (X2 _ _).1 h1
 simp only [t5, Y2] at t9
 have e1 : (p + j) / 64 = p / 64 := by omega
 have e2 : (p + j) % 64 = j := by omega
 have hu : TD.2.2.2.2.testBit (p + j) = true ∧ e.2.2.2.2.testBit (p + j) = true ∧
   f7.testBit (p + j) = false := by
  revert t9
  cases TD.2.2.2.2.testBit (p + j) <;> cases e.2.2.2.2.testBit (p + j) <;>
   cases f7.testBit (p + j) <;> simp
 obtain ⟨J8, P8, l6⟩ := hu
 rw [f5 A1, e1, e2, I9] at J8
 have F4 := (f5 (hL e he) _).1 P8
 rw [e1, e2] at F4
 refine ⟨⟨j, hj⟩, J8.2, F4.2, fun v hv V5 => ?_⟩
 obtain ⟨e', l0, rfl⟩ := x9 hv
 show e'.1.testBit (p / 64) = e'.1.testBit j
 by_contra u6
 have C3 : e'.2.2.2.2.testBit (p + j) = true := by
  rw [f5 (hL e' l0), e1, e2]; exact ⟨J8.1, u6⟩
 have S4 : e' ≠ e := fun a8 => V5 (by rw [a8])
 have g9 := o8 _ (M5 (p + j) L 0 0 e' e l0 he S4 C3 P8)
 rw [l6] at g9
 exact Bool.noConfusion g9
theorem o26 (I9 : TD.1 = T) (A1 : Good TD) (hL : ∀ e ∈ L, Good e) {f7 : Nat} (o8 : Sub (acc L 0 0).2 f7)
    {e e' : G4} (he : e ∈ L) (l0 : e' ∈ L)
    (u6 : e.1 ≠ e'.1) (h : pr (e, i8 TD e f7) (e', i8 TD e' f7) = true) :
    E5 L9 (M7 T) (L.map Prod.fst).toFinset e.1 e'.1 := by
  have key : ∀ f : G4, Good f → s0 (Nat.land (i8 TD e f7) (i8 TD e' f7)) f.2.2.2.1 = true →
      ∃ x y : Fin 64, C7 L9 (M7 T) (L.map Prod.fst).toFinset e.1 x ∧
        C7 L9 (M7 T) (L.map Prod.fst).toFinset e'.1 x ∧
        C7 L9 (M7 T) (L.map Prod.fst).toFinset e.1 y ∧
        C7 L9 (M7 T) (L.map Prod.fst).toFinset e'.1 y ∧ f.1.testBit x.val ≠ f.1.testBit y.val := by
    intro f hf hv
    obtain ⟨p, P9, h1, h2, C3, g9⟩ := F9 hv
    rw [Y2, Bool.and_eq_true] at h1 h2
    obtain ⟨l1, Y5, b8⟩ := S0 I9 A1 hL o8 he h1.1
    obtain ⟨-, -, H7⟩ := S0 I9 A1 hL o8 l0 h1.2
    obtain ⟨k4, X0, j4⟩ := S0 I9 A1 hL o8 he h2.1
    obtain ⟨-, -, r3⟩ := S0 I9 A1 hL o8 l0 h2.2
    have r1 : p / 64 < 64 := by omega
    have i4 : P9 / 64 < 64 := by omega
    rw [(hf p).2.2.1] at C3
    rw [(hf P9).2.2.1] at g9
    simp only [l1, Y5, k4, X0, decide_true, Bool.true_and] at C3 g9
    refine ⟨⟨p / 64, r1⟩, ⟨P9 / 64, i4⟩, b8 r1, H7 r1, j4 i4, r3 i4, ?_⟩
    show f.1.testBit (p / 64) ≠ f.1.testBit (P9 / 64)
    rw [C3, g9]; exact Bool.noConfusion
  unfold pr Q7 at h
  dsimp only at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨x, y, s1, s2, u8, r9, hd⟩ := key e (hL e he) h
    exact ⟨u6, x, y, s1, s2, u8, r9, Or.inl hd⟩
  · obtain ⟨x, y, s1, s2, u8, r9, hd⟩ := key e' (hL e' l0) h
    exact ⟨u6, x, y, s1, s2, u8, r9, Or.inr hd⟩
theorem j17 (I9 : TD.1 = T) (A1 : Good TD) (hL : ∀ e ∈ L, Good e) {f7 : Nat} (o8 : Sub (acc L 0 0).2 f7)
  {e : G4} (he : e ∈ L)
  (h : p6 TD (e, i8 TD e f7) = true) : w0 L9 (M7 T) (L.map Prod.fst).toFinset e.1 := by
 unfold p6 at h
 dsimp only at h
 rw [Bool.or_eq_true] at h
 rcases h with h | h
 ·obtain ⟨p, P9, h1, h2, C3, g9⟩ := F9 h
  rw [Y2, Bool.and_eq_true] at h1 h2
  obtain ⟨l1, Y5, b8⟩ := S0 I9 A1 hL o8 he h1.1
  obtain ⟨k4, X0, j4⟩ := S0 I9 A1 hL o8 he h2.1
  have r1 : p / 64 < 64 := by omega
  have i4 : P9 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [(A1 p).2.2.1] at t1
  rw [(A1 P9).2.2.1] at t2
  rw [(hL e he p).2.2.1] at C3
  rw [(hL e he P9).2.2.1] at g9
  simp only [l1, Y5, k4, X0, decide_true, Bool.true_and, I9] at C3 g9 t1 t2
  refine ⟨⟨p / 64, r1⟩, ⟨P9 / 64, i4⟩, b8 r1, j4 i4, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (P9 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (P9 / 64)
   rw [C3, g9]; exact Bool.noConfusion
 ·obtain ⟨p, P9, h1, h2, C3, g9⟩ := F9 h
  rw [Y2, Bool.and_eq_true] at h1 h2
  obtain ⟨l1, Y5, b8⟩ := S0 I9 A1 hL o8 he h1.1
  obtain ⟨k4, X0, j4⟩ := S0 I9 A1 hL o8 he h2.1
  have r1 : p / 64 < 64 := by omega
  have i4 : P9 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [t5, (A1 p).2.2.1, r6] at t1
  rw [t5, (A1 P9).2.2.1, r6] at t2
  rw [(hL e he p).2.2.1] at C3
  rw [(hL e he P9).2.2.1] at g9
  simp only [l1, Y5, k4, X0, decide_true, Bool.true_and, I9, Bool.xor_true, Bool.not_eq_true'] at C3 g9 t1 t2
  refine ⟨⟨p / 64, r1⟩, ⟨P9 / 64, i4⟩, b8 r1, j4 i4, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (P9 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (P9 / 64)
   rw [C3, g9]; exact Bool.noConfusion
def n5 (TD : G4) (C : List G4) (f7 len b : Nat) (β : Bool) : Bool :=
 Nat.blt (b + 2) (len + C.length + X5 β) && C4 pr (C.map (fun e => (e, i8 TD e f7))) &&
  (!β || (C.map (fun e => (e, i8 TD e f7))).all (p6 TD))
theorem O23 (ok : Nat → Prop) (t : Nat) (I9 : TD.1 = T) (A1 : Good TD) (hL : ∀ e ∈ L, Good e)
  (R0 : (L.map Prod.fst).Nodup) {C : List G4} (Q9 : ∀ e ∈ C, e ∈ L) (n0 : (C.map Prod.fst).Nodup)
  {f7 len b : Nat} (o8 : Sub (acc L 0 0).2 f7) (hlen : len ≤ L.length) {β : Bool}
  (h : n5 TD C f7 len b β = true) : ¬ R1 L9 ok T (L.map Prod.fst).toFinset b t := by
 intro L4
 have X7 := m5 L9 (M7 T) ok T (fun _ => rfl) L4
 unfold n5 at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨⟨s7, R8⟩, k3⟩ := h
 have O2 : ∀ i ∈ (C.map Prod.fst).toFinset, ∃ e ∈ C, e.1 = i := by
  intro i hi; rw [List.mem_toFinset, List.mem_map] at hi; exact hi
 have l7 : o9 L9 (M7 T) (L.map Prod.fst).toFinset (C.map Prod.fst).toFinset β := by
  refine ⟨fun w hw => ?_, ?_, ?_⟩
  ·obtain ⟨e, he, rfl⟩ := O2 w hw
   exact List.mem_toFinset.2 (List.mem_map_of_mem (Q9 e he))
  ·intro i hi j hj hij
   obtain ⟨x2, E9, rfl⟩ := O2 i hi
   obtain ⟨U6, W5, rfl⟩ := O2 j hj
   have u6 : (x2, i8 TD x2 f7) ≠ (U6, i8 TD U6 f7) :=
    fun a8 => hij (by rw [(Prod.mk.inj a8).1])
   rcases x6 pr _ R8 _ (List.mem_map_of_mem (f := fun e => (e, i8 TD e f7)) E9)
    _ (List.mem_map_of_mem (f := fun e => (e, i8 TD e f7)) W5) u6 with h1 | h1
   ·exact o26 I9 A1 hL o8 (Q9 _ E9) (Q9 _ W5) hij h1
   ·exact N0 L9 (M7 T) (o26 I9 A1 hL o8 (Q9 _ W5) (Q9 _ E9) (Ne.symm hij) h1)
  ·intro hb i hi
   obtain ⟨x2, E9, rfl⟩ := O2 i hi
   rw [hb] at k3
   simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at k3
   exact j17 I9 A1 hL o8 (Q9 _ E9)
    (k3 _ (List.mem_map_of_mem (f := fun e => (e, i8 TD e f7)) E9))
 have h1 := X7.2 _ β l7
 rw [List.toFinset_card_of_nodup R0, List.toFinset_card_of_nodup n0] at h1
 simp only [List.length_map] at h1
 have h2 : b + 2 < len + C.length + X5 β := by rw [← Nat.blt_eq]; exact s7
 omega
end M22
theorem w68 (i : Nat) {l₁ l₂ : List G4} (hs : l₁.Sublist l₂) : ∀ (M6 f7 d0 M4 : Nat),
    (M6.testBit i = true → d0.testBit i = true) → (f7.testBit i = true → M4.testBit i = true) →
    ((acc l₁ M6 f7).1.testBit i = true → (acc l₂ d0 M4).1.testBit i = true) ∧
    ((acc l₁ M6 f7).2.testBit i = true → (acc l₂ d0 M4).2.testBit i = true) := by
  induction hs with
  | slnil => intro M6 f7 d0 M4 h1 h2; exact ⟨h1, h2⟩
  | cons a _ N3 =>
    intro M6 f7 d0 M4 h1 h2
    simp only [acc]
    apply N3
    · intro h; rw [M8, h1 h]; rfl
    · intro h; rw [M8, h2 h]; rfl
  | cons_cons a _ N3 =>
    intro M6 f7 d0 M4 h1 h2
    simp only [acc]
    apply N3
    · intro h
      rw [M8] at h ⊢
      rcases Bool.or_eq_true_iff.1 h with h | h
      · rw [h1 h]; rfl
      · rw [h, Bool.or_true]
    · intro h
      rw [M8, Y2] at h ⊢
      rcases Bool.or_eq_true_iff.1 h with h | h
      · rw [h2 h]; rfl
      · rw [Bool.and_eq_true] at h
        rw [h1 h.1, h.2]; simp
theorem w93 (g : G4) : ∀ (l : List G4) (M6 f7 : Nat), acc (l ++ [g]) M6 f7 =
    (Nat.lor (acc l M6 f7).1 g.2.2.2.2, Nat.lor (acc l M6 f7).2 (Nat.land (acc l M6 f7).1 g.2.2.2.2))
  | [], _, _ => rfl
  | e :: l, M6, f7 => by
    rw [List.cons_append]
    simp only [acc]
    exact w93 g l _ _
theorem k51 (k : Bool) (w : Nat) (L : List G4) : (R2 k w L).Sublist L := by
 cases k
 ·exact List.filter_sublist
 ·exact List.Sublist.refl _
theorem i86 {k : Bool} {w : Nat} {L : List G4} {e : G4} (he : e ∈ L) (h : (k || !(Nat.beq e.1 w)) = true) :
  e ∈ R2 k w L := by
 cases k
 ·rw [Bool.false_or] at h
  exact List.mem_filter.2 ⟨he, h⟩
 ·exact he
theorem P21 {S : List Nat} {x : Nat} (h : Z8 S x = false) : x ∉ S := by
 intro hx
 have h1 : S.any (fun v => Nat.beq v x) = true := List.any_eq_true.2 ⟨x, hx, Nat.beq_refl x⟩
 unfold Z8 at h
 rw [h1] at h
 simp at h
def H4 (TD : G4) (L : List G4) (n M6 f7 b' x : Nat) (a d g : G4) (H6 G5 : Bool) : Bool :=
  (fun C : List G4 => C.all (fun e => (H6 || !(Nat.beq e.1 a.1)) && (G5 || !(Nat.beq e.1 d.1))) &&
    n5 TD C (Nat.lor f7 (Nat.land M6 g.2.2.2.2)) (n + 1 - (X5 (!H6) + X5 (!G5))) b' (Nat.beq (x % 2) 1))
  (U9 (g :: L) (x / 2))
theorem O77 {T : Nat} {TD : G4} {L : List G4} {a d g : G4} {H6 G5 : Bool} {b' t x : Nat}
  (I9 : TD.1 = T) (A1 : Good TD) (R0 : (L.map Prod.fst).Nodup) (A5 : g.1 ∉ L.map Prod.fst)
  (t7 : ∀ e ∈ P4 L a d g H6 G5, Good e) (I50 : ((P4 L a d g H6 G5).map Prod.fst).Nodup)
  (h : H4 TD L L.length (acc L 0 0).1 (acc L 0 0).2 b' x a d g H6 G5 = true) :
  ¬ R1 L9 F1 T ((P4 L a d g H6 G5).map Prod.fst).toFinset b' t := by
 unfold H4 at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨hm, hf⟩ := h
 refine O23 F1 t I9 A1 t7 I50 (C := U9 (g :: L) (x / 2)) ?_ ?_ ?_ ?_ hf
 ·intro e he
  have l0 := (C2 (g :: L) (x / 2)).subset he
  rcases List.mem_cons.1 l0 with rfl | heL
  ·exact List.mem_append_right _ (List.mem_singleton_self _)
  ·have hc := List.all_eq_true.1 hm e he
   rw [Bool.and_eq_true] at hc
   exact List.mem_append_left _ (i86 (i86 heL hc.1) hc.2)
 ·exact (List.nodup_cons.2 ⟨A5, R0⟩).sublist ((C2 (g :: L) (x / 2)).map Prod.fst)
 ·intro i hi
  have hs : (P4 L a d g H6 G5).Sublist (L ++ [g]) :=
   ((k51 G5 d.1 _).trans (k51 H6 a.1 L)).append_right [g]
  have h2 := (w68 i hs 0 0 0 0 id id).2 hi
  rw [w93] at h2
  exact h2
 ·have h1 := w8 H6 a.1 L R0
  have h2 := w8 G5 d.1 (R2 H6 a.1 L) (a34 H6 a.1 L R0)
  show L.length + 1 - (X5 (!H6) + X5 (!G5)) ≤ (R2 G5 d.1 (R2 H6 a.1 L) ++ [g]).length
  rw [List.length_append, List.length_singleton]
  omega
def F5 (TD : G4) (V6 : List (List (List G8))) (l3 : Nat) (L : List G4) (n M6 f7 : Nat) (a d g : G4) (G : Nat)
    (H6 G5 : Bool) (m b' t : Nat) (f : Bool) (H : Nat) : Option Nat :=
  cond f (some H) (cond (Z8 (L.map Prod.fst) G) (some H)
    (cond (Nat.beq (H % 8) 7)
      (cond (H4 TD L n M6 f7 b' (H / 8 % 2 ^ (n + 2)) a d g H6 G5) (some (H / 2 ^ (n + 5))) none)
      (cond (P3 TD V6 l3 m (P4 L a d g H6 G5) b' t H) (some (d33 l3 m H)) none)))
theorem L7 {TD : G4} {V6 : List (List (List G8))} {l3 : Nat} {L : List G4} {n M6 f7 : Nat} {a d g : G4}
    {G : Nat} {H6 G5 : Bool} {m b' t : Nat} {f : Bool} {H r : Nat}
    (h : F5 TD V6 l3 L n M6 f7 a d g G H6 G5 m b' t f H = some r) (hb : Z8 (L.map Prod.fst) G = false) :
    f = true ∨ (∃ c x, o4 TD V6 (P4 L a d g H6 G5) b' t c x = true) ∨
      ∃ x, H4 TD L n M6 f7 b' x a d g H6 G5 = true := by
  cases f
  · cases h7 : Nat.beq (H % 8) 7
    · cases hk : P3 TD V6 l3 m (P4 L a d g H6 G5) b' t H
      · unfold F5 at h
        rw [hb, h7, hk] at h
        cases h
      · exact Or.inr (Or.inl ⟨_, _, hk⟩)
    · cases hc : H4 TD L n M6 f7 b' (H / 8 % 2 ^ (n + 2)) a d g H6 G5
      · unfold F5 at h
        rw [hb, h7, hc] at h
        cases h
      · exact Or.inr (Or.inr ⟨_, hc⟩)
  · exact Or.inl rfl
def O9 (TD : G4) (V6 : List (List (List G8))) (l3 : Nat) (L : List G4) (n M6 f7 b' t R6 sd : Nat) (a d : G4)
    (c : Bool) (H : Nat) : Option Nat :=
  B4 (F5 TD V6 l3 L n M6 f7 a d (T2 c a d) (O3 c a.1 d.1) false false (n - 1) b' t
      (q9 n b' R6 sd (T2 c a d) false false) H) fun H1 =>
  B4 (F5 TD V6 l3 L n M6 f7 a d (T2 c a d) (O3 c a.1 d.1) true false n b' t
      (q9 n b' R6 sd (T2 c a d) true false) H1) fun H2 =>
  B4 (F5 TD V6 l3 L n M6 f7 a d (T2 c a d) (O3 c a.1 d.1) false true n b' t
      (q9 n b' R6 sd (T2 c a d) false true) H2) fun a87 =>
  F5 TD V6 l3 L n M6 f7 a d (T2 c a d) (O3 c a.1 d.1) true true (n + 1) b' t
      (q9 n b' R6 sd (T2 c a d) true true) a87
def Y1 (T : Nat) (TD : G4) (V6 : List (List (List G8))) (k : List G4 × Bool) (b t : Nat) : Prop :=
  k.2 = true ∨ (∃ cc x, o4 TD V6 k.1 b t cc x = true) ∨
    ((∀ e ∈ k.1, Good e) → (k.1.map Prod.fst).Nodup → ¬ R1 L9 F1 T (k.1.map Prod.fst).toFinset b t)
theorem F2 {T : Nat} {TD : G4} {V6 : List (List (List G8))} {L : List G4} {a d g : G4} {H6 G5 : Bool}
    {b' t : Nat} {f : Bool} (I9 : TD.1 = T) (A1 : Good TD) (R0 : (L.map Prod.fst).Nodup)
    (A5 : g.1 ∉ L.map Prod.fst)
    (e : f = true ∨ (∃ c x, o4 TD V6 (P4 L a d g H6 G5) b' t c x = true) ∨
      ∃ x, H4 TD L L.length (acc L 0 0).1 (acc L 0 0).2 b' x a d g H6 G5 = true) :
    Y1 T TD V6 (P4 L a d g H6 G5, f) b' t := by
  rcases e with e | e | ⟨x, e⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (fun hg N9 => O77 I9 A1 R0 A5 hg N9 e))
theorem s31 {T : Nat} {TD : G4} {V6 : List (List (List G8))} {l3 : Nat} {L : List G4} {b' t R6 sd : Nat}
  {a d : G4} {c : Bool} {H r : Nat} (I9 : TD.1 = T) (A1 : Good TD) (R0 : (L.map Prod.fst).Nodup)
  (h : O9 TD V6 l3 L L.length (acc L 0 0).1 (acc L 0 0).2 b' t R6 sd a d c H = some r) :
  ∀ k ∈ N2 L L.length b' R6 sd a d c, Y1 T TD V6 k b' t := by
 intro k hk
 unfold N2 at hk
 cases hb : Z8 (L.map Prod.fst) (O3 c a.1 d.1)
 ·rw [hb] at hk
  have A5 : (T2 c a d).1 ∉ L.map Prod.fst := by rw [R3]; exact P21 hb
  unfold O9 at h
  obtain ⟨H1, h1, h⟩ := q7 h
  obtain ⟨H2, h2, h⟩ := q7 h
  obtain ⟨a87, C3, g9⟩ := q7 h
  have e1 := F2 I9 A1 R0 A5 (L7 h1 hb)
  have e2 := F2 I9 A1 R0 A5 (L7 h2 hb)
  have V1 := F2 I9 A1 R0 A5 (L7 C3 hb)
  have f0 := F2 I9 A1 R0 A5 (L7 g9 hb)
  obtain ⟨G5, -, hk⟩ := List.mem_flatMap.1 hk
  obtain ⟨H6, -, rfl⟩ := List.mem_map.1 hk
  cases G5 <;> cases H6
  ·exact e1
  ·exact e2
  ·exact V1
  ·exact f0
 ·rw [hb] at hk
  simp at hk
def K2 (TD : G4) (V6 : List (List (List G8))) (l3 : Nat) (L : List G4) (n M6 f7 b' t W1 : Nat) :
    List (G4 × G4) → Nat → Option Nat
  | [], H => some H
  | p :: i6, H =>
    B4 (O9 TD V6 l3 L n M6 f7 b' t (D5 W1 f7 p.1) (D5 W1 f7 p.2) p.1 p.2 false H) fun H1 =>
    B4 (O9 TD V6 l3 L n M6 f7 b' t (D5 W1 f7 p.1) (D5 W1 f7 p.2) p.1 p.2 true H1) fun H2 =>
    K2 TD V6 l3 L n M6 f7 b' t W1 i6 H2
theorem G65 {T : Nat} {TD : G4} {V6 : List (List (List G8))} {l3 : Nat} {L : List G4} {b' t W1 : Nat}
    (I9 : TD.1 = T) (A1 : Good TD) (R0 : (L.map Prod.fst).Nodup) :
    ∀ (i6 : List (G4 × G4)) (H r : Nat),
    K2 TD V6 l3 L L.length (acc L 0 0).1 (acc L 0 0).2 b' t W1 i6 H = some r →
    ∀ p ∈ i6, ∀ k ∈ k2 L L.length b' (D5 W1 (acc L 0 0).2 p.1) (D5 W1 (acc L 0 0).2 p.2) p.1 p.2,
      Y1 T TD V6 k b' t
  | [], _, _, _, p, hp, _, _ => by simp at hp
  | p0 :: i6, H, r, h, p, hp, k, hk => by
    unfold K2 at h
    obtain ⟨H1, h1, h⟩ := q7 h
    obtain ⟨H2, h2, C3⟩ := q7 h
    rcases List.mem_cons.1 hp with rfl | hp
    · unfold k2 at hk
      rcases List.mem_append.1 hk with hk | hk
      · exact s31 I9 A1 R0 h1 k hk
      · exact s31 I9 A1 R0 h2 k hk
    · exact G65 I9 A1 R0 i6 H2 r C3 p hp k hk
def S5 (TD : G4) (V6 : List (List (List G8))) (l3 : Nat) (L : List G4) (n b t W1 M6 f7 k7 p3 H : Nat) :
    Option Nat :=
  B4 (match t with
      | 0 => some H
      | t' + 1 => V4 TD V6 l3 L n b t' k7 p3 L H) fun H1 =>
  match b with
  | 0 => some H1
  | b' + 1 => K2 TD V6 l3 L n M6 f7 b' t W1 (a5 L) H1
theorem h87 {T : Nat} {TD : G4} {V6 : List (List (List G8))} {l3 : Nat} {L : List G4} {b t W1 k7 p3 H r : Nat}
    (I9 : TD.1 = T) (A1 : Good TD) (R0 : (L.map Prod.fst).Nodup)
    (h : S5 TD V6 l3 L L.length b t W1 (acc L 0 0).1 (acc L 0 0).2 k7 p3 H = some r) :
    ∀ k ∈ Z5 L L.length b t W1 (acc L 0 0).2 k7 p3, Y1 T TD V6 (k.1, k.2.2.2) k.2.1 k.2.2.1 := by
  intro k hk
  unfold S5 at h
  obtain ⟨H1, h1, h2⟩ := q7 h
  unfold Z5 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      unfold T0 at hc
      obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
      rcases n15 L H H1 h1 a ha c hc with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      unfold E4 at hc
      obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
      exact G65 I9 A1 R0 (a5 L) H1 r h2 p hp c hc
def e5 (T : Nat) (V6 : List (List (List G8))) (l3 : Nat) (e : G8 × Nat) : Bool :=
  e.1.1.all (fun w => Nat.ble w x4) && e.1.1.any (fun w => w != T) && y6 e.1.1 &&
    (fun L : List G4 => (S5 (mkD T) V6 l3 L L.length e.1.2.1 e.1.2.2 (mkD T).2.2.2.2 (acc L 0 0).1 (acc L 0 0).2
      (Nat.land (mkD T).2.1 (mkD T).2.2.2.2) (nl L 0) e.2).isSome) (e.1.1.map w92)
theorem h82 (T : Nat) (I9 : T < 2 ^ 64) (X : List (List (List (G8 × Nat)))) (l3 : Nat)
    (x8 : (J6 X).all (e5 T (n8 X) l3) = true) :
    ∀ e ∈ (J6 X).map Prod.fst, ¬ B7 T e.1 e.2.1 e.2.2 := by
  have A1 : Good (mkD T) := O8 I9
  suffices H : ∀ n, ∀ e ∈ (J6 X).map Prod.fst, e.2.1 + e.2.2 < n → ¬ B7 T e.1 e.2.1 e.2.2 from
    fun e he => H _ e he (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro e _ h; omega
  | succ n N3 =>
    intro e he s7 L4
    obtain ⟨⟨⟨S, b, t⟩, hs⟩, J0, rfl⟩ := List.mem_map.1 he
    have N9 := List.all_eq_true.1 x8 _ J0
    simp only [e5, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, bne_iff_ne, ne_eq] at N9
    obtain ⟨⟨⟨hb, ⟨w, hw, D61⟩⟩, R0⟩, hk⟩ := N9
    have o2 : ((S.map mkD).map Prod.fst).Nodup := by rw [d4]; exact u37 S R0
    have i5 : ∀ w ∈ S, w < 2 ^ 64 := by
      intro w hw
      have := Nat.le_of_ble_eq_true (hb w hw)
      rw [q8] at this
      exact Nat.lt_of_le_of_lt this (Nat.sub_lt (Nat.two_pow_pos 64) Nat.one_pos)
    rw [M10 S i5] at hk
    obtain ⟨n75, hk⟩ := L85 hk
    have hL : ∀ e ∈ S.map mkD, Good e := by
      intro e he
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 he
      exact O8 (i5 w hw)
    have O46 : ∀ c b' t', (c, b', t') ∈ S7 S b t → b' + t' < b + t → B7 T c b' t' → False := by
      intro c b' t' hc T14 M2
      have o8 : (c, b', t') ∈ (Y6 (S.map mkD) b t).map (fun k => (k.1.map Prod.fst, k.2)) := by
        rw [P85, d4]; exact hc
      obtain ⟨⟨u0, m8, t''⟩, W3, f8⟩ := List.mem_map.1 o8
      simp only [Prod.mk.injEq] at f8
      obtain ⟨rfl, rfl, rfl⟩ := f8
      have t7 := c63 hL W3
      have M3 := L41 o2 W3
      rw [← a60 (S.map mkD) (S.map mkD).length b t (mkD T).2.2.2.2 (acc (S.map mkD) 0 0).2
        (Nat.land (mkD T).2.1 (mkD T).2.2.2.2) (nl (S.map mkD) 0)] at W3
      obtain ⟨⟨L2, u79, t2, f⟩, R50, A87⟩ := List.mem_map.1 W3
      simp only [Prod.mk.injEq] at A87
      obtain ⟨rfl, rfl, rfl⟩ := A87
      rcases h87 rfl A1 o2 hk _ R50 with hf | ⟨H62, x0, e9⟩ | hfast
      · rcases z68 (TD := mkD T) o2 R50 hf with hc | hc | hc
        · exact w5 F1 _ _ M3 hc M2
        · exact b1 F1 _ _ rfl A1 t7 hc M2
        · exact K0 F1 _ _ rfl A1 t7 hc M2
      · refine y67 (T := T) rfl A1 t7 M3 (fun e2 N40 Y68 => N3 e2 (u14 N40) ?_) e9 M2
        rw [Y68]
        simp only at s7 ⊢
        omega
      · exact hfast t7 M3 M2
    rcases d28 L9 F1 T L4 with h1 | ⟨t', S', rfl, k6, Y4⟩ | ⟨b', S', rfl, k6, Y4⟩
    · have : w ∈ S.toFinset := List.mem_toFinset.2 hw
      rw [h1, Finset.mem_singleton] at this
      exact D61 this
    · obtain ⟨c, hc, B0⟩ := I39 i5 k6
      refine O46 c b t' ?_ (by omega) (by show R1 L9 F1 T c.toFinset b t'; rw [B0]; exact Y4)
      unfold S7
      exact List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩)
    · obtain ⟨c, hc, B0⟩ := J51 i5 k6
      refine O46 c b' t ?_ (by omega) (by show R1 L9 F1 T c.toFinset b' t; rw [B0]; exact Y4)
      unfold S7
      exact List.mem_append_right _ (List.mem_map.2 ⟨c, hc, rfl⟩)
theorem W84 (T B : Nat) (I9 : T < 2 ^ 64) (n4 : T ≠ 0 ∧ T ≠ 2 ^ 64 - 1) (W6 : T ∉ S6)
    (X : List (List (List (G8 × Nat)))) (V6 : List (List (List G8))) (B1 : V6 = n8 X) (l3 : Nat)
    (x8 : X.all (fun f7 => f7.all (fun M6 => M6.all (e5 T V6 l3))) = true) (J2 : Nat)
    (e7 : U7 (mkD T) ((J6 X).map Prod.fst) (f6 B) J2 = true) :
    ∀ s, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x => T.testBit (PEqualNP.MetaComplexity.tableIndex x)) s →
      B + 1 ≤ s := by
  subst B1
  have Z9 := y37 _ X x8
  intro s hs
  by_contra s7
  obtain ⟨i2, o, hg, s61, W7, T14⟩ := A23 T s I9 hs
  obtain ⟨L, U2, g64, T8, z6⟩ := X22 T n4.1 i2 o hg W7
  obtain ⟨u0, N9, hle, hlast⟩ := normalize T n4 L U2 T8 z6
  rcases hlast with ⟨_, g40⟩ | hlast
  · exact W6 g40
  have L4 := v7 T u0 S6 N9 r4 (Or.inr hlast)
  have hsum := t8 u0
  have t3 := w20 L9 F1 T L4 (B - a9 u0) (by omega)
  have J0 : ((S6.filter (n6 T u0)), B - a9 u0, a9 u0) ∈ Y3 B :=
    List.mem_flatMap.2 ⟨_, l2 _ S6, List.mem_map.2 ⟨a9 u0, List.mem_range.2 (by omega), rfl⟩⟩
  rw [← y35] at J0
  obtain ⟨⟨R, b', t'⟩, hk, f8⟩ := List.mem_map.1 J0
  simp only [Prod.mk.injEq] at f8
  obtain ⟨e1, rfl, rfl⟩ := f8
  obtain ⟨H, e9⟩ := m7 _ _ _ _ e7 _ hk
  have m2 := P71 (T := T) rfl (O8 I9) (h62 hk) (o54 hk)
    (fun e he _ => h82 T I9 X l3 Z9 e he) e9
  rw [e1] at m2
  exact m2 t3
end v9
namespace O22
open E3 w1 L3 n7 b0 v9
open PEqualNP.CircuitLowerBounds in
theorem C38 (g : c8) : (f2 g).1 = g.1 := by
 obtain ⟨o, l⟩ := g
 cases o <;> rfl
theorem g56 (g : c8) : C8 (f2 g) = C8 g := by
 unfold C8
 rw [C38]
theorem O6 (T : Nat) : ∀ (L : List c8) (C : List Nat), a9 (T7 T C L) ≤ a9 L
  | [], _ => Nat.le_refl _
  | g :: L, C => by
      rw [s5]
      have h1 := O6 T L C
      have h2 := O6 T L (C ++ [V3 g])
      split
      · show _ ≤ cond (C8 g) 1 0 + a9 L
        cases C8 g <;> simp only [cond] <;> omega
      · split
        · show cond (C8 (f2 g)) 1 0 + a9 _ ≤ cond (C8 g) 1 0 + a9 L
          rw [g56]
          omega
        · show _ ≤ cond (C8 g) 1 0 + a9 L
          cases C8 g <;> simp only [cond] <;> omega
open PEqualNP.CircuitLowerBounds in
theorem R41 : ∀ (i2 : List Gate) (w : List Nat) (o : Nat),
    a9 (D7 w i2) = PEqualNP.NotBracket.notCount ⟨i2, o⟩
  | [], _, _ => rfl
  | g :: i2, w, o => by
      have N3 := R41 i2 (x7 w g) o
      simp only [PEqualNP.NotBracket.notCount, List.filter_cons] at N3 ⊢
      show cond (C8 (g.op, g.inputs.map fun i => w.getD i 0)) 1 0 + a9 (D7 (x7 w g) i2) = _
      rw [N3]
      obtain ⟨op, Y8⟩ := g
      cases op <;> simp [C8] <;> omega
open PEqualNP.CircuitLowerBounds in
theorem Z51 (T : Nat) (I9 : T < 2 ^ 64) (C : Circuit) (w2 : PEqualNP.MetaComplexity.FanInTwo C)
    (I0 : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = T.testBit (PEqualNP.MetaComplexity.tableIndex x)) :
    (∀ g ∈ C.gates, j6 g.op ∧ g.inputs.length ≤ 2) ∧ (q0 C.gates).getD C.output 0 = T ∧
      ∀ v ∈ q0 C.gates, v < 2 ^ 64 := by
  have U1 : ∀ g ∈ C.gates, j6 g.op := by
    intro g hg
    have := (w2 g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact this
  have s7 := (A9 0 (by decide) C.gates S6 _ U1 rfl r4).2
  refine ⟨fun g hg => ⟨U1 g hg, (w2 g hg).2⟩, ?_, s7⟩
  apply y4 _ _ (N7 _ s7 _) I9
  intro p hp
  have hw := (A9 p hp C.gates S6 (K6 p) U1 (c50 p hp) r4).1
  have he : C.eval (K6 p) = T.testBit (PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => p.testBit i)) :=
    I0 (fun i : Fin 6 => p.testBit i)
  rw [J57 p hp] at he
  rw [← he, Y0]
  show _ = (C.wires (K6 p)).getD C.output false
  unfold Circuit.wires
  rw [← hw]
open PEqualNP.CircuitLowerBounds in
theorem O76 (T B p4 : Nat) (I9 : T < 2 ^ 64) (n4 : T ≠ 0 ∧ T ≠ 2 ^ 64 - 1) (W6 : T ∉ S6)
  (X : List (List (List (G8 × Nat)))) (V6 : List (List (List G8))) (B1 : V6 = n8 X) (l3 : Nat)
  (x8 : X.all (fun f7 => f7.all (fun M6 => M6.all (e5 T V6 l3))) = true) (J2 : Nat)
  (e7 : U7 (mkD T) ((J6 X).map Prod.fst) ((f6 B).filter (fun k => Nat.ble k.2.2 p4)) J2 = true)
  (C : Circuit) (w2 : PEqualNP.MetaComplexity.FanInTwo C) (z2 : C.size ≤ B)
  (hnot : PEqualNP.NotBracket.notCount C ≤ p4)
  (I0 : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = T.testBit (PEqualNP.MetaComplexity.tableIndex x)) : False := by
 subst B1
 have Z9 := y37 _ X x8
 obtain ⟨hg, W7, _⟩ := Z51 T I9 C w2 I0
 obtain ⟨h1, h2, C3, g9⟩ := v3 C.gates S6
 have T8 : ∀ g ∈ D7 S6 C.gates, j6 g.1 ∧ g.2.length ≤ 2 := by
  intro g hg'
  obtain ⟨C9, V9, e1, e2⟩ := g9 g hg'
  rw [e1, e2]; exact hg C9 V9
 have z6 : T ∈ S6 ++ z8 (D7 S6 C.gates) := by
  rw [h2]
  rw [q0, List.getD_eq_getElem?_getD] at W7
  cases h : (C.gates.foldl x7 S6)[C.output]? with
  | none => rw [h] at W7; exact absurd W7.symm n4.1
  | some v => rw [h] at W7; subst W7; exact List.mem_of_getElem? h
 have g4 : ∀ x ∈ S6, Q3 S6 x := fun x hx => Or.inl hx
 have N9 := h9 T (D7 S6 C.gates) S6 S6 S6 h1 g4 T8 r4 (fun x hx => hx) (fun x hx _ => hx)
 have hle := N6 T (D7 S6 C.gates) S6
 have j8 := O6 T (D7 S6 C.gates) S6
 rw [R41 C.gates S6 C.output] at j8
 have hlast : (z8 (T7 T S6 (D7 S6 C.gates))).getLast? = some T := by
  by_cases he : T7 T S6 (D7 S6 C.gates) = []
  ·exact absurd (S9 T n4.1 n4.2 _ S6 S6 h1 g4 z6 he) W6
  ·exact M1 T _ S6 he
 have l80 : C.size = C.gates.length := rfl
 have x62 : PEqualNP.NotBracket.notCount ⟨C.gates, C.output⟩ ≤ p4 := hnot
 generalize T7 T S6 (D7 S6 C.gates) = u0 at N9 hle j8 hlast
 have L4 := v7 T u0 S6 N9 r4 (Or.inr hlast)
 have hsum := t8 u0
 have t3 := w20 L9 F1 T L4 (B - a9 u0) (by omega)
 have J0 : ((S6.filter (n6 T u0)), B - a9 u0, a9 u0) ∈ Y3 B :=
  List.mem_flatMap.2 ⟨_, l2 _ S6, List.mem_map.2 ⟨a9 u0, List.mem_range.2 (by omega), rfl⟩⟩
 rw [← y35] at J0
 obtain ⟨⟨R, b', t'⟩, hk, f8⟩ := List.mem_map.1 J0
 simp only [Prod.mk.injEq] at f8
 obtain ⟨e1, rfl, rfl⟩ := f8
 have K82 : (R, B - a9 u0, a9 u0) ∈ (f6 B).filter (fun k => Nat.ble k.2.2 p4) :=
  List.mem_filter.2 ⟨hk, by show Nat.ble (a9 u0) p4 = true; rw [Nat.ble_eq]; omega⟩
 obtain ⟨H, e9⟩ := m7 _ _ _ _ e7 _ K82
 have m2 := P71 (T := T) rfl (O8 I9) (h62 hk) (o54 hk)
  (fun e he _ => h82 T I9 X l3 Z9 e he) e9
 rw [e1] at m2
 exact m2 t3
end O22
namespace U
open E3 w1 L3 n7 b0 v9 O22
def T : Nat := 3699127583935688944
def B : Nat := 11
def p4 : Nat := 2
def l3 : Nat := 8
def W : List (List (List Nat)) := [[[0x8888888888888888, 0xa0a0a0a0a0a0a0a0, 0xaa00aa00aa00aa00, 0xaaaa0000aaaa0000, 0xaaaa8888aaaa8888, 0xaaaaa0a0aaaaa0a0, 0xaaaaaa00aaaaaa00, 0xaaaaaaaa00000000], [0xaaaaaaaaaaaa0000, 0xaaaaaaaaaaaaaaaa, 0xc0c0c0c0c0c0c0c0, 0xcc000000cc000000, 0xcc00cc00cc00cc00, 0xcc88cc88cc88cc88, 0xccc0ccc0ccc0ccc0, 0xcccc0000cccc0000], [0xcccc8888cccc8888, 0xccccc0c0ccccc0c0, 0xcccccc00cccccc00, 0xcccccccc00000000, 0xcccccccccc00cc00, 0xcccccccccccc0000, 0xcccccccccccccccc, 0xee00ee00ee00ee00], [0xeeee0000eeee0000, 0xeeeeeeee00000000, 0xeeeeeeeeeeeeeeee, 0xf0000000f0000000, 0xf000f00000000000, 0xf000f000f000f000, 0xf0f0000000000000, 0xf0f00000f0f00000], [0xf0f0f0f000000000, 0xf0f0f0f0f0f0f0f0, 0xfafa0000fafa0000, 0xfafafafa00000000, 0xfafafafafafafafa, 0xfcfc0000fcfc0000, 0xfcfcfcfc00000000, 0xfcfcfcfcfcfcfcfc], [0xff00000000000000, 0xff000000ff000000, 0xff00aa00ff00aa00, 0xff00cc00ff00cc00, 0xff00f000ff00f000, 0xff00ff0000000000, 0xff00ff00ff000000, 0xff00ff00ff00ff00], [0xff88ff88ff88ff88, 0xffaa0000aaaa0000, 0xffaa0000ffaa0000, 0xffaaffaa00000000, 0xffaaffaaaaaaaaaa, 0xffaaffaaffaaffaa, 0xffccffcc00000000, 0xffccffccffccffcc], [0xfff00000fff00000, 0xfff0f0f0fff0f0f0, 0xfff0fff000000000, 0xfff0fff0fff0fff0, 0xffff000000000000, 0xffff0000aaaa0000, 0xffff0000f0f00000, 0xffff0000ffff0000]],
 [[0xffff8888ffff8888, 0xffffa0a0ffffa0a0, 0xffffaaaa00000000, 0xffffaaaaffffaaaa, 0xffffc0c0ffffc0c0, 0xffffcc00ffffcc00, 0xffffcccc00000000, 0xffffccccffffcccc], [0xfffff000fffff000, 0xfffff0f000000000, 0xfffff0f0f0f0f0f0, 0xfffff0f0ffff0000, 0xfffff0f0fffff0f0, 0xffffff0000000000, 0xffffff00ffffff00, 0xffffffff00000000], [0xffffffff88888888, 0xffffffffaaaaaaaa, 0xffffffffcccccccc, 0xfffffffff0f0f0f0, 0xffffffffff00ff00, 0xffffffffffff0000]]]
def R9 : Nat := 7
def T32 := i7 W R9 8 0x84e84ea1e84e84ea1e88e84ea1e84e84ea1ec0ec0e84e84e84ea1e84ea1ea1e0d909d43c43c17213a87a13a87a8782642750f42760f42742742750750f42742750f42742742742744750750f44742744744750750f50f0db6db6db6dcf7ebd09a2c24a1c0c7a9c53d2714e29c538a714e49e938a724f49c53927a4e29c53d2714e29e538a714e49c938a728f43c53c2714e89e1392784f09db6db6db6dfaf4264b0927601ee87887887887887887887887ab043c43c43cca21e41e21e21e21e21e21e21e5c10f10f10f10f10f2e08788786db6db6db6e7bf5e84c16124ee03874e29d538a714ea9c538a714e29d538a744ec3c538a714e29c538a754e29c53a2744ec3c538a714ea1d478a714e91d13a2744ea3db6db6db6e7bf425cb0927601f988e88ea1e88e88ea1e90e88ea1e88e88ea1ec0ec0e88e88e88e88ea0e88ea1e88e88ea1e88e88e88e88ea0e90ea1e90e88e90e90ea0ea1ea1e111d43d43c0b223a8788780e44750f44750f50f00c88ea1e88ec1e88ea1edb6db6db6dcf7ebd0961200a1c0c7a4e49d9392744ea3c93a2751e49c93b2724e49c9392724e49c9392764e89d13a8f24e49c93a2724e51da3a4744e49c93a2744edb6db6db741faf4258493b00f7d3853853ab029c29c29c29c29cd814e14e14e24e24e14e14e14e5c0a70a7014e14e18e18e5c0c70c70db6db6db6dcf80fd7a12c249dc06b69c53aa714e29d538a714ea9d138a754e29e138a744e29c538a714ea9c538a754e89d13a2714e29c63ac714e89e1394748e89db6db6db6e7bf6084b0927601ee
def s89 := i7 W R9 8 0x113a4761e89d13b8730f21d13a2730e89d87a2744e89d13a2730ee1d13a2744ec3d13a2748e61d23b8748e91d23b0f44edb6db6db73dfa11824113b00ed44e44e91e44e48ec8e44f04e1b889d91c89d91d91c33113b2391385e227647827c4722722764722722722782722722722722748f82782748f22764722748f227227227247227247647827447247647647088e88edb6db6db6dcf7ebd2212c24a1c0c162724722722722756113913913c13913913c1391391392392392386db6db6db6e7bf5291096124ee027b4e29e538a714f29c538a794e29c938a724e49c53ca714e29e538a714f29c538a724e49c538c7c8e29e13a2714e49d13c2784edb6db6db6fd7a34258493b00f744e48f04e44e44e44eac2278272272272272272278272272272272472272472472e123b6db6db6db73dfaf4484b09277017f91c91d83c91c91da1c91e21c27123923b43923923943923923923923923b07a43a83e07923923923923923943b43a43e43a43943b43b43848748724768724768724708c48ed0e90f90e48ed0e48ec1e48ed0edb6db6db6dcf7ebd0961204a1c0bea4724724724740f287887287287048e48e48e48f10e48e48e48edb6db6db6dcf7ea509612049dc04d29c29c29d5814e14e14e14e14e6c0a70a70a71271270a70a70a72e05385385386386397031c31c36db6db6db73e0bf5e84b09277019e
def r59 := i7 W R9 8 0x538a714e29c538a714e29c63b6db6db6dcf7ea508c064cc01754e49c938a718edb6db6db6fd7a1403019330047538a714e29c538c76db6db6db9efd7a1160c99802669c29d23c29d31c29d31d31c4f053a638538960a70a74c70a70a748f8270a74c70a78270a74c7827c470a78270a70a70a70a748f0a74c70a748f48f11c14e98e14e91f04f04e18e98e14e14e18e98e18e98e98e209d11f11d11d11db6db6db6db9efdaaf42584943819fd38a794e29c53ca714e29e538a724e49c53ca714e49c538a794e29c538a714f29c9392714e31e638c798e29c53c2744e49e13c276db6db6db7ecd7a12c249d807e69c29c29c29d5814e14e14e14e14e14e6c0a70a70a78270a70a70a70a72e05385386385386385386386397031c31c423b6db6db6db73dfb25e84b0927701e6a714ea9c538a754e29c53aa744e29d538a784e29d138a714e29c53aa714ea9c53aa744e89d138a714e31d638a744eb1e13a4748e89db6db6db6e7bf5e84689276020488e88ea1e88e88eb0e30e88ea1e88e88eb0e30f10e88e88e88e88e88e88ea1e88e88ea1ea1e1f911d11d11d11c61c61d61c61d61d61c243a43a23a23a23ac3a23ac38c3ac3a23ac3a23e43a23e43a23a87a23a87b6db6db6db73dfaf42584822870308
def X19 := i7 W R9 8 0x14e29c7b0a714e3b8538a71cc49c538de14e358938a724e29c538a714e2b89392724e29c538c724e49c4788f6db6db6db9efd7a11e0c9d806de9c538a724e29c53b6db6db6dbf78bd08f064cc01334e29c538a714e29c63b6db6db6dbf5eb508f064cc01494e29c538a714edb6db6db73dfa9423c19330047538a714e49c938a76db6db6db7ebd0a01e0c99802669c538a724e29c938a76db6db6db9f317a11e0c99802929c538c614e29d638a714e2fa138a716c29e138a784e29c538a714e2ba13c2718e29c538c758f09d23a8748edb6db6db73dfaf4230193b00dbd38a714e89c538a714e31db6db6db6dfbc5e8460326600af
def A44 := i7 W R9 8 0x14e29c938a724e29c53b6db6db6dcc78bd096064cc01494e29c938a724e29c53b6db6db6dcf98a5096064cc01494e29c538a714e29db6db6db6e7bf5e84883266009989c89e09c89c89c89c11391391391e2272272278272272272272272276db6db6db6e7bf5e84f96064ee02974e29c938a714edb6db6db6fd7a13c581933004744e44f04e44e44f04f04e089c89c89c87113913913c13913913c13c13913b6db6db6db73dfaf4274b032770157a714e49c538a728edb6db6db6fd7a138581933004cc9c49c49c49c49c49c49c49c49c093893913913893893893893913913887887887887b6db6db6db73dfaf4258783277017b
def Q51 := i7 W R9 8 0x29c538a724e29c538a718edb6db6db6fd7a8425819330057d38a72dc29c5396624e29ca70a726c49c5392714e29c538a71cc29c5395e24e49c938a714e31c9392711e23db6db6db6e7bf5284b0327601b7a714e49c538a714edb6db6db6fde2942581933004cd38a724e29c538a718edb6db6db6fd4a8425819330052538a714e29c63b6db6db6dcf7ea508b064cc011d4e29ca70a714e29c538a724e4785392721c29c538de14e29c5b0a714e49c938a718e29d13a2724f81e23b6db6db6dbf5e85016064ec03594e29c9392714e29db6db6db6dfa94280b032660099a70a70a76a05385393e0a70a70a70a7a28538539361270a7127127024e14e14e14e4b829c29c6b053b6db6db6db73e63f5e84b0327701ac
def X60 := i7 W R9 8 0x30e30e30e30e30e21e30e30e30e30e061c61ca1ca1c43c43c61c61c61c61ca1ca1c43c43db6db6db6db9efd7a11e24193b80c3d8e6b8d32c758e6596398e2ecd1da395628c4996391668ea3d479061fcb1d478ce61ec3d63ac758eb1da3b4751ea3db6db6db6e7bf5e84b0328601cfa70a7014e14e14e14e14e24e14e14e24e24e740a70a70a70a70a70a70a71270a71270a76db6db6db6e7bf78bd096064ee03074e29cb70a714e5f85393e24e49ccf0a723c29c938a714e3d8538a714e29c6312724e49c538a718e49c9388f11edb6db6db6fde2f4258193b00e15392714e29c93b6db6db6dca7ef1796064cc011d4e29cc30a714e5f85392714f31c9392714e438538a71dc29c53c8f14e29c9392714e31c63cc714e49d13c8788edb6db6db6fd7ad4258193b00e1538538538539860a70a7014e14e14e5f829c29c29e09c29e09c29c29c29c29c5f0538538538ae0a70c70a70c76db6db6db6e7bf5ea5096064ee03954e29c538a714e29c538a714e31db6db6db6dfad5284b0326600c5
def y63 := i7 W R9 8 0xa72c70a72c72c73ec14e14e51e14e14e58e14e58e14e58e58e7b829c29cf30938539638539638939a38538938538938538538539638539479479de0a70a728f0a70a728f1271271270a70c71703c014e18e24e24e48e50edb6db6db6dcf86fd7a12c24a1c0c8a9c53aa714e29d538a714ea9c938a754e29c938a724e29c538a714ea9c538a754e49c9392714e29c6397053a2724e49d13a276db6db6db84fd7a12c249d807b29c53aa714e29d538a714ea9c938a754e29c938a724e29c538a714ea9c538a754e49c9392714e29c6397053a2724e49d13a276db6db6db9efd5212c249d807b29c29c29d5814e14e14e14e24e24e14e14e14e5c0a70a70c70c70db6db6db6dcf86fd4a12c249dc04e29c53aa714e29d538a714ea9c938a754e29c938a724e29c538a714ea9c538a754e49c9392714e29c6397053a2724e49d23a276db6db6db9efd7a120249d807b30e30e73861c61d61c61c61ce31438c3b438c39438c39439438c38c38879be18750750f2872871875871875871872d06c030eb0e30eb0e50ed0e50ed0ea0ea1e90ea1e30eb0e30eb0e30eb0e30eb0e50ed0e50ed0ea0ea1e90ea1edb6db6db6dcf7ebd096120ca1c0cf30e30e30e50e30e21e21e30e30e061c61c61c61ca1ca1c43c43c61c61c61c61ca1ca1c43c43db6db6db6db7ef17a12c24193b80c9e1c61c61c61c43c43c61c61c61c61c0c38c39439438878878c38c38c38c3943943887887b6db6db6db73dfa942584832770187
def m73 := i7 W R9 8 0x113913913913913ab089c89c89d09c89c89c89d09c89c89c123913923b6db6db6db73dfa94e84b092770149a714f29c538a794e29c53ca714e49c5392724e29e538a714f29c538a794e29c5392724e29c63cc714f09d138a724e89e13c276db6db6db7ebd3212c249d807ba2722782722722722756113c13913913913913913913913c1391391391397089c91c89c91db6db6db6db9efd7a54258493b80c5c4e44ec4e44e44ec4e44e84ea1e44e44ec4e44e44e44e44e44e44e44e44ec4e84e84f84e44ec4ec4e089d89c89d89c89d0f113b13a13e13913b13913913913943b07c13a13913913a13a13943a87913b13b6db6db6db73dfaf425850928702efa70a70a7560538538538538539b029c29c29c49c49c29c29c29cb814e14e029c29c31c31cb818edb6db6db6dcf88fd7a12c249dc067a4e64e24e83849c49ca3c49cc9c89cb1c49c89cb1c49c89ca3c49cc9c49cc9c49c49cc9c49c49c49c49c49cc9c49cc9c49cc9c49c49c49cc9c89c89ca3c49c49c31cb1cb1c093863963863963913893893913913b6db6db6db7467bf5e84b09287030693893893893893ab031c31c49c31c49c49c49c49c49c49c49c49c23c31c31c09386389386386397031db6db6db6db9efdeaf4258493b80d8d1c51d51c51c51d51c51c51d51c91c51d51c51c91c51c91c51c51d51c51c51d51c51c51d51c91c91c61d61d61c0a38c3ac38a3a23943923a23a238a3ac38a3aa38a3aa38a3aa3923b238a3aa38a3aa38a3aa3b6db6db6db73dfaf425848728702fb
def A14 := i7 W R9 8 0x14e29e538a714f29c5392714f29c9392714f29c538a794e29c5392724e29c63cc714f09e638c798e29c9394788f09db6db6db6dfaf5a8460927601cda714ea9c538a754e89c53aa714f09c53a2714e29c538f053aa714ea9c53aa744e89d138a714e31c5f0a744ea3e13c4750e89db6db6db6e7bf528460927601eca714f49c538a714e29c53927a4e29c93d2714e29e938a714e49c938a718e2d853c2798e29c6394724f11e13b6db6db6dbf5e8500c124ec036f4e14e14eac0a70a70a70a70a736053c13853c13c1388270a70a70a72e05385386386397031c31db6db6db6db9f31faf4230493b80cf41906413c1904f04e209c2c8315904f04f04f04f04f04f08f08f04f08edb6db6db6dcf7ebd09f18249dc05369c29c29d5814e14e14e14e14e6c0a70a71e053853c13c1385385380a70c70c72e063863b6db6db6db73e2bf5e846092770186a714ea9c538a754e29c53aa744e29d538a784e29d138a714e89d13a2714e29c638ae14e89d47c2788ea1d13b6db6db6dcf7ebd08b124ec036f13913b13913913b13913a13a3e22762722762762746c44ec4e44e8b889d89d09f09c89c89d89c89c89c89c89c89c89d89c89c89d89d09d09f09c89d89d89c113913913923b07c13a13913b13923b07913913a13a13b6db6db6db73dfaf4e84b092870311
def D92 := i7 W R9 8 0x227227827227227227044e44e44eac2272278272272272272472272276db6db6db6e7bf5e84f8f124ee029313913a13913913a13a13822722722756113913a13913913913923c13913b6db6db6db73dfaf42747892770155a70a74a70a74a70a74a74a754c14e94e14e94e14e14e94e14e14e94e84e14e94e14f04e14e94e84f84e14e84e14e14e14e14e94e14e94e94e109d09d09c29c29c31d31c29d29d09d31c29d31d09e09d11d09d09db6db6db6db9efdbaf425849438182d38a794e29c53ca714e29e538a724e49c53ca714e49c538a794e29c538a714f29c9392714e31e63c2714e29e13a2724f09e13b6db6db6dbf6cbd096124ec03dd27127527127127527127127527427127527127827127427127527127527127527127527127527527084f84e84f84e24ea4e24ea4e24ea5849d49d09f09d09f09d09c49c49d41d43c49d09d43e09d41d09d43d09d43d41d43d09d43db6db6db6db9efd7a12c30494381a153853853ab029c29c29c29c29cd814e14e029c29c49c49c29c29c29cb814e14e029c29c31c31cb818edb6db6db6dcf8afd7a12c249dc06b6a754ea1953aa74fcb1d53a76c4ea9d372664bca9f13aa754e95953a4ec4f89d63aa758eb1c672c758e1fb23e4751ea3db6db6db6e7bf5e8460928601daa714f29c538a794e29d13a27c60a794e29d138a714f29c538a744e89c538c718c31c538a784f23d13a4790f09db6db6db6dfbc5e8460927601c0
def Z16 := i7 W R9 8 0xa714ea9c538a754e29c53aa724e29d538a724e29c938a714e29c53970538a754e49c9392714e29c63ac714e89c9392744e91db6db6db6e7bf5e84b0427601ec93893a93893893a93893893a93913893a93893913893913893a93893a938939582e012752712752722762722762712752712752712752712752722762722762722712712710f20c24e84e44e44ea0ea1e84ea1ea0ea1e84ea1edb6db6db6dcf7ebd0961e24a1c0ccaa754eb9953aa75bca3d53ad664ea9d672c657ca9d5b2a754ea9d53a4e64ec9d93aa751e6f87f28f51ea3d87a8f51edb6db6db73dfaf423c494300e7d38a794e29c53ca714e49c93e3053ca714e49c538a714e29e5392724e29c638f624e29c53c2724e49e43c276db6db6db7ef17a11e249d806d69c53ca714e29e538a724e29e5392724e29e538a714f29c538a724e49c538c71dc29e138c791e29c93a2790f09db6db6db6dfaf5a8478927601c2a714ea9c538a754e49c53aa714e49c5392714e29c538a754e49c9392714e29c638e614e89c9392750e89db6db6db6e7bf528478927601aca714f49c538a714e29c53927a4e29c93d2714e29e938a714e49c938a718e37853c2714e89d13927a0f09db6db6db6dfaf428078927601aca70a70a7560538538538538539b029c49c29c49c49c093853853863863d5031c31c6b36db6db6db73e63f5e84789277017c
def l10 := i7 W R9 8 0x53853853853853853893853893853853853863863b6db6db6db73e63f5e74b09277010ba714f49c538a714f29c538a724f49c538a7a4e29c53ca714e29c9392714e31c870a784e29d13947a8e49e13c276db6db6db7ebd09c2c249d8070a9c29c29d5814e14e14e14e14e6c0a70a7014e14e24e24e14e14e14e5c0a70a70a70c70c72e063b6db6db6db73e43f5e84b09277019ea72a70a72a70a70a72a70a72a70a72a70a70a72a70a70a72a71273271273271270a72a70a71270a71270a72a72a7014e14e54e14e14e54e24e24e24e64e44e68e24e64e14e14e28e68e14e44e24e24e44e44edb6db6db6dd29efd7a12c24a1c0bea4e24ea4e24e24ea4e24e24ea4e44e24ea4e24e44e24e44e24ea4ea4e049c49d49c49c49d49c89d89c89c49d49c49d49c49d49c49d49c89d89c49d49c89c49d49c49c61d43c49d09c89c89d09d09d09d43c49d49db6db6db6db9efd7a12c4c49438183d3953853953953b0e0a70a72a70a70a72a70a72a70a72a72a760c14e14e54e24e14e54e14e54e24e64e14e24e14e24e14e14e14e2e078029c29ca9c49c49c49c29c29ca9c31ca3ca3d7f053863947853913893893913943b6db6db6db73e3bf5e84b092870323a714ea9c538a754e29c53aa724e29d538a724e29c938a714e29c53aa714e29d5392724e49c538a718eb1c53a2724e49d13a276db6db6db8cfd7a12c249d807ba9c53aa714e29d538a714ea9c938a754e29c938a724e29c538a714ea9c538a754e49c9392714e29c63a8f14e89c9392744e89db6db6db6e7bf5684b0927601ee
def I54 := i7 W R9 8 0x538a794e29c53ca714e29e538a724e49c53ca714e49c538a794e29c538a714f29c9392714e31e6392714e29e1392724f09e13b6db6db6dbf74bd096124ec03dd4e14e14e14eac0a70a76cc14e14e14e14e14e6c0a70a70a71278270a70a70a70a72e053853863853863b6db6db6db73dfb85e84b0927701b5a714ed98538a794e29c9392714f29c538a794e29c53ca714e29c9392714e31e638a718e31e638a724e89e13c276db6db6db7eed6a12c249d8070a9c538a714e29c538a714e29c538c718edb6db6db6fdc2d42584933006dd3853853853ab029c29c29c29d5814e84e14e14e14e14e5c0a70c70a70c76db6db6db6e7bf76a5096124ee02ad4e29d538a714ea9c538a754e49c53aa714e49c53a2714e29c538a754e29c53aa724e49c938a714e31d638a744e49ca3a4744edb6db6db73dfaf4238493b00f744e44ec4e44e44ec4e44e84ed1889c89d89c89d9f113a13e13e13822762722762762766c44ecb889d89c89c89c89c89d5b213a13e13913913913b13913b139139139139239168274278272278276472276274274276db6db6db6e7bf5e84e961250e061d13913913913a13a13822722722756113913822742742736113913a13913913923c13913b6db6db6db73dfa94274b092770185
def G63 := i7 W R9 8 0x227427227227044e84e44e44eac22722742742756113913913913923a23913a13b6db6db6db6fd7ad427cb09277016a89c89c89c89c89c113913913913ab089c89c89e09c89c89c89c91c89c89db6db6db6db9efd4a13e58493b80aac9c49c49c093a13a13893893893a13a13ab049c49c49c49c51c49d09db6db6db6db7ebd0a03e58493b80a453853853853853893853893853853853863863b6db6db6db73e63f5e7cb0927700ff89c89e09c89c89c89e09c91db6db6db6db9f317a13e58493b8062d385385380a70a74270a70a70a70a70c70a74276db6db6db6dfaf427cf16124ee02054e29e938a714e29c538a724f49c538a7a4e29c53d2714e29c9392714e31c8f0a784e29d13a2724f09e13b6db6db6dbf5e84f16124ec03594e14e94e14e94e14e94e94edf829d31c29dbb053853a53a53b6e0a70a76bc24e14e94e14e24e84f84f84e029c29c29c29d29c29d29c29d29d29dab053853a53893893893853853863a63853a63863a63853a138938a3a13a13b6db6db6db73dfbb5e84b092870331
def K19 := i7 W R9 8 0x53853853ab029c29c29c053893893853853853a7029c29c29c31c31d3818edb6db6db6dcc7ebd0a02c249dc05669c29c29d5814e14e14e14e14e6c0a71270a7127127024e14e14e14e18e18e5c0c76db6db6db6e7cc7ebd091124ee02e34e29d538a714ea9c538a754e49c53aa714e49c5392714e29c538a754e29c53aa724e49c938a714e31c970a744e49c93a4744edb6db6db73dfaf4244493b00f753853853ab029c29c29c29c29cd814e24e14e24e24e049c29c29c29cb814e14e18edb6db6db6dcf98fd7a12c149dc05c69c53aa714e29d538a714ef58938a754e29c938a724e29c538a714ea9c538a754e49c9392714e29c63ac714e89c9392744e89db6db6db6e7bf5e84b0527601eea714e29c538a718edb6db6db73dfa942582933004cc4e44ef1889c89ddf113c13bb622722775c44ee99cf022722722733089cac72ce3889cac22733089c89c89c89d5f413c13a5e22722722733089ccc22722722724724d04f08e44e44e44e6a1139a8c0ec0edb6db6db6dcf7ebd09f2c24a1c0bb613913913913822722722722722756113913913a13913913923913913b6db6db6db6fde2f427cb09277014a
def Y29 := i7 W R9 8 0x538538538539b029c29c49c29c49c49c09385385385397029c29c29c31c31cb818edb6db6db6dcc92fd7a12c249dc05c69c53aa714e29d538a714ea9c93b2714ea9c5392714e49c538a714e29d538a714ea9c9392724e29c538c768e29d1392724e89d13b6db6db6dc97ebd096124ec03f34e14e14eac0a70a7127127024e14e24e14e14e14e9c0a70a70a70c70c7ca06386393e6db6db6db6e63f78bd096124ee02f94e14e14eac0a70a70a70a75605389389380a71271270a70a70a70a74e053853853863863a7031c31db6db6db6db98fd7ad4258493b80d553853853ab029c29c29c49c29c49c49c09385385385397029c29c29c31c31ea818edb6db6db6dcf98fd6212c249dc05c69c53aa714e29d538a714ea9c938a754e29c938a724e29c538a714ea9c538a754e49c9392714e29c63b0f14e89c9392744e89db6db6db6e7bf5884b0927601eea70a70a75605385389385389389381270a70a70a72e053853853863863bd60c70c726cdb6db6db6dcf98fd4a12c249dc05fa9c29cd814e14e029c29c053853853a13a13853853a13863863b6db6db6db74e7cc7ebcb092770132
def H39 := i7 W R9 8 0x93893893893893ab049e09c49c49c49c49c49c0938939b049c49c49c49e09c51c49c49db6db6db6db9efdf2f4258493b80c0c9c49c49c49c49c49c49c49c0938938938938939138938938a3b6db6db6db74e7bf5284b09277013393b13893a93893a93893a93893893a93913b13b1381272271272271278cc24ea4e24ea4e24ea4e24ea4e24ea4e24e24ea4e24e24ea4e44e44e24ea4e24ea4e44ec4e24ea4e24e28ec8e24e84e44e44e44ea8e24ea4e84e84edb6db6db6dcf7ebd0a02c24a1c0caa9c29c29d5814e14e029c29c29c29cd814e24e14e14e24e24e14e14e14e5c0a70a70a70c70c72e063b6db6db6db73e5bf5e84b0927701aa98f49e2b3fe75d29e53c4ea4ee3a53d2766d49e93ace94f29d374a794f49e93d47c8e55a63cc798f31ea3d2791f23db6db6db6dfaf4280b0928601d0a714e29c538a724f49c53927a4e29c53d2714e29e938a714e49c938a718e53853c2714e89d1392784f09db6db6db6dfa94280b0927601aca70a70a76605385385385389389381270a70a70a74e053853853863863b3031db6db6db6db96fd7a14058493b80b2d395814e5643e86c14e14f0b829c29e1305396814f078ac82c14e14f03849e03053bfe12774ce78053893b3e0a70a70a72b029dfb158fb829c29d63053853a661271271270a70a72d031df3168f7829c31ca3053863893893983983b6db6db6db73e63f5e84b092870343
def A22 := i7 W R9 8 0x54ea9e5b2a754f2ba3b2a78ad039db4a692ca9d53aa754eb5953aa791c8f947a8f54e798e317651ea3c3704e51ea3db6db6db6e7bf5284b0928601cfa714f29c5392724f8c14f29c5392714e29e538a714e29c53ca724e49c538c72dc49c538a784e49c93c2784edb6db6db6fde294258493b00dad392714f27893927c60a794e29c53ca714e29e538a714e49c938a718e59853c2718f23c5392744f09e13b6db6db6dbf52a1096124ec03554e14e14e14eac0a70a70a70a793c24e14e24e84e84e029c29c29c29cb814e18e14e18edb6db6db6dcf7ee54a12c249dc05fe9c9392714e29c538c718edb6db6db6fdca8425849330057c4e44e44e44e84e84e089c89c89d5844e84e44e44e48f04e44edb6db6db6dcf7ea509b2c249dc04c69c53aa714e29d53a2714ea9c53c2714e89c538a744e89d138a714e31caf0a744ea3e13c4750e89db6db6db6e7bf5284589276019693993893c7e1271273271273271273271271273271272278ec24e64e64e049e03093893893893993893993893893893893993913913b138938938939938939a38938938938a39a3a13913893893913913b6db6db6db74e7bf5e84b0928702ec
def I78 := i7 W R9 8 0x670ce19c338670ce19c33a4748e91db6db6db6dfb15eb509626600cfa72c70a72c72c79dc14e14e51e14e14e58e14e360d8049c29cb1c29cb1c49e91c29c49c29c49c29c29c29cb1c29ca3ca3e73053853947853853947893893893853853963863963963cde0a70c72c70a70c71271272472476db6db6db6e7ce7ebd0961250e06474e29d538a714ea9c538a754e49c53aa714e49c5392714e29c538a754e29c53aa724e49c938a714e31d638a744e49c93a2744edb6db6db735faf4258493b00f7538a754e29c53aa714e29d5392714ea9c5392714e49c538a714e29d538a714ea9c9392724e29c538c758e29d1392724e91d13b6db6db6dcf7ebd092124ec03dd4e29d538a714ea9c538a73612714ea9c5392714e49c538a714e29d538a714ea9c9392724e29c538c758e29c6392724e89d13b6db6db6dcf7ebd0960c4ec03d94e14e94e14e94e14e94e94f33829cac2b0053a53853a53a53cc64270a74a70a78270a76bc84ed1829ccc42733029c29c29c29d29c29d29c29d29d29d3b053a53853a53a53a4e4274274270a70a70c731c14e91e84e91e14e91e84e91f04f08e84e84edb6db6db6dcf7ebd4a12c24a1c0dee9cd829e538a794e29e538a724e49c53ca714ecc24e29c53ca714e29c538a794e49c938a718e61863c8f14e29e13a2724f09e13b6db6db6dbf5aa5096124ec03eb4e29e538a724e29e5392724f89c53ca714e29e538a714f29c538a724e49c538c72fc29e138c791e29c93a2784f09db6db6db6dfaf5084b0927601cd
def g42 := i7 W R9 8 0x29c538a714e29c93e2714e29d538a714e29c53e2714e29c93927c4e29c538a718e678538a724e89d13a276db6db6db94fde2f2c249d806b29ca9c29ca9c29c29ca9c29ca9ca9c053853953853953893993893853953853893853893853953853953953d2e0a70a70a70a72a70a70a72a71271270a72a72272c71270a70a70c72c70a72271271272272276db6db6db6ea4f7ebd0961250e05f34e29d538a714ea9c538a754e49c53aa714e49c5392714e29c538a754e29c53aa724e49c938a714e31d638a744e49c93a2744edb6db6db73dfaf4250493b00f753a53853a53853a53a5380a70a74a70a74c70a74a72276270a74a70a72270a74a72272276270a74a70a74a70a74a70a70a74a70a70a74a70a74a70a74a72272274274c70a74a70a70c74c70a74270c74c74c7a3c14e94e48e44e84e84edb6db6db6dcf7ebd6a12c24a1c0d37386768e19c33a670ce19e8b0670ce99c3386768e19c338a70ce99c338a714e29c338a744ed1c3386728ed1d13a470ce51da3a4714edb6db6db73dfb45e84b13b0101e70ce19c338670ce51ca39476db6db6db9efd8af425899802e663ca799d31e53cc684cefa53b6ea4f49e53b3694f29d6f4a794e9fa53ca7a4f49e63cc732d31e63cc7a0d29ea3d4791f23db6db6db6dfaf5a84b0928601e6ce19e7f0670cf91c338670ce19f2386724e49c938678ce49c938678ce19d23e4784f11c33a47c8f09f2386788e49db6db6db6dfb45eb509627601cc
def g61 := i7 W R9 8 0x15daab546a6d49a874f69ad2fa4346e8bd119e738669cc998f3165ecbb95729e51c9191321640c7f8eb1b614c2183b05607c079b6db6db6e7bf5e84b0929601f1a72b0ac014e54e14e54e54f5b829c29ca9c29c29ca9c29ca9c49cc9c49c29cc9c29c49c29c49c29ca9c29ca9ca9eb3053853853853953853853953893893853953863963963d5e1270a70a70c72c70a72271271272272276db6db6db6eacf7ebd0961250e06474e29d538a714ea9c538a754e49c53aa714e49c5392714e29c538a754e29c53aa724e49c938a714e31d638a744e49c93a2744edb6db6db73dfae4258493b00f7538a754e29c53aa714e29d5392714ea9c5392714e49c538a714e29d538a714ea9c9392724e29c538c758e29d1392724e89d13b6db6db6dcf7ebd095124ec03dd4e29d5829c53aa714e29d5392714ec9c5392714e49c538a714e29d538a714ea9c9392724e29c538c758e29d1392724e89d13b6db6db6dcf7ebd096104ec03d94e56258029d29c29d29c29c29d29c29d29c29d29c49d49c29d29c29c49c49d49d49ea7053a53853893853a53853a53853853a53853a53853a53853853a53893893893a47853a538538639ae12748f0a74a70a74271271274274276db6db6db6e7bf78bd0961250e06794e29cd38a714e69c538a714e29cd38a714e29c93b2714e29c538a714e29cd392724ec9c538a714e29c538c738e89c9392724edb6db6db73e53f5e58493b00f748f94f2da53ca798d0b9e3527a7d29dc74a7a4f29e53ae694f29e53ca750d49e93c8f39c69a47ca791f23e47d0f91f23db6db6db6dfbc5e84b0928601db
def X : List (List (List (G8 × Nat))) := [[T32, s89, r59, X19, A44, Q51, X60, y63, m73, A14, D92, Z16, l10, I54, G63, K19],
 [Y29, H39, A22, I78, g42, g61]]
def V6 : List (List (List G8)) := n8 X
def P : G8 × Nat → Bool := e5 T V6 l3
set_option maxHeartbeats 0 in
theorem H62 : T32.all P ∧ s89.all P ∧ r59.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem M6 : X19.all P ∧ A44.all P ∧ Q51.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem f7 : X60.all P ∧ y63.all P ∧ m73.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem Q1 : A14.all P ∧ D92.all P ∧ Z16.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem B79 : l10.all P ∧ I54.all P ∧ G63.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem j58 : K19.all P ∧ Y29.all P ∧ H39.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem N51 : A22.all P ∧ I78.all P ∧ g42.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem A57 : g61.all P := by decide +kernel
theorem x8 : X.all (fun f7 => f7.all (fun M6 => M6.all P)) = true := by
 simp only [X, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, H62, M6, f7, Q1, B79, j58, N51, A57]
def J2 : Nat := 0xafcd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem e7 : U7 (mkD T) ((J6 X).map Prod.fst) ((f6 B).filter (fun k => Nat.ble k.2.2 p4)) J2 = true := by decide +kernel
theorem Z52 (C : PEqualNP.CircuitLowerBounds.Circuit) (w2 : PEqualNP.MetaComplexity.FanInTwo C)
  (hs : C.size ≤ 11) (N9 : PEqualNP.NotBracket.notCount C ≤ 2)
  (I0 : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (3699127583935688944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) : False :=
 O76 T B p4 (by decide +kernel) (by decide +kernel) (by decide +kernel) X V6 rfl l3 x8 J2 e7
  C w2 hs N9 I0
end U
end PEqualNP.Outside.L_meta_139320_aux
theorem PEqualNP.Outside.L_meta_139320 :
  ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
    C.size = 11 ∧ PEqualNP.NotBracket.notCount C ≤ 2 ∧
    ∀ x : Fin 6 → Bool,
      C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (3699127583935688944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x) := by
  rintro ⟨C, w2, _, z2, hnot, I0⟩
  exact PEqualNP.Outside.L_meta_139320_aux.U.Z52 C w2 (Nat.le_of_eq z2) hnot I0
