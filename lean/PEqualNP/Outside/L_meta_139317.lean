import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_139317_aux
namespace G4
def s6 (c u v : Bool) : Bool := cond c (u || v) (u && v)
def o6 : Bool → Nat
 | true => 1
 | false => 0
theorem N3 (c u v : Bool) : s6 c u v = s6 c v u := by
 cases c <;> cases u <;> cases v <;> rfl
theorem w71 {c u y1 v : Bool} (h : s6 c u v ≠ s6 c y1 v) :
  s6 c u v = u ∧ s6 c y1 v = y1 ∧ v = !c := by
 cases c <;> cases u <;> cases y1 <;> cases v <;> simp_all [s6]
theorem Q70 {c u v y1 b9 : Bool} (h1 : s6 c u v = true) (h2 : s6 c y1 b9 = false) :
  (u = true ∧ y1 = false) ∨ (v = true ∧ b9 = false) := by
 cases c <;> cases u <;> cases v <;> cases y1 <;> cases b9 <;> simp_all [s6]
theorem h9 {u v : Bool} (h : u ≠ v) : (!u) ≠ (!v) := by
 cases u <;> cases v <;> simp_all
def X4 {W : Type} [DecidableEq W] (k : Bool) (w : W) (X : Finset W) : Finset W := cond k X (X.erase w)
theorem z5 {W : Type} [DecidableEq W] {k : Bool} {w v : W} {X : Finset W} :
  v ∈ X4 k w X ↔ v ∈ X ∧ (v = w → k = true) := by
 cases k
 ·simp only [X4, Bool.cond_false, Finset.mem_erase]
  constructor
  ·rintro ⟨h1, h2⟩
   exact ⟨h2, fun h => absurd h h1⟩
  ·rintro ⟨h1, h2⟩
   exact ⟨fun h => Bool.false_ne_true (h2 h), h1⟩
 ·simp [X4]
theorem p4 {W : Type} [DecidableEq W] (k : Bool) {w : W} {X : Finset W} (h : w ∈ X) :
  (X4 k w X).card + 1 = X.card + o6 k := by
 cases k
 ·simp only [X4, Bool.cond_false, o6, Finset.card_erase_add_one h, Nat.add_zero]
 ·simp only [X4, Bool.cond_true, o6]
theorem Z9 {W : Type} [DecidableEq W] (X : Finset W) (w : W) : X.card ≤ (X.erase w).card + 1 := by
 by_cases h : w ∈ X
 ·exact (Finset.card_erase_add_one h).ge
 ·rw [Finset.erase_eq_of_notMem h]
  omega
section z33
variable {W P : Type} [DecidableEq W] (ev : W → P → Bool) (i1 : P → Bool)
def L5 (S : Finset W) (w : W) (x q : P) : Prop :=
 i1 x ≠ i1 q ∧ ev w x ≠ ev w q ∧ ∀ v ∈ S, v ≠ w → ev v x = ev v q
def L8 (S : Finset W) (w : W) (x : P) : Prop := ∃ q, L5 ev i1 S w x q
def A9 (S : Finset W) (i j : W) : Prop :=
  i ≠ j ∧ ∃ x y, L8 ev i1 S i x ∧ L8 ev i1 S j x ∧ L8 ev i1 S i y ∧ L8 ev i1 S j y ∧
    (ev i x ≠ ev i y ∨ ev j x ≠ ev j y)
def l5 (S : Finset W) (w : W) : Prop :=
 ∃ x y, L8 ev i1 S w x ∧ L8 ev i1 S w y ∧ i1 x = i1 y ∧ ev w x ≠ ev w y
def S5 (S C : Finset W) (β : Bool) : Prop :=
 C ⊆ S ∧ (∀ i ∈ C, ∀ j ∈ C, i ≠ j → A9 ev i1 S i j) ∧ (β = true → ∀ i ∈ C, l5 ev i1 S i)
def Sep (S : Finset W) : Prop := ∀ x q, i1 x ≠ i1 q → ∃ w ∈ S, ev w x ≠ ev w q
def Z7 (ok : W → Prop) (S S' : Finset W) : Prop :=
 ∃ a z k, a ∈ S ∧ z ∉ S ∧ ok z ∧ (∀ x, ev z x = !ev a x) ∧ S' = insert z (X4 k a S)
def k2 (ok : W → Prop) (S S' : Finset W) : Prop :=
  ∃ a d g c r9 D9, a ∈ S ∧ d ∈ S ∧ a ≠ d ∧ g ∉ S ∧ ok g ∧ (∀ x, ev g x = s6 c (ev a x) (ev d x)) ∧
    S' = insert g (X4 D9 d (X4 r9 a S))
def Closed (ok : W → Prop) (H8 : W) (Q : Finset W → Nat → Nat → Prop) : Prop :=
  (∀ b t, Q {H8} b t) ∧ (∀ S S' b t, Z7 ev ok S S' → Q S' b t → Q S b (t + 1)) ∧
    (∀ S S' b t, k2 ev ok S S' → Q S' b t → Q S (b + 1) t)
def G6 (ok : W → Prop) (H8 : W) (S : Finset W) (b t : Nat) : Prop :=
 ∀ Q, Closed ev ok H8 Q → Q S b t
def W4 (S S' : Finset W) (w w' : W) : Prop :=
  (∀ x, L8 ev i1 S w x → L8 ev i1 S' w' x) ∧
    (∀ x y, L8 ev i1 S w x → L8 ev i1 S w y → ev w x ≠ ev w y → ev w' x ≠ ev w' y)
theorem m6 {S S' : Finset W} {i j i' J4 : W} (h : A9 ev i1 S i j) (hi : W4 ev i1 S S' i i')
  (hj : W4 ev i1 S S' j J4) (t6 : i' ≠ J4) : A9 ev i1 S' i' J4 := by
 obtain ⟨-, x, y, h1, h2, o8, U4, h5⟩ := h
 refine ⟨t6, x, y, hi.1 x h1, hj.1 x h2, hi.1 y o8, hj.1 y U4, ?_⟩
 rcases h5 with h5 | h5
 ·exact Or.inl (hi.2 x y h1 o8 h5)
 ·exact Or.inr (hj.2 x y h2 U4 h5)
theorem r50 {S : Finset W} {i j : W} (h : A9 ev i1 S i j) : A9 ev i1 S j i := by
 obtain ⟨t6, x, y, h1, h2, o8, U4, h5⟩ := h
 exact ⟨Ne.symm t6, x, y, h2, h1, U4, o8, h5.symm⟩
theorem i6 {S S' : Finset W} {w w' : W} (h : l5 ev i1 S w) (hw : W4 ev i1 S S' w w') :
  l5 ev i1 S' w' := by
 obtain ⟨x, y, h1, h2, o8, U4⟩ := h
 exact ⟨x, y, hw.1 x h1, hw.1 y h2, o8, hw.2 x y h1 h2 U4⟩
theorem F9 {S S' C D : Finset W} {β : Bool} (h : S5 ev i1 S C β) (hD : D ⊆ C)
  (M4 : ∀ w ∈ D, w ∈ S' ∧ W4 ev i1 S S' w w) : S5 ev i1 S' D β := by
 refine ⟨fun w hw => (M4 w hw).1, fun i hi j hj hij => ?_, fun hb i hi => ?_⟩
 ·exact m6 ev i1 (h.2.1 i (hD hi) j (hD hj) hij) (M4 i hi).2 (M4 j hj).2 hij
 ·exact i6 ev i1 (h.2.2 hb i (hD hi)) (M4 i hi).2
theorem w6 {S S' C D : Finset W} {β : Bool} {e g : W} (h : S5 ev i1 S C β) (hD : D ⊆ C)
  (M4 : ∀ w ∈ D, w ∈ S' ∧ W4 ev i1 S S' w w) (he : e ∈ C) (P45 : e ∉ D) (hg : g ∈ S')
  (X8 : g ∉ D) (J0 : W4 ev i1 S S' e g) : S5 ev i1 S' (insert g D) β := by
 refine ⟨?_, ?_, ?_⟩
 ·intro w hw
  rcases Finset.mem_insert.1 hw with h1 | hw
  ·exact h1 ▸ hg
  ·exact (M4 w hw).1
 ·intro i c34 j S24 hij
  rcases Finset.mem_insert.1 c34 with h1 | hi <;> rcases Finset.mem_insert.1 S24 with h2 | hj
  ·exact absurd (h1.trans h2.symm) hij
  ·rw [h1] at hij ⊢
   exact m6 ev i1 (h.2.1 e he j (hD hj) (fun o8 => P45 (o8 ▸ hj))) J0 (M4 j hj).2 hij
  ·rw [h2] at hij ⊢
   exact m6 ev i1 (h.2.1 i (hD hi) e he (fun o8 => P45 (o8 ▸ hi))) (M4 i hi).2 J0 hij
  ·exact m6 ev i1 (h.2.1 i (hD hi) j (hD hj) hij) (M4 i hi).2 (M4 j hj).2 hij
 ·intro hb i hi
  rcases Finset.mem_insert.1 hi with h1 | hi
  ·subst h1
   exact i6 ev i1 (h.2.2 hb e he) J0
  ·exact i6 ev i1 (h.2.2 hb i (hD hi)) (M4 i hi).2
theorem s49 {S S' : Finset W} {a d g u : W} {c : Bool}
  (hg : ∀ x, ev g x = s6 c (ev a x) (ev d x)) (X9 : ∀ v ∈ S', v ≠ g → v ∈ S)
  (ha : a ∈ S) (hd : d ∈ S) (u8 : u ≠ a) (U96 : u ≠ d) : W4 ev i1 S S' u u := by
 refine ⟨fun x ⟨q, h1, h2, o8⟩ => ⟨q, h1, h2, fun v hv U6 => ?_⟩, fun x y _ _ h => h⟩
 by_cases a7 : v = g
 ·subst a7
  rw [hg, hg, o8 a ha (Ne.symm u8), o8 d hd (Ne.symm U96)]
 ·exact o8 v (X9 v hv a7) U6
theorem V4 {S S' : Finset W} {a d g : W} {c : Bool}
  (hg : ∀ x, ev g x = s6 c (ev a x) (ev d x)) (hd : d ∈ S) (a4 : d ≠ a)
  (X9 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a) (C7 : Sep ev i1 S') :
  ∀ x q, L5 ev i1 S a x q → L5 ev i1 S' g x q ∧ ev g x = ev a x ∧ ev g q = ev a q ∧ ev d x = !c := by
 intro x q ⟨h1, h2, o8⟩
 have J6 : ev d x = ev d q := o8 d hd a4
 have t3 : ev g x ≠ ev g q := by
  obtain ⟨w, hw, t6⟩ := C7 x q h1
  by_cases B0 : w = g
  ·exact B0 ▸ t6
  ·exact absurd (o8 w (X9 w hw B0).1 (X9 w hw B0).2) t6
 rw [hg, hg, J6] at t3
 obtain ⟨e1, e2, N0⟩ := w71 t3
 refine ⟨⟨h1, ?_, fun v hv a7 => o8 v (X9 v hv a7).1 (X9 v hv a7).2⟩, ?_, ?_, ?_⟩
 ·rw [hg, hg, J6]; exact t3
 ·rw [hg, J6]; exact e1
 ·rw [hg]; exact e2
 ·rw [J6]; exact N0
theorem R1 {S S' : Finset W} {a d g : W} {c : Bool}
  (hg : ∀ x, ev g x = s6 c (ev a x) (ev d x)) (hd : d ∈ S) (a4 : d ≠ a)
  (X9 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a) (C7 : Sep ev i1 S') : W4 ev i1 S S' a g := by
 have H := V4 ev i1 hg hd a4 X9 C7
 refine ⟨fun x ⟨q, hq⟩ => ⟨q, (H x q hq).1⟩, fun x y ⟨q, hq⟩ ⟨r, E1⟩ t6 => ?_⟩
 rw [(H x q hq).2.1, (H y r E1).2.1]
 exact t6
theorem h87 {S S' : Finset W} {a d g : W} {c : Bool}
  (hg : ∀ x, ev g x = s6 c (ev a x) (ev d x)) (ha : a ∈ S) (hd : d ∈ S) (H5 : a ≠ d)
  (X9 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a ∧ v ≠ d) (C7 : Sep ev i1 S') : ¬ A9 ev i1 S a d := by
 have l85 := V4 ev i1 hg hd (Ne.symm H5) (fun v hv a7 => ⟨(X9 v hv a7).1, (X9 v hv a7).2.1⟩) C7
 have hg' : ∀ x, ev g x = s6 c (ev d x) (ev a x) := fun x => by rw [hg, N3]
 have n26 := V4 ev i1 hg' ha H5 (fun v hv a7 => ⟨(X9 v hv a7).1, (X9 v hv a7).2.2⟩) C7
 rintro ⟨-, x, y, ⟨V6, s1⟩, ⟨q5, s2⟩, ⟨j1, Q0⟩, ⟨l37, k7⟩, h5⟩
 have e1 := (l85 x V6 s1).2.2.2
 have e2 := (n26 x q5 s2).2.2.2
 have N0 := (l85 y j1 Q0).2.2.2
 have P1 := (n26 y l37 k7).2.2.2
 rcases h5 with h5 | h5
 ·exact h5 (e2.trans P1.symm)
 ·exact h5 (e1.trans N0.symm)
theorem J11 {S S' : Finset W} {a z u : W} (B8 : ∀ x, ev z x = !ev a x)
  (X9 : ∀ v ∈ S', v ≠ z → v ∈ S) (ha : a ∈ S) (u8 : u ≠ a) : W4 ev i1 S S' u u := by
 refine ⟨fun x ⟨q, h1, h2, o8⟩ => ⟨q, h1, h2, fun v hv U6 => ?_⟩, fun x y _ _ h => h⟩
 by_cases x3 : v = z
 ·subst x3
  rw [B8, B8, o8 a ha (Ne.symm u8)]
 ·exact o8 v (X9 v hv x3) U6
theorem H55 {S S' : Finset W} {a z : W} (B8 : ∀ x, ev z x = !ev a x)
  (X9 : ∀ v ∈ S', v ≠ z → v ∈ S ∧ v ≠ a) : W4 ev i1 S S' a z := by
 refine ⟨fun x ⟨q, h1, h2, o8⟩ => ⟨q, h1, ?_, fun v hv x3 => o8 v (X9 v hv x3).1 (X9 v hv x3).2⟩,
  fun x y _ _ h => ?_⟩
 ·rw [B8, B8]; exact h9 h2
 ·rw [B8, B8]; exact h9 h
theorem E27 {S S' C : Finset W} {a d g : W} {c r9 D9 β : Bool}
  (hg : ∀ x, ev g x = s6 c (ev a x) (ev d x)) (ha : a ∈ S) (hd : d ∈ S) (H5 : a ≠ d) (T3 : g ∉ S)
  (O8 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ (v = a → r9 = true) ∧ (v = d → D9 = true))
  (u0 : ∀ v ∈ S, v ≠ a → v ≠ d → v ∈ S') (o0 : g ∈ S')
  (C7 : Sep ev i1 S') (hC : S5 ev i1 S C β) :
  ∃ C', S5 ev i1 S' C' β ∧ C.card ≤ C'.card + o6 r9 + o6 D9 := by
 have D6 : (C.erase a).erase d ⊆ C := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
 have X8 : g ∉ (C.erase a).erase d := fun h => T3 (hC.1 (D6 h))
 have tail : ∀ w ∈ (C.erase a).erase d, w ∈ S' ∧ W4 ev i1 S S' w w := by
  intro w hw
  obtain ⟨o66, hw⟩ := Finset.mem_erase.1 hw
  obtain ⟨V2, hw⟩ := Finset.mem_erase.1 hw
  exact ⟨u0 w (hC.1 hw) V2 o66, s49 ev i1 hg (fun v hv a7 => (O8 v hv a7).1) ha hd V2 o66⟩
 have hg' : ∀ x, ev g x = s6 c (ev d x) (ev a x) := fun x => by rw [hg, N3]
 have a60 := Z9 (C.erase a) d
 have r55 := Z9 C a
 have J2 := Finset.card_insert_of_notMem X8
 have V82 : a ∉ (C.erase a).erase d := fun h => Finset.notMem_erase a C (Finset.mem_of_mem_erase h)
 have N54 : d ∉ (C.erase a).erase d := Finset.notMem_erase d _
 cases r9 <;> cases D9
 ·have I8 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a := fun v hv a7 =>
   ⟨(O8 v hv a7).1, fun h => Bool.false_ne_true ((O8 v hv a7).2.1 h)⟩
  have J3 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ d := fun v hv a7 =>
   ⟨(O8 v hv a7).1, fun h => Bool.false_ne_true ((O8 v hv a7).2.2 h)⟩
  have m0 := R1 ev i1 hg hd (Ne.symm H5) I8 C7
  have TD := R1 ev i1 hg' ha H5 J3 C7
  by_cases w4 : a ∈ C
  ·have u5 : d ∉ C := fun u5 => h87 ev i1 hg ha hd H5
    (fun v hv a7 => ⟨(I8 v hv a7).1, (I8 v hv a7).2, (J3 v hv a7).2⟩) C7 (hC.2.1 a w4 d u5 H5)
   refine ⟨_, w6 ev i1 hC D6 tail w4 V82 o0 X8 m0, ?_⟩
   rw [Finset.erase_eq_of_notMem (fun h => u5 (Finset.mem_of_mem_erase h))] at J2 ⊢
   simp only [o6]
   omega
  ·by_cases u5 : d ∈ C
   ·refine ⟨_, w6 ev i1 hC D6 tail u5 N54 o0 X8 TD, ?_⟩
    rw [Finset.erase_eq_of_notMem w4] at J2 a60 ⊢
    simp only [o6]
    omega
   ·refine ⟨_, F9 ev i1 hC D6 tail, ?_⟩
    rw [Finset.erase_eq_of_notMem w4, Finset.erase_eq_of_notMem u5]
    simp only [o6]
    omega
 ·have I8 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a := fun v hv a7 =>
   ⟨(O8 v hv a7).1, fun h => Bool.false_ne_true ((O8 v hv a7).2.1 h)⟩
  have m0 := R1 ev i1 hg hd (Ne.symm H5) I8 C7
  by_cases w4 : a ∈ C
  ·refine ⟨_, w6 ev i1 hC D6 tail w4 V82 o0 X8 m0, ?_⟩
   simp only [o6]
   omega
  ·refine ⟨_, F9 ev i1 hC D6 tail, ?_⟩
   rw [Finset.erase_eq_of_notMem w4] at a60 ⊢
   simp only [o6]
   omega
 ·have J3 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ d := fun v hv a7 =>
   ⟨(O8 v hv a7).1, fun h => Bool.false_ne_true ((O8 v hv a7).2.2 h)⟩
  have TD := R1 ev i1 hg' ha H5 J3 C7
  by_cases u5 : d ∈ C
  ·refine ⟨_, w6 ev i1 hC D6 tail u5 N54 o0 X8 TD, ?_⟩
   simp only [o6]
   omega
  ·refine ⟨_, F9 ev i1 hC D6 tail, ?_⟩
   rw [Finset.erase_eq_of_notMem (fun h => u5 (Finset.mem_of_mem_erase h))]
   simp only [o6]
   omega
 ·refine ⟨_, F9 ev i1 hC D6 tail, ?_⟩
  simp only [o6]
  omega
theorem N26 {S S' C : Finset W} {a z : W} {k β : Bool}
  (B8 : ∀ x, ev z x = !ev a x) (ha : a ∈ S) (Z0 : z ∉ S)
  (O8 : ∀ v ∈ S', v ≠ z → v ∈ S ∧ (v = a → k = true))
  (u0 : ∀ v ∈ S, v ≠ a → v ∈ S') (p52 : z ∈ S') (hC : S5 ev i1 S C β) :
  ∃ C', S5 ev i1 S' C' β ∧ C.card ≤ C'.card + o6 k := by
 have D6 : C.erase a ⊆ C := Finset.erase_subset _ _
 have B38 : z ∉ C.erase a := fun h => Z0 (hC.1 (D6 h))
 have tail : ∀ w ∈ C.erase a, w ∈ S' ∧ W4 ev i1 S S' w w := by
  intro w hw
  obtain ⟨V2, hw⟩ := Finset.mem_erase.1 hw
  exact ⟨u0 w (hC.1 hw) V2, J11 ev i1 B8 (fun v hv x3 => (O8 v hv x3).1) ha V2⟩
 have r55 := Z9 C a
 have J2 := Finset.card_insert_of_notMem B38
 cases k
 ·have I8 : ∀ v ∈ S', v ≠ z → v ∈ S ∧ v ≠ a := fun v hv x3 =>
   ⟨(O8 v hv x3).1, fun h => Bool.false_ne_true ((O8 v hv x3).2 h)⟩
  by_cases w4 : a ∈ C
  ·refine ⟨_, w6 ev i1 hC D6 tail w4 (Finset.notMem_erase a C) p52 B38
    (H55 ev i1 B8 I8), ?_⟩
   simp only [o6]
   omega
  ·refine ⟨_, F9 ev i1 hC D6 tail, ?_⟩
   rw [Finset.erase_eq_of_notMem w4]
   simp only [o6]
   omega
 ·refine ⟨_, F9 ev i1 hC D6 tail, ?_⟩
  simp only [o6]
  omega
def Bound (S : Finset W) (b : Nat) : Prop :=
 Sep ev i1 S ∧ ∀ C β, S5 ev i1 S C β → S.card + C.card + o6 β ≤ b + 2
theorem N65 (H8 : W) (V8 : ∀ x, ev H8 x = i1 x) (b : Nat) : Bound ev i1 {H8} b := by
 refine ⟨fun x q i7 => ⟨H8, Finset.mem_singleton_self _, by rw [V8, V8]; exact i7⟩, fun C β hC => ?_⟩
 have h1 : C.card ≤ 1 := by
  have := Finset.card_le_card hC.1
  rwa [Finset.card_singleton] at this
 rw [Finset.card_singleton]
 cases β
 ·simp only [o6]
  omega
 ·have m3 : C = ∅ := by
   rw [Finset.eq_empty_iff_forall_notMem]
   intro i hi
   have z24 := Finset.mem_singleton.1 (hC.1 hi)
   obtain ⟨x, y, -, -, l2, t6⟩ := hC.2.2 rfl i hi
   rw [z24, V8, V8] at t6
   exact t6 l2
  subst m3
  simp only [o6, Finset.card_empty]
  omega
theorem X96 (ok : W → Prop) {S S' : Finset W} {b : Nat} (hs : Z7 ev ok S S')
    (h : Bound ev i1 S' b) : Bound ev i1 S b := by
  obtain ⟨a, z, k, ha, Z0, -, B8, rfl⟩ := hs
  obtain ⟨C7, v3⟩ := h
  have p43 : z ∉ X4 k a S := fun h => Z0 (z5.1 h).1
  have I4 := Finset.card_insert_of_notMem p43
  have I7 := p4 k ha
  refine ⟨fun x q i7 => ?_, fun C β hC => ?_⟩
  · obtain ⟨w, hw, t6⟩ := C7 x q i7
    rcases Finset.mem_insert.1 hw with h1 | hw
    · subst h1
      exact ⟨a, ha, fun h2 => t6 (by rw [B8, B8, h2])⟩
    · exact ⟨w, (z5.1 hw).1, t6⟩
  · obtain ⟨C', S7, hle⟩ := N26 ev i1 B8 ha Z0
      (fun v hv x3 => by
        rcases Finset.mem_insert.1 hv with h1 | hv
        · exact absurd h1 x3
        · exact z5.1 hv)
      (fun v hv S6 => Finset.mem_insert_of_mem (z5.2 ⟨hv, fun h => absurd h S6⟩))
      (Finset.mem_insert_self _ _) hC
    have := v3 C' β S7
    omega
theorem E29 (ok : W → Prop) {S S' : Finset W} {b : Nat} (hs : k2 ev ok S S')
    (h : Bound ev i1 S' b) : Bound ev i1 S (b + 1) := by
  obtain ⟨a, d, g, c, r9, D9, ha, hd, H5, T3, -, hg, rfl⟩ := hs
  obtain ⟨C7, v3⟩ := h
  have hd' : d ∈ X4 r9 a S := z5.2 ⟨hd, fun h => absurd h (Ne.symm H5)⟩
  have w66 : g ∉ X4 D9 d (X4 r9 a S) := fun h => T3 (z5.1 (z5.1 h).1).1
  have I4 := Finset.card_insert_of_notMem w66
  have I7 := p4 D9 hd'
  have E73 := p4 r9 ha
  refine ⟨fun x q i7 => ?_, fun C β hC => ?_⟩
  · obtain ⟨w, hw, t6⟩ := C7 x q i7
    rcases Finset.mem_insert.1 hw with h1 | hw
    · subst h1
      by_cases e1 : ev a x = ev a q
      · by_cases e2 : ev d x = ev d q
        · exact (t6 (by rw [hg, hg, e1, e2])).elim
        · exact ⟨d, hd, e2⟩
      · exact ⟨a, ha, e1⟩
    · exact ⟨w, (z5.1 (z5.1 hw).1).1, t6⟩
  · obtain ⟨C', S7, hle⟩ := E27 ev i1 hg ha hd H5 T3
      (fun v hv a7 => by
        rcases Finset.mem_insert.1 hv with h1 | hv
        · exact absurd h1 a7
        · have h2 := z5.1 hv
          have o8 := z5.1 h2.1
          exact ⟨o8.1, o8.2, h2.2⟩)
      (fun v hv S6 d60 => Finset.mem_insert_of_mem
        (z5.2 ⟨z5.2 ⟨hv, fun h => absurd h S6⟩, fun h => absurd h d60⟩))
      (Finset.mem_insert_self _ _) C7 hC
    have := v3 C' β S7
    omega
theorem J5 (ok : W → Prop) (H8 : W) (V8 : ∀ x, ev H8 x = i1 x) {S : Finset W} {b t : Nat}
    (h : G6 ev ok H8 S b t) : Bound ev i1 S b :=
  h (fun S b _ => Bound ev i1 S b)
    ⟨fun b _ => N65 ev i1 H8 V8 b, fun _ _ _ _ hs h => X96 ev i1 ok hs h,
      fun _ _ _ _ hs h => E29 ev i1 ok hs h⟩
def w50 (S : Finset W) : Prop := ∀ x q, i1 x = true → i1 q = false → ∃ w ∈ S, ev w x = true ∧ ev w q = false
theorem j92 (ok : W → Prop) (H8 : W) (V8 : ∀ x, ev H8 x = i1 x) {S : Finset W} {b : Nat}
  (h : G6 ev ok H8 S b 0) : w50 ev i1 S := by
 refine h (fun S _ t => t = 0 → w50 ev i1 S) ⟨?_, ?_, ?_⟩ rfl
 ·intro _ _ _ x q hx hq
  exact ⟨H8, Finset.mem_singleton_self _, by rw [V8]; exact hx, by rw [V8]; exact hq⟩
 ·intro _ _ _ t _ _ m3
  exact absurd m3 (Nat.succ_ne_zero t)
 ·intro S S' _ _ hs P2 m3 x q hx hq
  obtain ⟨a, d, g, c, r9, D9, ha, hd, -, -, -, hg, rfl⟩ := hs
  obtain ⟨w, hw, h1, h2⟩ := P2 m3 x q hx hq
  rcases Finset.mem_insert.1 hw with e | hw
  ·rw [e, hg] at h1 h2
   rcases Q70 h1 h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
   ·exact ⟨a, ha, e1, e2⟩
   ·exact ⟨d, hd, e1, e2⟩
  ·exact ⟨w, (z5.1 (z5.1 hw).1).1, h1, h2⟩
end z33
end G4
namespace G4
def y6 : Nat := 18446744073709551615
theorem F8 : y6 = 2 ^ 64 - 1 := by decide
theorem S3 (i : Nat) : y6.testBit i = decide (i < 64) := by
 rw [F8]
 exact Nat.testBit_two_pow_sub_one 64 i
def V9 (v r : Nat) : Nat := if v.testBit r then v ^^^ y6 else v
theorem O0 {v r q : Nat} (hq : q < 64) : (V9 v r).testBit q = true ↔ v.testBit q ≠ v.testBit r := by
 unfold V9
 by_cases h : v.testBit r
 ·simp [h, Nat.testBit_xor, S3, hq]
 ·simp [h]
def notM (c : Nat) : Nat := y6 ^^^ (c &&& y6)
theorem A58 (c q : Nat) : (notM c).testBit q = true ↔ q < 64 ∧ c.testBit q = false := by
 unfold notM
 by_cases hq : q < 64
 ·simp [Nat.testBit_xor, Nat.testBit_and, S3, hq]
 ·simp [Nat.testBit_xor, Nat.testBit_and, S3, hq]
def cc (r : Nat) : List Nat → Nat → Nat → Nat
 | [], _, F6 => F6
 | v :: l, y4, F6 => cc r l (y4 ||| V9 v r) (F6 ||| (y4 &&& V9 v r))
theorem u15 (r q : Nat) : ∀ (l : List Nat) (y4 F6 : Nat), F6.testBit q = true → (cc r l y4 F6).testBit q = true
  | [], _, _, h => h
  | v :: l, y4, F6, h => by
    simp only [cc]
    exact u15 r q l _ _ (by simp [Nat.testBit_or, h])
theorem Q9 (r q : Nat) : ∀ (l : List Nat) (y4 F6 u : Nat), y4.testBit q = true → u ∈ l →
    (V9 u r).testBit q = true → (cc r l y4 F6).testBit q = true
  | [], _, _, _, _, hu, _ => by simp at hu
  | v :: l, y4, F6, u, h1, hu, h2 => by
    simp only [cc]
    rcases List.mem_cons.1 hu with rfl | hu
    · exact u15 r q l _ _ (by simp [Nat.testBit_or, Nat.testBit_and, h1, h2])
    · exact Q9 r q l _ _ u (by simp [Nat.testBit_or, h1]) hu h2
theorem m33 (r q : Nat) : ∀ (l : List Nat) (y4 F6 u v : Nat), u ∈ l → v ∈ l → u ≠ v →
    (V9 u r).testBit q = true → (V9 v r).testBit q = true → (cc r l y4 F6).testBit q = true
  | [], _, _, _, _, hu, _, _, _, _ => by simp at hu
  | w :: l, y4, F6, u, v, hu, hv, W2, h1, h2 => by
    simp only [cc]
    rcases List.mem_cons.1 hu with rfl | hu'
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact absurd rfl W2
      · exact Q9 r q l _ _ v (by simp [Nat.testBit_or, h1]) hv' h2
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact Q9 r q l _ _ u (by simp [Nat.testBit_or, h2]) hu' h1
      · exact m33 r q l _ _ u v hu' hv' W2 h1 h2
def d7 (S : List Nat) : Nat → Nat → List Nat
 | _, 0 => []
 | r, n + 1 => cc r S 0 0 :: d7 S (r + 1) n
def G0 (T k c r : Nat) : Bool := (V9 T r &&& V9 k r &&& notM c) != 0
def M7 (T k : Nat) : Nat → List Nat → Nat
 | _, [] => 0
 | r, c :: cs => (if G0 T k c r then 2 ^ r else 0) ||| M7 T k (r + 1) cs
theorem Z63 (T k : Nat) (S : List Nat) (p : Nat) : ∀ n r, (M7 T k r (d7 S r n)).testBit p = true →
    r ≤ p ∧ p < r + n ∧ G0 T k (cc p S 0 0) p = true := by
  intro n
  induction n with
  | zero => intro r h; simp [d7, M7] at h
  | succ n K5 =>
    intro r h
    simp only [d7, M7, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · rw [Nat.testBit_two_pow] at h
        have e := of_decide_eq_true h
        subst e
        exact ⟨Nat.le_refl _, by omega, by assumption⟩
      · simp at h
    · obtain ⟨h1, h2, o8⟩ := K5 (r + 1) h
      exact ⟨by omega, by omega, o8⟩
def f8 (w : Nat) (x : Fin 64) : Bool := w.testBit x.val
def l4 (T : Nat) (x : Fin 64) : Bool := T.testBit x.val
theorem T4 {T k p : Nat} {S : List Nat} (hk : k ∈ S) (hp : p < 64)
  (h : G0 T k (cc p S 0 0) p = true) : L8 f8 (l4 T) S.toFinset k ⟨p, hp⟩ := by
 unfold G0 at h
 obtain ⟨q, hq⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.1 h)
 simp only [Nat.testBit_and, Bool.and_eq_true] at hq
 obtain ⟨⟨h1, h2⟩, o8⟩ := hq
 obtain ⟨j9, hc⟩ := (A58 _ _).1 o8
 refine ⟨⟨q, j9⟩, ?_, ?_, ?_⟩
 ·show T.testBit p ≠ T.testBit q
  exact fun e => ((O0 j9).1 h1) e.symm
 ·show k.testBit p ≠ k.testBit q
  exact fun e => ((O0 j9).1 h2) e.symm
 ·intro v hv t22
  show v.testBit p = v.testBit q
  by_contra t6
  have U4 : (V9 v p).testBit q = true := (O0 j9).2 (fun e => t6 e.symm)
  have h5 := m33 p q S 0 0 k v hk (List.mem_toFinset.1 hv) (Ne.symm t22) h2 U4
  rw [hc] at h5
  exact Bool.false_ne_true h5
def z8 (s w : Nat) : Bool := (s &&& y6 &&& w) != 0 && (s &&& notM w) != 0
theorem O75 {s w : Nat} (h : z8 s w = true) : ∃ x y, x < 64 ∧ y < 64 ∧ s.testBit x = true ∧
  s.testBit y = true ∧ w.testBit x ≠ w.testBit y := by
 simp only [z8, Bool.and_eq_true] at h
 obtain ⟨h1, h2⟩ := h
 obtain ⟨x, hx⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.1 h1)
 obtain ⟨y, hy⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.1 h2)
 simp only [Nat.testBit_and, Bool.and_eq_true, S3, decide_eq_true_eq] at hx hy
 obtain ⟨⟨H80, N8⟩, W12⟩ := hx
 obtain ⟨f69, H26⟩ := hy
 obtain ⟨L28, O36⟩ := (A58 _ _).1 H26
 exact ⟨x, y, N8, L28, H80, f69, by rw [W12, O36]; decide⟩
def x2 (T : Nat) (S : List Nat) (k : Nat) : Nat := M7 T k 0 (d7 S 0 64)
theorem O7 {T k p : Nat} {S : List Nat} (hk : k ∈ S) (h : (x2 T S k).testBit p = true) :
  ∃ hp : p < 64, L8 f8 (l4 T) S.toFinset k ⟨p, hp⟩ := by
 obtain ⟨-, h2, o8⟩ := Z63 T k S p 64 0 h
 have hp : p < 64 := by omega
 exact ⟨hp, T4 hk hp o8⟩
def D11 (w s w' s' : Nat) : Bool := z8 (s &&& s') w || z8 (s &&& s') w'
theorem d5 {T : Nat} {S : List Nat} {i j : Nat} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
  (h : D11 i (x2 T S i) j (x2 T S j) = true) : A9 f8 (l4 T) S.toFinset i j := by
 have key : ∀ w, z8 (x2 T S i &&& x2 T S j) w = true → ∃ x y : Fin 64,
   L8 f8 (l4 T) S.toFinset i x ∧ L8 f8 (l4 T) S.toFinset j x ∧
   L8 f8 (l4 T) S.toFinset i y ∧ L8 f8 (l4 T) S.toFinset j y ∧
   w.testBit x.val ≠ w.testBit y.val := by
  intro w hw
  obtain ⟨x, y, hx, hy, s8, U1, t6⟩ := O75 hw
  simp only [Nat.testBit_and, Bool.and_eq_true] at s8 U1
  obtain ⟨_, s1⟩ := O7 hi s8.1
  obtain ⟨_, s2⟩ := O7 hj s8.2
  obtain ⟨_, Q0⟩ := O7 hi U1.1
  obtain ⟨_, k7⟩ := O7 hj U1.2
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩, s1, s2, Q0, k7, t6⟩
 simp only [D11, Bool.or_eq_true] at h
 rcases h with h | h
 ·obtain ⟨x, y, s1, s2, Q0, k7, t6⟩ := key i h
  exact ⟨hij, x, y, s1, s2, Q0, k7, Or.inl t6⟩
 ·obtain ⟨x, y, s1, s2, Q0, k7, t6⟩ := key j h
  exact ⟨hij, x, y, s1, s2, Q0, k7, Or.inr t6⟩
def r5 : List Nat → Bool
 | [] => true
 | x :: l => l.all (fun y => x != y) && r5 l
theorem q68 : ∀ l : List Nat, r5 l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    simp only [r5, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
    exact List.nodup_cons.2 ⟨fun hx => h.1 x hx rfl, q68 l h.2⟩
end G4
namespace r3
open G4
section G55
variable {W P : Type} [DecidableEq W] (ev : W → P → Bool) (i1 : P → Bool)
def Le (S : Finset W) (p q : P) : Prop := ∀ w ∈ S, ev w p = true → ev w q = true
def O1 (S : Finset W) : Nat → P → Prop
 | 0, _ => True
 | n + 1, r => ∃ p q, O1 S n p ∧ i1 p = true ∧ Le ev S p q ∧ i1 q = false ∧ Le ev S q r
theorem J75 {S : Finset W} {p q r : P} (h1 : Le ev S p q) (h2 : Le ev S q r) : Le ev S p r :=
 fun w hw h => h2 w hw (h1 w hw h)
theorem C72 {S : Finset W} (n : Nat) : ∀ {p r : P}, O1 ev i1 S n p → Le ev S p r → O1 ev i1 S n r := by
  cases n with
  | zero => intro _ _ _ _; exact trivial
  | succ n =>
    intro p r h R81
    obtain ⟨f7, q, h1, h2, o8, U4, h5⟩ := h
    exact ⟨f7, q, h1, h2, o8, U4, J75 ev h5 R81⟩
theorem f1 {S : Finset W} : ∀ (n m : Nat) {r : P}, m ≤ n → O1 ev i1 S n r → O1 ev i1 S m r
  | 0, m, r, hm, _ => by
    have : m = 0 := by omega
    subst this; exact trivial
  | n + 1, m, r, hm, h => by
    by_cases e : m = n + 1
    · subst e; exact h
    · obtain ⟨p, q, h1, h2, o8, U4, h5⟩ := h
      exact f1 n m (by omega) (C72 ev i1 n h1 (J75 ev o8 h5))
theorem f94 {S S' : Finset W} (R0 : ∀ p q, Le ev S p q → Le ev S' p q) :
    ∀ (n : Nat) {r : P}, O1 ev i1 S n r → O1 ev i1 S' n r
  | 0, _, _ => trivial
  | n + 1, _, h => by
    obtain ⟨p, q, h1, h2, o8, U4, h5⟩ := h
    exact ⟨p, q, f94 R0 n h1, h2, R0 _ _ o8, U4, R0 _ _ h5⟩
theorem f6 {S : Finset W} {a z : W} {k : Bool} (B8 : ∀ x, ev z x = !ev a x) {p q : P}
  (h : Le ev S p q) (e : ev a p = ev a q) : Le ev (insert z (X4 k a S)) p q := by
 intro w hw hp
 rcases Finset.mem_insert.1 hw with h1 | hw
 ·subst h1
  rw [B8] at hp ⊢
  rw [← e]; exact hp
 ·exact h w (z5.1 hw).1 hp
theorem L4 {S : Finset W} {a z : W} {k : Bool} (B8 : ∀ x, ev z x = !ev a x) (ha : a ∈ S) :
    ∀ (n : Nat) {r : P}, O1 ev i1 S n r → ev a r = false → O1 ev i1 (insert z (X4 k a S)) n r
  | 0, _, _, _ => trivial
  | n + 1, r, h, E1 => by
    obtain ⟨p, q, h1, h2, o8, U4, h5⟩ := h
    have hq : ev a q = false := by
      cases e : ev a q
      · rfl
      · rw [h5 a ha e] at E1; exact absurd E1 Bool.noConfusion
    have hp : ev a p = false := by
      cases e : ev a p
      · rfl
      · rw [o8 a ha e] at hq; exact absurd hq Bool.noConfusion
    exact ⟨p, q, L4 B8 ha n h1 hp, h2, f6 ev B8 o8 (hp.trans hq.symm),
      U4, f6 ev B8 h5 (hq.trans E1.symm)⟩
theorem l45 {S : Finset W} {a z : W} {k : Bool} (B8 : ∀ x, ev z x = !ev a x) (ha : a ∈ S) :
    ∀ (n : Nat) {r : P}, O1 ev i1 S n r → ev a r = true →
      ∃ i j, n ≤ i + j + 1 ∧ (∃ s, O1 ev i1 (insert z (X4 k a S)) i s) ∧ O1 ev i1 (insert z (X4 k a S)) j r
  | 0, r, _, _ => ⟨0, 0, by omega, ⟨r, trivial⟩, trivial⟩
  | n + 1, r, h, E1 => by
    obtain ⟨p, q, h1, h2, o8, U4, h5⟩ := h
    cases e : ev a p
    · exact ⟨n, 0, by omega, ⟨p, L4 ev i1 B8 ha n h1 e⟩, trivial⟩
    · have eq : ev a q = true := o8 a ha e
      obtain ⟨i, j, hij, hs, hj⟩ := l45 B8 ha n h1 e
      exact ⟨i, j + 1, by omega, hs, ⟨p, q, hj, h2, f6 ev B8 o8 (e.trans eq.symm), U4,
        f6 ev B8 h5 (eq.trans E1.symm)⟩⟩
theorem R90 {c u v y1 b9 : Bool} (h1 : u = true → y1 = true) (h2 : v = true → b9 = true)
  (h : s6 c u v = true) : s6 c y1 b9 = true := by
 cases c <;> cases u <;> cases v <;> cases y1 <;> cases b9 <;> simp_all [s6]
theorem o18 (ok : W → Prop) (H8 : W) (V8 : ∀ x, ev H8 x = i1 x) {S : Finset W} {b t : Nat}
  (h : G6 ev ok H8 S b t) : ∀ r, ¬ O1 ev i1 S (2 ^ t) r := by
 refine h (fun S _ t => ∀ r, ¬ O1 ev i1 S (2 ^ t) r) ⟨?_, ?_, ?_⟩
 ·intro _ t r hd
  have h1 := f1 ev i1 (2 ^ t) 1 (Nat.one_le_two_pow) hd
  obtain ⟨p, q, -, h2, o8, U4, -⟩ := h1
  have := o8 H8 (Finset.mem_singleton_self _) (by rw [V8]; exact h2)
  rw [V8, U4] at this
  exact Bool.noConfusion this
 ·intro S S' _ t hs P2 r hd
  obtain ⟨a, z, k, ha, -, -, B8, rfl⟩ := hs
  cases e : ev a r
  ·exact P2 r (f1 ev i1 _ _ (by rw [Nat.pow_succ]; omega) (L4 ev i1 B8 ha _ hd e))
  ·obtain ⟨i, j, hij, ⟨s, hs⟩, hj⟩ := l45 ev i1 B8 ha _ hd e
   rw [Nat.pow_succ] at hij
   by_cases hi : 2 ^ t ≤ i
   ·exact P2 s (f1 ev i1 _ _ hi hs)
   ·exact P2 r (f1 ev i1 _ _ (by omega) hj)
 ·intro S S' _ t hs P2 r hd
  obtain ⟨a, d, g, c, r9, D9, ha, hd', -, -, -, hg, rfl⟩ := hs
  refine P2 r (f94 ev i1 ?_ _ hd)
  intro p q hpq w hw hp
  rcases Finset.mem_insert.1 hw with e | hw
  ·subst e
   rw [hg] at hp ⊢
   exact R90 (hpq a ha) (hpq d hd') hp
  ·exact hpq w (z5.1 (z5.1 hw).1).1 hp
end G55
abbrev L3 := Nat × Nat × Nat × Nat × Nat
theorem M2 (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or a b i
theorem e6 (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and a b i
theorem y8 (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor a b i
theorem H6 (a m i : Nat) : (Nat.shiftLeft a m).testBit i = (decide (i ≥ m) && a.testBit (i - m)) :=
 Nat.testBit_shiftLeft a
theorem f88 (a m i : Nat) : (Nat.shiftRight a m).testBit i = a.testBit (m + i) := Nat.testBit_shiftRight a
def y3 (Y m : Nat) : Nat := Nat.lor Y (Nat.shiftLeft Y m)
def W3 (Y m : Nat) : Nat := Nat.lor Y (Nat.shiftRight Y m)
def j0 (s : Nat) : Nat → Nat → Nat
 | 0, X => X
 | k + 1, X => y3 (j0 s k X) (s * 2 ^ k)
def Y1 (s : Nat) : Nat → Nat → Nat
 | 0, X => X
 | k + 1, X => W3 (Y1 s k X) (s * 2 ^ k)
def N5 (X : Nat) : Nat := y3 (y3 (y3 (y3 (y3 (y3 X 1) 2) 4) 8) 16) 32
def s9 (X : Nat) : Nat := y3 (y3 (y3 (y3 (y3 (y3 X 64) 128) 256) 512) 1024) 2048
def R4 (X : Nat) : Nat := W3 (W3 (W3 (W3 (W3 (W3 X 1) 2) 4) 8) 16) 32
def m74 (X : Nat) : Nat := W3 (W3 (W3 (W3 (W3 (W3 X 64) 128) 256) 512) 1024) 2048
theorem d70 (s X : Nat) (k : Nat) : ∀ i, (j0 s k X).testBit i = true ↔
    ∃ j, j < 2 ^ k ∧ s * j ≤ i ∧ X.testBit (i - s * j) = true := by
  induction k with
  | zero =>
    intro i
    simp only [j0, Nat.pow_zero]
    constructor
    · intro h; exact ⟨0, by omega, by simp, by simpa using h⟩
    · rintro ⟨j, hj, -, h⟩
      have : j = 0 := by omega
      subst this; simpa using h
  | succ k K5 =>
    intro i
    simp only [j0, y3, M2, H6, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, K5]
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    constructor
    · rintro (⟨j, hj, h1, h2⟩ | ⟨m3, j, hj, h1, h2⟩)
      · exact ⟨j, by omega, h1, h2⟩
      · refine ⟨j + 2 ^ k, by omega, ?_, ?_⟩
        · rw [Nat.mul_add]; omega
        · rw [Nat.mul_add, show i - (s * j + s * 2 ^ k) = i - s * 2 ^ k - s * j by omega]; exact h2
    · rintro ⟨j, hj, h1, h2⟩
      by_cases Y2 : j < 2 ^ k
      · exact Or.inl ⟨j, Y2, h1, h2⟩
      · obtain ⟨J4, rfl⟩ : ∃ J4, j = J4 + 2 ^ k := ⟨j - 2 ^ k, by omega⟩
        rw [Nat.mul_add] at h1 h2
        refine Or.inr ⟨by omega, J4, by omega, by omega, ?_⟩
        rw [show i - s * 2 ^ k - s * J4 = i - (s * J4 + s * 2 ^ k) by omega]; exact h2
theorem D76 (s X : Nat) (k : Nat) : ∀ i, (Y1 s k X).testBit i = true ↔
    ∃ j, j < 2 ^ k ∧ X.testBit (i + s * j) = true := by
  induction k with
  | zero =>
    intro i
    simp only [Y1, Nat.pow_zero]
    constructor
    · intro h; exact ⟨0, by omega, by simpa using h⟩
    · rintro ⟨j, hj, h⟩
      have : j = 0 := by omega
      subst this; simpa using h
  | succ k K5 =>
    intro i
    simp only [Y1, W3, M2, f88, Bool.or_eq_true, K5]
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    constructor
    · rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩)
      · exact ⟨j, by omega, h⟩
      · refine ⟨j + 2 ^ k, by omega, ?_⟩
        rw [Nat.mul_add, show i + (s * j + s * 2 ^ k) = s * 2 ^ k + i + s * j by omega]; exact h
    · rintro ⟨j, hj, h⟩
      by_cases Y2 : j < 2 ^ k
      · exact Or.inl ⟨j, Y2, h⟩
      · obtain ⟨J4, rfl⟩ : ∃ J4, j = J4 + 2 ^ k := ⟨j - 2 ^ k, by omega⟩
        refine Or.inr ⟨J4, by omega, ?_⟩
        rw [Nat.mul_add, show i + (s * J4 + s * 2 ^ k) = s * 2 ^ k + i + s * J4 by omega] at h; exact h
theorem N51 (X i : Nat) : (N5 X).testBit i = true ↔ ∃ j, j < 64 ∧ j ≤ i ∧ X.testBit (i - j) = true := by
 have h := d70 1 X 6 i
 simp only [Nat.one_mul] at h
 exact h
theorem P83 (X i : Nat) : (s9 X).testBit i = true ↔
  ∃ j, j < 64 ∧ 64 * j ≤ i ∧ X.testBit (i - 64 * j) = true := d70 64 X 6 i
theorem M9 (X i : Nat) : (R4 X).testBit i = true ↔ ∃ j, j < 64 ∧ X.testBit (i + j) = true := by
 have h := D76 1 X 6 i
 simp only [Nat.one_mul] at h
 exact h
theorem V23 (X i : Nat) : (m74 X).testBit i = true ↔ ∃ j, j < 64 ∧ X.testBit (i + 64 * j) = true :=
 D76 64 X 6 i
def L6 (w : Nat) : Nat → Nat → Nat
 | _, 0 => 0
 | x, n + 1 => Nat.lor (cond (w.testBit x) (2 ^ (64 * x)) 0) (L6 w (x + 1) n)
def D4 (w : Nat) : Nat := L6 w 0 64
theorem o65 (w : Nat) : ∀ (n x i : Nat), (L6 w x n).testBit i = true ↔
    ∃ y, x ≤ y ∧ y < x + n ∧ i = 64 * y ∧ w.testBit y = true
  | 0, x, i => by
    constructor
    · intro h; simp [L6] at h
    · rintro ⟨y, h1, h2, -, -⟩; exact absurd h2 (by omega)
  | n + 1, x, i => by
    simp only [L6, M2, Bool.or_eq_true, o65 w n (x + 1) i]
    constructor
    · rintro (h | ⟨y, h1, h2, o8, U4⟩)
      · cases hw : w.testBit x
        · rw [hw] at h; simp at h
        · rw [hw] at h
          simp only [Bool.cond_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
          exact ⟨x, by omega, by omega, h.symm, hw⟩
      · exact ⟨y, by omega, by omega, o8, U4⟩
    · rintro ⟨y, h1, h2, o8, U4⟩
      by_cases e : y = x
      · subst e
        left
        rw [U4]
        simp only [Bool.cond_true, Nat.testBit_two_pow, decide_eq_true_eq]
        exact o8.symm
      · exact Or.inr ⟨y, by omega, by omega, o8, U4⟩
theorem p6 (w i : Nat) : (D4 w).testBit i = (decide (i < 4096) && decide (i % 64 = 0) && w.testBit (i / 64)) := by
 apply Bool.eq_iff_iff.2
 rw [D4, o65]
 simp only [Bool.and_eq_true, decide_eq_true_eq]
 constructor
 ·rintro ⟨y, -, h2, rfl, U4⟩
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rwa [show 64 * y / 64 = y by omega]
 ·rintro ⟨⟨h1, h2⟩, o8⟩
  exact ⟨i / 64, by omega, by omega, by omega, o8⟩
def X15 (n : Nat) : Nat := Nat.pow 2 n - 1
theorem W73 (n i : Nat) : (X15 n).testBit i = decide (i < n) := Nat.testBit_two_pow_sub_one n i
def y5 : Nat := X15 4096
theorem U9 (i : Nat) : y5.testBit i = decide (i < 4096) := W73 4096 i
def l8 : Nat := y5 / y6
theorem e74 : l8 = D4 y6 := by decide +kernel
theorem f5 (i : Nat) : l8.testBit i = (decide (i < 4096) && decide (i % 64 = 0)) := by
 rw [e74, p6, S3]
 by_cases h : i < 4096
 ·have : i / 64 < 64 := by omega
  simp [h, this]
 ·simp [h]
def Good (e : L3) : Prop :=
  ∀ i, e.2.1.testBit i = (decide (i < 4096) && e.1.testBit (i / 64)) ∧
    e.2.2.1.testBit i = (decide (i < 4096) && e.1.testBit (i % 64)) ∧
    e.2.2.2.1.testBit i = (decide (i < 4096) && decide (i % 64 = 0) && e.1.testBit (i / 64)) ∧
    e.2.2.2.2.testBit i = (decide (i < 4096) && (e.1.testBit (i / 64) != e.1.testBit (i % 64)))
def k4 (w r c s : Nat) : L3 := (w, r, c, s, Nat.xor r c)
def d1 (w s : Nat) : L3 := k4 w (N5 s) (s9 w) s
def mkD (w : Nat) : L3 := d1 w (D4 w)
theorem I2 {w r c s : Nat}
  (E1 : ∀ i, r.testBit i = (decide (i < 4096) && w.testBit (i / 64)))
  (hc : ∀ i, c.testBit i = (decide (i < 4096) && w.testBit (i % 64)))
  (hs : ∀ i, s.testBit i = (decide (i < 4096) && decide (i % 64 = 0) && w.testBit (i / 64))) :
  Good (k4 w r c s) := by
 intro i
 refine ⟨E1 i, hc i, hs i, ?_⟩
 show (Nat.xor r c).testBit i = (decide (i < 4096) && (w.testBit (i / 64) != w.testBit (i % 64)))
 rw [y8, E1, hc]
 cases decide (i < 4096) <;> cases w.testBit (i / 64) <;> cases w.testBit (i % 64) <;> rfl
theorem K47 {w k : Nat} (hw : w < 2 ^ 64) (hk : 64 ≤ k) : w.testBit k = false :=
 Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) hk))
theorem f2 {w : Nat} (hw : w < 2 ^ 64) : Good (mkD w) := by
 apply I2
 ·intro i
  apply Bool.eq_iff_iff.2
  rw [N51]
  simp only [p6, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  ·rintro ⟨j, hj, o93, ⟨h1, h2⟩, o8⟩
   have e : (i - j) / 64 = i / 64 := by omega
   rw [e] at o8
   exact ⟨by omega, o8⟩
  ·rintro ⟨h1, h2⟩
   refine ⟨i % 64, by omega, by omega, ⟨by omega, by omega⟩, ?_⟩
   rwa [show (i - i % 64) / 64 = i / 64 by omega]
 ·intro i
  apply Bool.eq_iff_iff.2
  rw [P83]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  ·rintro ⟨j, hj, o93, h⟩
   have R0 : i - 64 * j < 64 := by
    by_contra hc
    rw [K47 hw (by omega)] at h
    exact Bool.noConfusion h
   rw [show i - 64 * j = i % 64 by omega] at h
   exact ⟨by omega, h⟩
  ·rintro ⟨h1, h2⟩
   refine ⟨i / 64, by omega, by omega, ?_⟩
   rwa [show i - 64 * (i / 64) = i % 64 by omega]
 ·exact p6 w
def F5 (a : L3) : L3 := k4 (Nat.xor a.1 y6) (Nat.xor a.2.1 y5) (Nat.xor a.2.2.1 y5) (Nat.xor a.2.2.2.1 l8)
def p5 (c : Bool) (a d : L3) : L3 :=
 cond c (k4 (Nat.lor a.1 d.1) (Nat.lor a.2.1 d.2.1) (Nat.lor a.2.2.1 d.2.2.1) (Nat.lor a.2.2.2.1 d.2.2.2.1))
  (k4 (Nat.land a.1 d.1) (Nat.land a.2.1 d.2.1) (Nat.land a.2.2.1 d.2.2.1) (Nat.land a.2.2.2.1 d.2.2.2.1))
theorem N22 {a : L3} (h : Good a) : Good (F5 a) := by
 apply I2
 ·intro i
  simp only [y8, (h i).1, U9, S3]
  by_cases hi : i < 4096
  ·have : i / 64 < 64 := by omega
   simp [hi, this]
  ·simp [hi]
 ·intro i
  simp only [y8, (h i).2.1, U9, S3]
  by_cases hi : i < 4096
  ·have : i % 64 < 64 := by omega
   simp [hi, this]
  ·simp [hi]
 ·intro i
  simp only [y8, (h i).2.2.1, f5, S3]
  by_cases hi : i < 4096
  ·have : i / 64 < 64 := by omega
   by_cases h2 : i % 64 = 0 <;> simp [hi, this, h2]
  ·simp [hi]
theorem H40 (c : Bool) {a d : L3} (ha : Good a) (hd : Good d) : Good (p5 c a d) := by
 cases c
 ·apply I2
  ·intro i; simp only [e6, (ha i).1, (hd i).1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [e6, (ha i).2.1, (hd i).2.1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [e6, (ha i).2.2.1, (hd i).2.2.1]
   cases decide (i < 4096) <;> cases decide (i % 64 = 0) <;> simp
 ·apply I2
  ·intro i; simp only [M2, (ha i).1, (hd i).1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [M2, (ha i).2.1, (hd i).2.1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [M2, (ha i).2.2.1, (hd i).2.2.1]
   cases decide (i < 4096) <;> cases decide (i % 64 = 0) <;> simp
theorem U2 {e : L3} (h : Good e) (i : Nat) : e.2.2.2.2.testBit i = true ↔
  i < 4096 ∧ e.1.testBit (i / 64) ≠ e.1.testBit (i % 64) := by
 rw [(h i).2.2.2]; simp [bne_iff_ne]
theorem F2 {e : L3} (h : Good e) (i : Nat) : (Nat.land e.2.1 e.2.2.2.2).testBit i = true ↔
  i < 4096 ∧ e.1.testBit (i / 64) = true ∧ e.1.testBit (i % 64) = false := by
 rw [e6, (h i).1, (h i).2.2.2]
 by_cases hi : i < 4096
 ·simp only [hi, decide_true, Bool.true_and, true_and]
  cases e.1.testBit (i / 64) <;> cases e.1.testBit (i % 64) <;> simp
 ·simp [hi]
theorem U94 {e : L3} (h : Good e) (i : Nat) : (Nat.land e.2.2.1 e.2.2.2.2).testBit i = true ↔
  i < 4096 ∧ e.1.testBit (i % 64) = true ∧ e.1.testBit (i / 64) = false := by
 rw [e6, (h i).2.1, (h i).2.2.2]
 by_cases hi : i < 4096
 ·simp only [hi, decide_true, Bool.true_and, true_and]
  cases e.1.testBit (i / 64) <;> cases e.1.testBit (i % 64) <;> simp
 ·simp [hi]
def acc : List L3 → Nat → Nat → Nat × Nat
 | [], y4, F6 => (y4, F6)
 | e :: l, y4, F6 => acc l (Nat.lor y4 e.2.2.2.2) (Nat.lor F6 (Nat.land y4 e.2.2.2.2))
theorem M66 (i : Nat) : ∀ (l : List L3) (y4 F6 : Nat), F6.testBit i = true → (acc l y4 F6).2.testBit i = true
 | [], _, _, h => h
 | _ :: l, _, _, h => M66 i l _ _ (by rw [M2, h]; rfl)
theorem o1 (i : Nat) : ∀ (l : List L3) (y4 F6 : Nat) (u : L3), y4.testBit i = true → u ∈ l →
    u.2.2.2.2.testBit i = true → (acc l y4 F6).2.testBit i = true
  | [], _, _, _, _, hu, _ => by simp at hu
  | v :: l, y4, F6, u, h1, hu, h2 => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact M66 i l _ _ (by rw [M2, e6, h1, h2]; simp)
    · exact o1 i l _ _ u (by rw [M2, h1]; rfl) hu h2
theorem Z6 (i : Nat) : ∀ (l : List L3) (y4 F6 : Nat) (u v : L3), u ∈ l → v ∈ l → u ≠ v →
    u.2.2.2.2.testBit i = true → v.2.2.2.2.testBit i = true → (acc l y4 F6).2.testBit i = true
  | [], _, _, _, _, hu, _, _, _, _ => by simp at hu
  | w :: l, y4, F6, u, v, hu, hv, W2, h1, h2 => by
    rcases List.mem_cons.1 hu with rfl | hu'
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact absurd rfl W2
      · exact o1 i l _ _ v (by rw [M2, h1, Bool.or_true]) hv' h2
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact o1 i l _ _ u (by rw [M2, h2, Bool.or_true]) hu' h1
      · exact Z6 i l _ _ u v hu' hv' W2 h1 h2
def nl : List L3 → Nat → Nat
 | [], a => a
 | e :: l, a => nl l (Nat.lor a (Nat.land e.2.1 e.2.2.2.2))
def N6 : List L3 → Nat → Nat
 | [], a => a
 | e :: l, a => N6 l (Nat.lor a (Nat.land e.2.2.1 e.2.2.2.2))
theorem e33 (i : Nat) : ∀ (l : List L3) (a : Nat), a.testBit i = true → (nl l a).testBit i = true
 | [], _, h => h
 | _ :: l, _, h => e33 i l _ (by rw [M2, h]; rfl)
theorem n5 (i : Nat) : ∀ (l : List L3) (a : Nat) (u : L3), u ∈ l →
    (Nat.land u.2.1 u.2.2.2.2).testBit i = true → (nl l a).testBit i = true
  | [], _, _, hu, _ => by simp at hu
  | v :: l, a, u, hu, h => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact e33 i l _ (by rw [M2, h, Bool.or_true])
    · exact n5 i l _ u hu h
theorem V60 (i : Nat) : ∀ (l : List L3) (a : Nat), a.testBit i = true → (N6 l a).testBit i = true
 | [], _, h => h
 | _ :: l, _, h => V60 i l _ (by rw [M2, h]; rfl)
theorem h97 (i : Nat) : ∀ (l : List L3) (a : Nat) (u : L3), u ∈ l →
    (Nat.land u.2.2.1 u.2.2.2.2).testBit i = true → (N6 l a).testBit i = true
  | [], _, _, hu, _ => by simp at hu
  | v :: l, a, u, hu, h => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact V60 i l _ (by rw [M2, h, Bool.or_true])
    · exact h97 i l _ u hu h
theorem g16 (i : Nat) (l : List L3) (h : (nl l 0).testBit i = false) (u : L3) (hu : u ∈ l) :
  (Nat.land u.2.1 u.2.2.2.2).testBit i = false := by
 cases e : (Nat.land u.2.1 u.2.2.2.2).testBit i
 ·rfl
 ·rw [n5 i l 0 u hu e] at h; exact absurd h Bool.noConfusion
theorem L17 (i : Nat) (l : List L3) (h : (N6 l 0).testBit i = false) (u : L3) (hu : u ∈ l) :
  (Nat.land u.2.2.1 u.2.2.2.2).testBit i = false := by
 cases e : (Nat.land u.2.2.1 u.2.2.2.2).testBit i
 ·rfl
 ·rw [h97 i l 0 u hu e] at h; exact absurd h Bool.noConfusion
theorem B4 {a b : Nat} (h : Nat.beq (Nat.land a b) a = false) : ∃ i, a.testBit i = true ∧ b.testBit i = false := by
 obtain ⟨i, hi⟩ := Nat.exists_testBit_ne_of_ne (Nat.ne_of_beq_eq_false h)
 refine ⟨i, ?_⟩
 rw [e6] at hi
 revert hi
 cases a.testBit i <;> cases b.testBit i <;> simp
def a84 (sh y : Nat) : Bool := !(Nat.beq y 0) && !(Nat.beq y sh)
def O2 (sh a : Nat) : Bool := a84 sh (Nat.land sh a)
theorem H7 {sh a : Nat} (h : O2 sh a = true) : ∃ p f7, sh.testBit p = true ∧ sh.testBit f7 = true ∧
  a.testBit p = true ∧ a.testBit f7 = false := by
 simp only [O2, a84, Bool.and_eq_true, Bool.not_eq_true'] at h
 obtain ⟨p, hp⟩ := Nat.exists_testBit_of_ne_zero (Nat.ne_of_beq_eq_false h.1)
 obtain ⟨f7, F0⟩ := Nat.exists_testBit_ne_of_ne (Nat.ne_of_beq_eq_false h.2)
 rw [e6] at hp F0
 refine ⟨p, f7, ?_⟩
 revert hp F0
 cases sh.testBit p <;> cases a.testBit p <;> cases sh.testBit f7 <;> cases a.testBit f7 <;> simp
def Y7 (u F6 : Nat) : Nat := Nat.land (R4 (Nat.xor u (Nat.land u F6))) l8
def J8 (TD e : L3) (F6 : Nat) : Nat := Y7 (Nat.land TD.2.2.2.2 e.2.2.2.2) F6
def P5 (sh a b : Nat) : Bool := O2 sh a || O2 sh b
def pr (p f7 : L3 × Nat) : Bool := P5 (Nat.land p.2 f7.2) p.1.2.2.2.1 f7.1.2.2.2.1
def T0 (TD : L3) (p : L3 × Nat) : Bool :=
 O2 (Nat.land p.2 TD.2.2.2.1) p.1.2.2.2.1 || O2 (Nat.land p.2 (Nat.xor TD.2.2.2.1 l8)) p.1.2.2.2.1
def Z2 {α : Type} : List α → Nat → List α
 | [], _ => []
 | w :: l, m => cond (Nat.beq (Nat.land m 1) 1) (w :: Z2 l (Nat.shiftRight m 1)) (Z2 l (Nat.shiftRight m 1))
theorem n9 {α : Type} : ∀ (l : List α) (m : Nat), (Z2 l m).Sublist l
  | [], _ => List.Sublist.slnil
  | w :: l, m => by
    simp only [Z2]
    cases Nat.beq (Nat.land m 1) 1
    · exact (n9 l _).cons w
    · exact (n9 l _).cons_cons w
def z1 {α : Type} (f : α → α → Bool) : List α → Bool
 | [] => true
 | p :: l => l.all (f p) && z1 f l
theorem w5 {α : Type} (f : α → α → Bool) : ∀ (L : List α), z1 f L = true → ∀ p ∈ L, ∀ f7 ∈ L, p ≠ f7 →
    f p f7 = true ∨ f f7 p = true
  | [], _, p, hp, _, _, _ => by simp at hp
  | p0 :: l, h, p, hp, f7, F0, t6 => by
    simp only [z1, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases List.mem_cons.1 hp with e1 | hp1 <;> rcases List.mem_cons.1 F0 with e2 | hp2
    · exact (t6 (by rw [e1, e2])).elim
    · rw [e1]; exact Or.inl (h1 f7 hp2)
    · rw [e2]; exact Or.inr (h1 p hp1)
    · exact w5 f l h2 p hp1 f7 hp2 t6
def T86 (TD : L3) (L : List L3) (b : Nat) (β : Bool) (C : List (L3 × Nat)) : Bool :=
 Nat.blt (b + 2) (L.length + C.length + o6 β) && z1 pr C && (!β || C.all (T0 TD))
def n6 (TD : L3) (L : List L3) (b : Nat) (β : Bool) (m : Nat) : Bool :=
 T86 TD L b β ((Z2 L m).map (fun e => (e, J8 TD e (acc L 0 0).2)))
def C4 (TD : L3) (y4 : Nat) : Bool := !(Nat.beq (Nat.land TD.2.2.2.2 y4) TD.2.2.2.2)
def A7 (k5 z94 : Nat) : Bool := !(Nat.beq (Nat.land k5 z94) k5)
def L7 (TD : L3) (L : List L3) (t : Nat) : Bool :=
 Nat.beq t 0 && A7 (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0)
def K22 (GE X : Nat) : Nat := Nat.land (R4 (Nat.land GE (s9 X))) l8
def Q2 (LE Y : Nat) : Nat := Nat.land (m74 (Nat.land LE (N5 Y))) y6
def u9 (LE GE P4 NT E : Nat) : Nat := Q2 LE (Nat.land (K22 GE (Nat.land E P4)) NT)
def P3 (LE GE P4 NT : Nat) : Nat → Nat → Nat
 | 0, E => E
 | n + 1, E => P3 LE GE P4 NT n (u9 LE GE P4 NT E)
def n49 (LE GE P4 NT t : Nat) : Bool := !(Nat.beq (P3 LE GE P4 NT (2 ^ t) y6) 0)
def e7 (TD : L3) (L : List L3) (t : Nat) : Bool :=
 n49 (Nat.xor y5 (nl L 0)) (Nat.xor y5 (N6 L 0)) TD.1 (Nat.xor TD.2.2.2.1 l8) t
def a6 (L : List L3) (b : Nat) : Bool := Nat.blt (b + 1) L.length
section B43
variable {T : Nat} {TD : L3} {L : List L3}
theorem D0 {v : Nat} (h : v ∈ (L.map Prod.fst).toFinset) : ∃ e ∈ L, e.1 = v := by
 rw [List.mem_toFinset, List.mem_map] at h; exact h
theorem T4 (M4 : TD.1 = T) (y9 : Good TD) (hL : ∀ e ∈ L, Good e) {e : L3} (he : e ∈ L) {p : Nat}
  (h : (J8 TD e (acc L 0 0).2).testBit p = true) :
  p < 4096 ∧ p % 64 = 0 ∧ ∀ hp : p / 64 < 64, L8 f8 (l4 T) (L.map Prod.fst).toFinset e.1 ⟨p / 64, hp⟩ := by
 unfold J8 Y7 at h
 simp only [e6, f5, Bool.and_eq_true, decide_eq_true_eq] at h
 obtain ⟨h1, hp1, hp2⟩ := h
 refine ⟨hp1, hp2, fun hp => ?_⟩
 obtain ⟨j, hj, w7⟩ := (M9 _ _).1 h1
 simp only [y8, e6] at w7
 have e1 : (p + j) / 64 = p / 64 := by omega
 have e2 : (p + j) % 64 = j := by omega
 have hu : TD.2.2.2.2.testBit (p + j) = true ∧ e.2.2.2.2.testBit (p + j) = true ∧
   (acc L 0 0).2.testBit (p + j) = false := by
  revert w7
  cases TD.2.2.2.2.testBit (p + j) <;> cases e.2.2.2.2.testBit (p + j) <;>
   cases (acc L 0 0).2.testBit (p + j) <;> simp
 obtain ⟨J7, g2, s5⟩ := hu
 rw [U2 y9, e1, e2, M4] at J7
 have C8 := (U2 (hL e he) _).1 g2
 rw [e1, e2] at C8
 refine ⟨⟨j, hj⟩, J7.2, C8.2, fun v hv Q4 => ?_⟩
 obtain ⟨e', f3, rfl⟩ := D0 hv
 show e'.1.testBit (p / 64) = e'.1.testBit j
 by_contra t6
 have o8 : e'.2.2.2.2.testBit (p + j) = true := by
  rw [U2 (hL e' f3), e1, e2]; exact ⟨J7.1, t6⟩
 have G9 : e' ≠ e := fun m3 => Q4 (by rw [m3])
 rw [Z6 (p + j) L 0 0 e' e f3 he G9 o8 g2] at s5
 exact Bool.noConfusion s5
theorem d5 (M4 : TD.1 = T) (y9 : Good TD) (hL : ∀ e ∈ L, Good e) {e e' : L3} (he : e ∈ L) (f3 : e' ∈ L)
    (t6 : e.1 ≠ e'.1) (h : pr (e, J8 TD e (acc L 0 0).2) (e', J8 TD e' (acc L 0 0).2) = true) :
    A9 f8 (l4 T) (L.map Prod.fst).toFinset e.1 e'.1 := by
  have key : ∀ f : L3, Good f → O2 (Nat.land (J8 TD e (acc L 0 0).2) (J8 TD e' (acc L 0 0).2)) f.2.2.2.1 = true →
      ∃ x y : Fin 64, L8 f8 (l4 T) (L.map Prod.fst).toFinset e.1 x ∧
        L8 f8 (l4 T) (L.map Prod.fst).toFinset e'.1 x ∧
        L8 f8 (l4 T) (L.map Prod.fst).toFinset e.1 y ∧
        L8 f8 (l4 T) (L.map Prod.fst).toFinset e'.1 y ∧ f.1.testBit x.val ≠ f.1.testBit y.val := by
    intro f hf hv
    obtain ⟨p, f7, h1, h2, o8, U4⟩ := H7 hv
    rw [e6, Bool.and_eq_true] at h1 h2
    obtain ⟨N7, O5, i2⟩ := T4 M4 y9 hL he h1.1
    obtain ⟨-, -, d8⟩ := T4 M4 y9 hL f3 h1.2
    obtain ⟨y4, F6, g5⟩ := T4 M4 y9 hL he h2.1
    obtain ⟨-, -, X2⟩ := T4 M4 y9 hL f3 h2.2
    have V6 : p / 64 < 64 := by omega
    have q5 : f7 / 64 < 64 := by omega
    rw [(hf p).2.2.1] at o8
    rw [(hf f7).2.2.1] at U4
    simp only [N7, O5, y4, F6, decide_true, Bool.true_and] at o8 U4
    refine ⟨⟨p / 64, V6⟩, ⟨f7 / 64, q5⟩, i2 V6, d8 V6, g5 q5, X2 q5, ?_⟩
    show f.1.testBit (p / 64) ≠ f.1.testBit (f7 / 64)
    rw [o8, U4]; exact Bool.noConfusion
  unfold pr P5 at h
  dsimp only at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨x, y, s1, s2, Q0, k7, hd⟩ := key e (hL e he) h
    exact ⟨t6, x, y, s1, s2, Q0, k7, Or.inl hd⟩
  · obtain ⟨x, y, s1, s2, Q0, k7, hd⟩ := key e' (hL e' f3) h
    exact ⟨t6, x, y, s1, s2, Q0, k7, Or.inr hd⟩
theorem G75 (M4 : TD.1 = T) (y9 : Good TD) (hL : ∀ e ∈ L, Good e) {e : L3} (he : e ∈ L)
  (h : T0 TD (e, J8 TD e (acc L 0 0).2) = true) : l5 f8 (l4 T) (L.map Prod.fst).toFinset e.1 := by
 unfold T0 at h
 dsimp only at h
 rw [Bool.or_eq_true] at h
 rcases h with h | h
 ·obtain ⟨p, f7, h1, h2, o8, U4⟩ := H7 h
  rw [e6, Bool.and_eq_true] at h1 h2
  obtain ⟨N7, O5, i2⟩ := T4 M4 y9 hL he h1.1
  obtain ⟨y4, F6, g5⟩ := T4 M4 y9 hL he h2.1
  have V6 : p / 64 < 64 := by omega
  have q5 : f7 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [(y9 p).2.2.1] at t1
  rw [(y9 f7).2.2.1] at t2
  rw [(hL e he p).2.2.1] at o8
  rw [(hL e he f7).2.2.1] at U4
  simp only [N7, O5, y4, F6, decide_true, Bool.true_and, M4] at o8 U4 t1 t2
  refine ⟨⟨p / 64, V6⟩, ⟨f7 / 64, q5⟩, i2 V6, g5 q5, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (f7 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (f7 / 64)
   rw [o8, U4]; exact Bool.noConfusion
 ·obtain ⟨p, f7, h1, h2, o8, U4⟩ := H7 h
  rw [e6, Bool.and_eq_true] at h1 h2
  obtain ⟨N7, O5, i2⟩ := T4 M4 y9 hL he h1.1
  obtain ⟨y4, F6, g5⟩ := T4 M4 y9 hL he h2.1
  have V6 : p / 64 < 64 := by omega
  have q5 : f7 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [y8, (y9 p).2.2.1, f5] at t1
  rw [y8, (y9 f7).2.2.1, f5] at t2
  rw [(hL e he p).2.2.1] at o8
  rw [(hL e he f7).2.2.1] at U4
  simp only [N7, O5, y4, F6, decide_true, Bool.true_and, M4, Bool.xor_true, Bool.not_eq_true'] at o8 U4 t1 t2
  refine ⟨⟨p / 64, V6⟩, ⟨f7 / 64, q5⟩, i2 V6, g5 q5, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (f7 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (f7 / 64)
   rw [o8, U4]; exact Bool.noConfusion
theorem T2 (ok : Nat → Prop) (t : Nat) (M4 : TD.1 = T) (y9 : Good TD) (hL : ∀ e ∈ L, Good e)
  (j6 : (L.map Prod.fst).Nodup) {b : Nat} {β : Bool} {m : Nat} (h : n6 TD L b β m = true) :
  ¬ G6 f8 ok T (L.map Prod.fst).toFinset b t := by
 intro E1
 have C5 := J5 f8 (l4 T) ok T (fun _ => rfl) E1
 unfold n6 T86 at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨⟨m8, v9⟩, j2⟩ := h
 have W0 := n9 L m
 have U0 : ((Z2 L m).map Prod.fst).Nodup := j6.sublist (W0.map Prod.fst)
 have V0 : ∀ i ∈ ((Z2 L m).map Prod.fst).toFinset, ∃ e ∈ Z2 L m, e.1 = i := by
  intro i hi; rw [List.mem_toFinset, List.mem_map] at hi; exact hi
 have v3 : S5 f8 (l4 T) (L.map Prod.fst).toFinset ((Z2 L m).map Prod.fst).toFinset β := by
  refine ⟨fun w hw => ?_, ?_, ?_⟩
  ·obtain ⟨e, he, rfl⟩ := V0 w hw
   exact List.mem_toFinset.2 (List.mem_map_of_mem (W0.subset he))
  ·intro i hi j hj hij
   obtain ⟨J9, U7, rfl⟩ := V0 i hi
   obtain ⟨M0, X6, rfl⟩ := V0 j hj
   have t6 : (J9, J8 TD J9 (acc L 0 0).2) ≠ (M0, J8 TD M0 (acc L 0 0).2) :=
    fun m3 => hij (by rw [(Prod.mk.inj m3).1])
   rcases w5 pr _ v9 _ (List.mem_map_of_mem (f := fun e => (e, J8 TD e (acc L 0 0).2)) U7)
    _ (List.mem_map_of_mem (f := fun e => (e, J8 TD e (acc L 0 0).2)) X6) t6 with h1 | h1
   ·exact d5 M4 y9 hL (W0.subset U7) (W0.subset X6) hij h1
   ·exact r50 f8 (l4 T) (d5 M4 y9 hL (W0.subset X6) (W0.subset U7) (Ne.symm hij) h1)
  ·intro hb i hi
   obtain ⟨J9, U7, rfl⟩ := V0 i hi
   rw [hb] at j2
   simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at j2
   exact G75 M4 y9 hL (W0.subset U7)
    (j2 _ (List.mem_map_of_mem (f := fun e => (e, J8 TD e (acc L 0 0).2)) U7))
 have h1 := C5.2 _ β v3
 rw [List.toFinset_card_of_nodup j6, List.toFinset_card_of_nodup U0, List.length_map, List.length_map] at h1
 have h2 : b + 2 < L.length + ((Z2 L m).map (fun e => (e, J8 TD e (acc L 0 0).2))).length + o6 β := by
  rw [← Nat.blt_eq]; exact m8
 rw [List.length_map] at h2
 omega
theorem k1 (ok : Nat → Prop) (b t : Nat) (M4 : TD.1 = T) (y9 : Good TD) (hL : ∀ e ∈ L, Good e)
  (h : L7 TD L t = true) : ¬ G6 f8 ok T (L.map Prod.fst).toFinset b t := by
 intro E1
 unfold L7 A7 at h
 rw [Bool.and_eq_true, Bool.not_eq_true'] at h
 obtain ⟨S0, h⟩ := h
 have c70 : t = 0 := Nat.eq_of_beq_eq_true S0
 subst c70
 have hm := j92 f8 (l4 T) ok T (fun _ => rfl) E1
 obtain ⟨i, h1, h2⟩ := B4 h
 obtain ⟨M8, y0, Z25⟩ := (F2 y9 i).1 h1
 rw [M4] at y0 Z25
 obtain ⟨w, hw, G5, g17⟩ := hm ⟨i / 64, by omega⟩ ⟨i % 64, by omega⟩ y0 Z25
 obtain ⟨e, he, rfl⟩ := D0 hw
 have o8 := (F2 (hL e he) i).2 ⟨M8, G5, g17⟩
 rw [n5 i L 0 e he o8] at h2
 exact Bool.noConfusion h2
theorem Z19 (hL : ∀ e ∈ L, Good e) {i x y : Nat} (hi : i < 4096) (hx : i / 64 = x) (hy : i % 64 = y)
  (m5 : x < 64) (Z5 : y < 64) (h : (Nat.xor y5 (nl L 0)).testBit i = true) :
  Le f8 (L.map Prod.fst).toFinset ⟨x, m5⟩ ⟨y, Z5⟩ := by
 subst hx hy
 rw [y8, U9] at h
 simp only [hi, decide_true, Bool.true_xor, Bool.not_eq_true'] at h
 intro w hw h1
 obtain ⟨e, he, rfl⟩ := D0 hw
 have m3 := g16 i L h e he
 show e.1.testBit (i % 64) = true
 cases e2 : e.1.testBit (i % 64)
 ·rw [(F2 (hL e he) i).2 ⟨hi, h1, e2⟩] at m3; exact absurd m3 Bool.noConfusion
 ·rfl
theorem P11 (hL : ∀ e ∈ L, Good e) {i x y : Nat} (hi : i < 4096) (hx : i / 64 = x) (hy : i % 64 = y)
  (m5 : x < 64) (Z5 : y < 64) (h : (Nat.xor y5 (N6 L 0)).testBit i = true) :
  Le f8 (L.map Prod.fst).toFinset ⟨y, Z5⟩ ⟨x, m5⟩ := by
 subst hx hy
 rw [y8, U9] at h
 simp only [hi, decide_true, Bool.true_xor, Bool.not_eq_true'] at h
 intro w hw h1
 obtain ⟨e, he, rfl⟩ := D0 hw
 have m3 := L17 i L h e he
 show e.1.testBit (i / 64) = true
 cases e2 : e.1.testBit (i / 64)
 ·rw [(U94 (hL e he) i).2 ⟨hi, h1, e2⟩] at m3; exact absurd m3 Bool.noConfusion
 ·rfl
def Inv (L : List L3) (T E j : Nat) : Prop :=
  (∀ i, 64 ≤ i → E.testBit i = false) ∧
    ∀ r (E1 : r < 64), E.testBit r = true → O1 f8 (l4 T) (L.map Prod.fst).toFinset j ⟨r, E1⟩
theorem R96 (M4 : TD.1 = T) (y9 : Good TD) (hL : ∀ e ∈ L, Good e) {E j : Nat} (K77 : Inv L T E j) :
  Inv L T (u9 (Nat.xor y5 (nl L 0)) (Nat.xor y5 (N6 L 0)) TD.1 (Nat.xor TD.2.2.2.1 l8) E) (j + 1) := by
 refine ⟨fun i hi => ?_, fun r E1 h => ?_⟩
 ·unfold u9 Q2
  rw [e6, S3]
  simp only [show ¬ i < 64 by omega, decide_false, Bool.and_false]
 unfold u9 Q2 at h
 rw [e6, Bool.and_eq_true] at h
 obtain ⟨Z1, t5, O22⟩ := (V23 _ _).1 h.1
 rw [e6, Bool.and_eq_true] at O22
 obtain ⟨u74, e40⟩ := O22
 have h86 : r + 64 * Z1 < 4096 := by omega
 have Q87 := Z19 hL h86 (show (r + 64 * Z1) / 64 = Z1 by omega) (show (r + 64 * Z1) % 64 = r by omega) t5 E1 u74
 obtain ⟨J4, b17, O85, D23⟩ := (N51 _ _).1 e40
 rw [e6, Bool.and_eq_true] at D23
 obtain ⟨p9, J97⟩ := D23
 rw [y8, (y9 _).2.2.1, f5] at J97
 have b38 : decide (r + 64 * Z1 - J4 < 4096) = true ∧ decide ((r + 64 * Z1 - J4) % 64 = 0) = true ∧
   TD.1.testBit ((r + 64 * Z1 - J4) / 64) = false := by
  revert J97
  cases decide (r + 64 * Z1 - J4 < 4096) <;> cases decide ((r + 64 * Z1 - J4) % 64 = 0) <;>
   cases TD.1.testBit ((r + 64 * Z1 - J4) / 64) <;> simp
 obtain ⟨A49, a26, e9⟩ := b38
 have H98 := of_decide_eq_true A49
 have n39 := of_decide_eq_true a26
 have J9 : r + 64 * Z1 - J4 = 64 * Z1 := by omega
 rw [J9] at p9 e9
 rw [show 64 * Z1 / 64 = Z1 by omega, M4] at e9
 unfold K22 at p9
 rw [e6, Bool.and_eq_true] at p9
 obtain ⟨H79, -⟩ := p9
 obtain ⟨p, hp, hP⟩ := (M9 _ _).1 H79
 rw [e6, Bool.and_eq_true] at hP
 obtain ⟨w68, w7⟩ := hP
 have b45 : 64 * Z1 + p < 4096 := by omega
 have D44 := P11 hL b45 (show (64 * Z1 + p) / 64 = Z1 by omega) (show (64 * Z1 + p) % 64 = p by omega) t5 hp w68
 obtain ⟨k, hk, E39, a50⟩ := (P83 _ _).1 w7
 rw [e6, Bool.and_eq_true] at a50
 obtain ⟨z2, b7⟩ := a50
 have m8 : 64 * Z1 + p - 64 * k < 64 := by
  by_contra hc
  rw [K77.1 _ (by omega)] at z2
  exact Bool.noConfusion z2
 rw [show 64 * Z1 + p - 64 * k = p by omega] at z2 b7
 rw [M4] at b7
 exact ⟨⟨p, hp⟩, ⟨Z1, t5⟩, K77.2 p hp z2, b7, D44, e9, Q87⟩
theorem B59 (M4 : TD.1 = T) (y9 : Good TD) (hL : ∀ e ∈ L, Good e) :
    ∀ (n : Nat) {E j : Nat}, Inv L T E j →
      Inv L T (P3 (Nat.xor y5 (nl L 0)) (Nat.xor y5 (N6 L 0)) TD.1 (Nat.xor TD.2.2.2.1 l8) n E) (j + n)
  | 0, _, _, h => h
  | n + 1, E, j, h => by
    have := B59 M4 y9 hL n (R96 M4 y9 hL h)
    rw [show j + 1 + n = j + (n + 1) by omega] at this
    exact this
theorem i50 (ok : Nat → Prop) (b t : Nat) (M4 : TD.1 = T) (y9 : Good TD) (hL : ∀ e ∈ L, Good e)
  (h : e7 TD L t = true) : ¬ G6 f8 ok T (L.map Prod.fst).toFinset b t := by
 intro g9
 have hI : Inv L T y6 0 := ⟨fun i hi => by rw [S3]; exact decide_eq_false (by omega), fun _ _ _ => trivial⟩
 have K3 := B59 M4 y9 hL (2 ^ t) hI
 rw [Nat.zero_add] at K3
 unfold e7 n49 at h
 rw [Bool.not_eq_true'] at h
 obtain ⟨r, i8⟩ := Nat.exists_testBit_of_ne_zero (Nat.ne_of_beq_eq_false h)
 have E1 : r < 64 := by
  by_contra hc
  rw [K3.1 r (by omega)] at i8
  exact Bool.noConfusion i8
 exact o18 f8 (l4 T) ok T (fun _ => rfl) g9 ⟨r, E1⟩ (K3.2 r E1 i8)
theorem W7 (ok : Nat → Prop) (b t : Nat) (j6 : (L.map Prod.fst).Nodup)
    (h : a6 L b = true) : ¬ G6 f8 ok T (L.map Prod.fst).toFinset b t := by
  intro E1
  have C5 := J5 f8 (l4 T) ok T (fun _ => rfl) E1
  have v3 : S5 f8 (l4 T) (L.map Prod.fst).toFinset ∅ true :=
    ⟨Finset.empty_subset _, fun i hi => absurd hi (Finset.notMem_empty i),
      fun _ i hi => absurd hi (Finset.notMem_empty i)⟩
  have h1 := C5.2 ∅ true v3
  rw [List.toFinset_card_of_nodup j6, List.length_map, Finset.card_empty] at h1
  unfold a6 at h
  rw [Nat.blt_eq] at h
  simp only [o6] at h1
  omega
end B43
end r3
namespace y2
def x5 : Nat := 2 ^ 64 - 1
theorem t8 (p : Nat) : x5.testBit p = decide (p < 64) := Nat.testBit_two_pow_sub_one 64 p
theorem g6 : x5 < 2 ^ 64 := by unfold x5; omega
theorem l87 (a : Nat) (ha : a < 2 ^ 64) : x5 ^^^ a < 2 ^ 64 := Nat.xor_lt_two_pow g6 ha
theorem C3 (y : Nat) (hy : y < 2 ^ 64) : y &&& x5 = y := by
 unfold x5; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hy]
def bitsOf : List Bool → Nat
 | [] => 0
 | b :: l => cond b 1 0 + 2 * bitsOf l
theorem c69 : ∀ (l : List Bool) (n : Nat), (bitsOf l).testBit n = l.getD n false
  | [], n => by simp [bitsOf]
  | b :: l, 0 => by
      have h : (cond b 1 0 + 2 * bitsOf l) % 2 = cond b 1 0 := by cases b <;> simp only [cond] <;> omega
      simp only [bitsOf, Nat.testBit_zero, h, List.getD_cons_zero]
      cases b <;> rfl
  | b :: l, n + 1 => by
      have h : (cond b 1 0 + 2 * bitsOf l) / 2 = bitsOf l := by cases b <;> simp only [cond] <;> omega
      rw [bitsOf, Nat.testBit_succ, h, List.getD_cons_succ, c69 l n]
theorem C75 : ∀ (l : List Bool), bitsOf l < 2 ^ l.length
  | [] => by simp [bitsOf]
  | b :: l => by
      have := C75 l
      rw [bitsOf, List.length_cons, Nat.pow_succ]
      generalize 2 ^ l.length = m at *
      cases b <;> simp only [cond] <;> omega
theorem getD_eq (l : List Bool) (n : Nat) : l.getD n false = (l[n]?).getD false := by
 rw [List.getD_eq_getElem?_getD]
def t7 (i : Nat) : Nat := ((List.range 64).filter (fun p => p.testBit i)).foldr (fun p acc => acc ||| (1 <<< p)) 0
def Q6 : List Nat := (List.range 6).map t7
theorem R69 : ∀ i < 6, t7 i = bitsOf ((List.range 64).map (fun p => p.testBit i)) := by
 decide +kernel
theorem R65 (i : Nat) (hi : i < 6) : t7 i < 2 ^ 64 := by
 rw [R69 i hi]
 have := C75 ((List.range 64).map (fun p => p.testBit i))
 simpa using this
theorem g24 (i : Nat) (hi : i < 6) (p : Nat) (hp : p < 64) : (t7 i).testBit p = p.testBit i := by
 rw [R69 i hi, c69, getD_eq, List.getElem?_map, List.getElem?_range hp]; rfl
theorem A6 : ∀ v ∈ Q6, v < 2 ^ 64 := by
 intro v hv
 simp only [Q6, List.mem_map, List.mem_range] at hv
 obtain ⟨i, hi, rfl⟩ := hv
 exact R65 i hi
open PEqualNP.CircuitLowerBounds in
def n8 : GateOp → List Nat → Nat
 | GateOp.and, xs => xs.foldr (fun x y => x &&& y) x5
 | GateOp.or, xs => xs.foldr (fun x y => x ||| y) 0
 | GateOp.not, xs => x5 ^^^ xs.headD 0
 | _, _ => 0
open PEqualNP.CircuitLowerBounds in
def A1 (w : List Nat) (g : Gate) : List Nat := w ++ [n8 g.op (g.inputs.map fun i => w.getD i 0)]
open PEqualNP.CircuitLowerBounds in
def d4 (P6 : List Gate) : List Nat := P6.foldl A1 Q6
open PEqualNP.CircuitLowerBounds in
def v8 (op : GateOp) : Prop := op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not
def M5 (p : Nat) : List Bool := List.ofFn (fun i : Fin 6 => p.testBit i)
theorem M74 : ∀ p < 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => p.testBit i) = p := by
 simp only [PEqualNP.MetaComplexity.tableIndex, Fin.sum_univ_six]
 decide +kernel
theorem k50 (p : Nat) (hp : p < 64) : ∀ xs : List Nat,
    (xs.foldr (fun x y => x &&& y) x5).testBit p = (xs.map fun v => v.testBit p).all id
  | [] => by simp [t8, hp]
  | x :: xs => by
      rw [List.foldr_cons, Nat.testBit_and, k50 p hp xs]; simp
theorem Y41 (p : Nat) : ∀ xs : List Nat,
    (xs.foldr (fun x y => x ||| y) 0).testBit p = (xs.map fun v => v.testBit p).any id
  | [] => by simp
  | x :: xs => by
      rw [List.foldr_cons, Nat.testBit_or, Y41 p xs]; simp
open PEqualNP.CircuitLowerBounds in
theorem z87 (op : GateOp) (j8 : v8 op) (xs : List Nat) (p : Nat) (hp : p < 64) :
  (n8 op xs).testBit p = op.eval (xs.map fun v => v.testBit p) := by
 rcases j8 with rfl | rfl | rfl
 ·exact k50 p hp xs
 ·exact Y41 p xs
 ·show (x5 ^^^ xs.headD 0).testBit p = !((xs.map fun v => v.testBit p).headD false)
  rw [Nat.testBit_xor, t8, decide_eq_true hp]
  cases xs <;> simp
theorem k47 : ∀ xs : List Nat, xs.foldr (fun x y => x &&& y) x5 < 2 ^ 64
 | [] => g6
 | x :: xs => Nat.and_lt_two_pow x (k47 xs)
theorem Y22 : ∀ xs : List Nat, (∀ v ∈ xs, v < 2 ^ 64) → xs.foldr (fun x y => x ||| y) 0 < 2 ^ 64
 | [], _ => by decide
 | x :: xs, h => Nat.or_lt_two_pow (h x (by simp)) (Y22 xs (fun v hv => h v (by simp [hv])))
open PEqualNP.CircuitLowerBounds in
theorem Z3 (op : GateOp) (xs : List Nat) (h : ∀ v ∈ xs, v < 2 ^ 64) : n8 op xs < 2 ^ 64 := by
  cases op with
  | and => exact k47 xs
  | or => exact Y22 xs h
  | not =>
    apply l87
    cases xs with
    | nil => show 0 < 2 ^ 64; decide
    | cons x xs => exact h x (by simp)
  | mod m => show 0 < 2 ^ 64; decide
  | maj => show 0 < 2 ^ 64; decide
theorem K4 (w : List Nat) (p i : Nat) : (w.getD i 0).testBit p = (w.map fun v => v.testBit p).getD i false := by
 rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
 cases w[i]? <;> simp
theorem W8 (w : List Nat) (hw : ∀ v ∈ w, v < 2 ^ 64) (i : Nat) : w.getD i 0 < 2 ^ 64 := by
 rw [List.getD_eq_getElem?_getD]
 cases h : w[i]? with
 | none => show 0 < 2 ^ 64; decide
 | some v => exact hw v (List.mem_of_getElem? h)
open PEqualNP.CircuitLowerBounds in
theorem Y8 (p : Nat) (hp : p < 64) : ∀ (P6 : List Gate) (w : List Nat) (w' : List Bool),
    (∀ g ∈ P6, v8 g.op) → w.map (fun v => v.testBit p) = w' → (∀ v ∈ w, v < 2 ^ 64) →
    (P6.foldl A1 w).map (fun v => v.testBit p) =
      P6.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w' ∧
    ∀ v ∈ P6.foldl A1 w, v < 2 ^ 64
  | [], w, w', _, h, R0 => ⟨h, R0⟩
  | g :: P6, w, w', j8, h, R0 => by
      rw [List.foldl_cons, List.foldl_cons]
      apply Y8 p hp P6
      · exact fun g' hg' => j8 g' (by simp [hg'])
      · rw [A1, List.map_append, h, List.map_cons, List.map_nil,
          z87 g.op (j8 g (by simp)) _ p hp, List.map_map]
        congr 3
        apply List.map_congr_left
        intro i _
        simp only [Function.comp, K4, h]
      · intro v hv
        rw [A1, List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact R0 v hv
        · apply Z3
          intro x hx
          simp only [List.mem_map] at hx
          obtain ⟨i, _, rfl⟩ := hx
          exact W8 w R0 i
theorem x29 (p : Nat) (hp : p < 64) : Q6.map (fun v => v.testBit p) = M5 p := by
 simp only [Q6, List.map_map, M5]
 have : ∀ i ∈ List.range 6, ((fun v : Nat => v.testBit p) ∘ t7) i = p.testBit i := by
  intro i hi; exact g24 i (List.mem_range.mp hi) p hp
 rw [List.map_congr_left this]
 rfl
theorem g7 (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : ∀ p < 64, x.testBit p = y.testBit p) :
  x = y := by
 apply Nat.eq_of_testBit_eq
 intro p
 rcases Nat.lt_or_ge p 64 with hp | hp
 ·exact h p hp
 ·rw [Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hp)),
   Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hp))]
open PEqualNP.CircuitLowerBounds in
theorem Y26 (T s : Nat) (M4 : T < 2 ^ 64)
    (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x => T.testBit (PEqualNP.MetaComplexity.tableIndex x)) s) :
    ∃ (P6 : List Gate) (o : Nat), (∀ g ∈ P6, v8 g.op ∧ g.inputs.length ≤ 2) ∧ P6.length ≤ s ∧
      (d4 P6).getD o 0 = T ∧ ∀ v ∈ d4 P6, v < 2 ^ 64 := by
  obtain ⟨C, G7, K8, Z8⟩ := h
  have j8 : ∀ g ∈ C.gates, v8 g.op := by
    intro g hg
    have := (G7 g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact this
  have m8 := (Y8 0 (by decide) C.gates Q6 _ j8 rfl A6).2
  refine ⟨C.gates, C.output, fun g hg => ⟨j8 g hg, (G7 g hg).2⟩, K8, ?_, m8⟩
  apply g7 _ _ (W8 _ m8 _) M4
  intro p hp
  have hw := (Y8 p hp C.gates Q6 (M5 p) j8 (x29 p hp) A6).1
  have he : C.eval (M5 p) = T.testBit (PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => p.testBit i)) :=
    Z8 (fun i : Fin 6 => p.testBit i)
  rw [M74 p hp] at he
  rw [← he, K4]
  show _ = (C.wires (M5 p)).getD C.output false
  unfold Circuit.wires
  rw [← hw]
abbrev Q7 := PEqualNP.CircuitLowerBounds.GateOp × List Nat
def p8 (g : Q7) : Nat := n8 g.1 g.2
def W9 (L : List Q7) : List Nat := L.map p8
def A8 : List Nat → List Q7 → Prop
 | _, [] => True
 | A, g :: L => (∀ x ∈ g.2, x ∈ A ∨ x = 0 ∨ x = x5) ∧ A8 (A ++ [p8 g]) L
open PEqualNP.CircuitLowerBounds in
def k6 : List Nat → List Gate → List Q7
 | _, [] => []
 | w, g :: P6 => (g.op, g.inputs.map fun i => w.getD i 0) :: k6 (A1 w g) P6
open PEqualNP.CircuitLowerBounds in
theorem o2 : ∀ (P6 : List Gate) (w : List Nat),
    A8 w (k6 w P6) ∧ w ++ W9 (k6 w P6) = P6.foldl A1 w ∧ (k6 w P6).length = P6.length ∧
    ∀ g ∈ k6 w P6, ∃ M6 ∈ P6, g.1 = M6.op ∧ g.2.length = M6.inputs.length
  | [], w => ⟨trivial, by simp [W9, k6], rfl, by simp [k6]⟩
  | g :: P6, w => by
      obtain ⟨h1, h2, o8, U4⟩ := o2 P6 (A1 w g)
      refine ⟨⟨?_, h1⟩, ?_, by simp [k6, o8], ?_⟩
      · intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨i, _, rfl⟩ := hx
        rw [List.getD_eq_getElem?_getD]
        cases h : w[i]? with
        | none => exact Or.inr (Or.inl rfl)
        | some v => exact Or.inl (List.mem_of_getElem? h)
      · rw [List.foldl_cons, ← h2, k6, W9, List.map_cons, A1]
        simp [W9, p8]
      · intro g' hg'
        simp only [k6, List.mem_cons] at hg'
        rcases hg' with rfl | hg'
        · exact ⟨g, by simp, rfl, by simp⟩
        · obtain ⟨M6, q9, e1, e2⟩ := U4 g' hg'
          exact ⟨M6, by simp [q9], e1, e2⟩
theorem X11 (T : Nat) (T6 : T ≠ 0)
    (P6 : List PEqualNP.CircuitLowerBounds.Gate) (o : Nat)
    (hg : ∀ g ∈ P6, v8 g.op ∧ g.inputs.length ≤ 2) (S9 : (d4 P6).getD o 0 = T) :
    ∃ L : List Q7, A8 Q6 L ∧ L.length = P6.length ∧ (∀ g ∈ L, v8 g.1 ∧ g.2.length ≤ 2) ∧
      T ∈ Q6 ++ W9 L := by
  obtain ⟨h1, h2, o8, U4⟩ := o2 P6 Q6
  refine ⟨k6 Q6 P6, h1, o8, ?_, ?_⟩
  · intro g hg'
    obtain ⟨M6, q9, e1, e2⟩ := U4 g hg'
    rw [e1, e2]; exact hg M6 q9
  · rw [h2]
    rw [d4, List.getD_eq_getElem?_getD] at S9
    cases h : (P6.foldl A1 Q6)[o]? with
    | none => rw [h] at S9; exact absurd S9.symm T6
    | some v => rw [h] at S9; subst S9; exact List.mem_of_getElem? h
open PEqualNP.CircuitLowerBounds in
def q6 : List Nat → List Q7 → Prop
  | _, [] => True
  | A, g :: L => p8 g ∉ A ∧ (p8 g ≠ 0 ∧ p8 g ≠ x5) ∧
      ((∃ x y, (g.1 = GateOp.and ∨ g.1 = GateOp.or) ∧ g.2 = [x, y] ∧ x ∈ A ∧ y ∈ A ∧ x ≠ y ∧ x ≠ x5 ^^^ y) ∨
       (∃ x, g.1 = GateOp.not ∧ g.2 = [x] ∧ x ∈ A)) ∧
      (L = [] ∨ ∃ g' ∈ L, p8 g ∈ g'.2) ∧ q6 (A ++ [p8 g]) L
def x7 (C : List Nat) (u : Nat) : Prop := u ∈ C ∨ u = 0 ∨ u = x5
open PEqualNP.CircuitLowerBounds in
def Q8 : Q7 → Q7
 | (GateOp.not, xs) => (GateOp.not, [xs.headD 0])
 | g => g
def s7 (C : List Nat) (u : Nat) : Bool := decide (u ∈ C) || u == 0 || u == x5
def f4 (T u : Nat) (R : List Q7) : Bool := (R.isEmpty && u == T) || R.any (fun g' => decide (u ∈ g'.2))
def L9 (T : Nat) : List Nat → List Q7 → List Q7
  | _, [] => []
  | C, g :: L =>
    if s7 C (p8 g) then L9 T C L
    else if f4 T (p8 g) (L9 T (C ++ [p8 g]) L) then Q8 g :: L9 T (C ++ [p8 g]) L
    else L9 T (C ++ [p8 g]) L
theorem x8 (T : Nat) (C : List Nat) (g : Q7) (L : List Q7) : L9 T C (g :: L) =
  if s7 C (p8 g) then L9 T C L
  else if f4 T (p8 g) (L9 T (C ++ [p8 g]) L) then Q8 g :: L9 T (C ++ [p8 g]) L
  else L9 T (C ++ [p8 g]) L := rfl
theorem v7 (C : List Nat) (u : Nat) : s7 C u = true ↔ x7 C u := by
 simp [s7, x7, or_assoc]
theorem V1 (T u : Nat) (R : List Q7) : f4 T u R = true ↔ (R = [] ∧ u = T) ∨ ∃ g' ∈ R, u ∈ g'.2 := by
 simp [f4, List.any_eq_true]
open PEqualNP.CircuitLowerBounds in
theorem F4 (g : Q7) : p8 (Q8 g) = p8 g := by
 obtain ⟨o, l⟩ := g
 cases o <;> rfl
theorem H4 (T : Nat) : ∀ (L : List Q7) (C : List Nat), (L9 T C L).length ≤ L.length
  | [], _ => by simp [L9]
  | g :: L, C => by
      rw [x8]
      have h1 := H4 T L C
      have h2 := H4 T L (C ++ [p8 g])
      split
      · simp; omega
      · split
        · simp; omega
        · simp; omega
theorem o3 (T : Nat) : ∀ (L : List Q7) (C : List Nat), L9 T C L ≠ [] →
    (W9 (L9 T C L)).getLast? = some T
  | [], _, h => absurd rfl h
  | g :: L, C, h => by
      rw [x8] at h ⊢
      split
      · rw [if_pos (by assumption)] at h; exact o3 T L C h
      · rw [if_neg (by assumption)] at h
        split
        · rename_i hk
          rw [V1] at hk
          cases g9 : L9 T (C ++ [p8 g]) L with
          | nil =>
            rw [g9] at hk
            rcases hk with ⟨_, hu⟩ | ⟨g', hg', _⟩
            · simp [W9, F4, hu]
            · simp at hg'
          | cons D68 R =>
            have := o3 T L (C ++ [p8 g]) (by rw [g9]; simp)
            rw [g9] at this
            simpa [W9, List.getLast?_cons_cons] using this
        · rw [if_neg (by assumption)] at h; exact o3 T L _ h
theorem K75 {C : List Nat} {x : Nat} (u : Nat) (h : x7 C x) : x7 (C ++ [u]) x := by
 rcases h with h | h | h
 ·exact Or.inl (List.mem_append_left _ h)
 ·exact Or.inr (Or.inl h)
 ·exact Or.inr (Or.inr h)
theorem w9 {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) {x : Nat} (h : x7 C x) : x < 2 ^ 64 := by
 rcases h with h | rfl | rfl
 ·exact hC x h
 ·exact Nat.two_pow_pos 64
 ·exact g6
theorem w3 (T : Nat) (M1 : T ≠ 0) (O6 : T ≠ x5) : ∀ (L : List Q7) (C D : List Nat), A8 D L →
    (∀ x ∈ D, x7 C x) → T ∈ D ++ W9 L → L9 T C L = [] → T ∈ C
  | [], C, D, _, hD, M4, _ => by
      simp [W9] at M4
      rcases hD T M4 with h | h | h
      · exact h
      · exact absurd h M1
      · exact absurd h O6
  | g :: L, C, D, ⟨_, hw⟩, hD, M4, h => by
      have w37 : T ∈ (D ++ [p8 g]) ++ W9 L := by simpa [W9] using M4
      rw [x8] at h
      split at h
      · rename_i hd
        rw [v7] at hd
        apply w3 T M1 O6 L C _ hw _ w37 h
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hD x hx
        · rw [List.mem_singleton] at hx; subst hx; exact hd
      · split at h
        · cases h
        · rename_i hk
          have hC := w3 T M1 O6 L (C ++ [p8 g]) _ hw (fun x hx => by
            rcases List.mem_append.mp hx with hx | hx
            · exact K75 _ (hD x hx)
            · rw [List.mem_singleton] at hx; subst hx; exact Or.inl (List.mem_append_right _ (by simp))) w37 h
          rcases List.mem_append.mp hC with hC | hC
          · exact hC
          · rw [List.mem_singleton] at hC
            exact absurd ((V1 _ _ _).mpr (Or.inl ⟨h, hC.symm⟩)) hk
theorem i0 (y : Nat) (hy : y < 2 ^ 64) (p : Nat) (hp : 64 ≤ p) : y.testBit p = false :=
 Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hp))
theorem z68 (y : Nat) (hy : y < 2 ^ 64) : x5 &&& y = y := by
 rw [Nat.and_comm]; exact C3 y hy
theorem L13 (y : Nat) (hy : y < 2 ^ 64) : x5 ||| y = x5 := by
 apply Nat.eq_of_testBit_eq; intro p
 rw [Nat.testBit_or, t8]
 rcases Nat.lt_or_ge p 64 with h | h
 ·simp [h]
 ·simp [Nat.not_lt.mpr h, i0 y hy p h]
theorem u83 (y : Nat) (hy : y < 2 ^ 64) : (x5 ^^^ y) &&& y = 0 := by
 apply Nat.eq_of_testBit_eq; intro p
 rw [Nat.testBit_and, Nat.testBit_xor, t8, Nat.zero_testBit]
 rcases Nat.lt_or_ge p 64 with h | h
 ·cases y.testBit p <;> simp [h]
 ·simp [Nat.not_lt.mpr h, i0 y hy p h]
theorem l48 (y : Nat) (hy : y < 2 ^ 64) : (x5 ^^^ y) ||| y = x5 := by
 apply Nat.eq_of_testBit_eq; intro p
 rw [Nat.testBit_or, Nat.testBit_xor, t8]
 rcases Nat.lt_or_ge p 64 with h | h
 ·cases y.testBit p <;> simp [h]
 ·simp [Nat.not_lt.mpr h, i0 y hy p h]
theorem k20 {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) (x y : Nat) (hx : x7 C x) (hy : x7 C y)
  (hu : ¬ x7 C (x &&& y)) : x ∈ C ∧ y ∈ C ∧ x ≠ y ∧ x ≠ x5 ^^^ y := by
 have K2 := w9 hC hx
 have K1 := w9 hC hy
 refine ⟨?_, ?_, ?_, ?_⟩
 ·rcases hx with h | rfl | rfl
  ·exact h
  ·exact absurd (Or.inr (Or.inl (Nat.zero_and y))) hu
  ·exact absurd (by rw [z68 y K1]; exact hy) hu
 ·rcases hy with h | rfl | rfl
  ·exact h
  ·exact absurd (Or.inr (Or.inl (Nat.and_zero x))) hu
  ·exact absurd (by rw [C3 x K2]; exact hx) hu
 ·rintro rfl; exact hu (by rw [Nat.and_self]; exact hx)
 ·intro e; subst e; exact hu (Or.inr (Or.inl (u83 y K1)))
theorem t35 {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) (x y : Nat) (hx : x7 C x) (hy : x7 C y)
  (hu : ¬ x7 C (x ||| y)) : x ∈ C ∧ y ∈ C ∧ x ≠ y ∧ x ≠ x5 ^^^ y := by
 have K2 := w9 hC hx
 have K1 := w9 hC hy
 refine ⟨?_, ?_, ?_, ?_⟩
 ·rcases hx with h | rfl | rfl
  ·exact h
  ·exact absurd (by rw [Nat.zero_or]; exact hy) hu
  ·exact absurd (Or.inr (Or.inr (L13 y K1))) hu
 ·rcases hy with h | rfl | rfl
  ·exact h
  ·exact absurd (by rw [Nat.or_zero]; exact hx) hu
  ·exact absurd (Or.inr (Or.inr (by rw [Nat.or_comm]; exact L13 x K2))) hu
 ·rintro rfl; exact hu (by rw [Nat.or_self]; exact hx)
 ·intro e; subst e; exact hu (Or.inr (Or.inr (l48 y K1)))
theorem V92 {C : List Nat} (x : Nat) (hx : x7 C x) (hu : ¬ x7 C (x5 ^^^ x)) : x ∈ C := by
 rcases hx with h | rfl | rfl
 ·exact h
 ·exact absurd (Or.inr (Or.inr (Nat.xor_zero x5))) hu
 ·exact absurd (Or.inr (Or.inl (Nat.xor_self x5))) hu
open PEqualNP.CircuitLowerBounds in
theorem shape {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) (g : Q7) (j8 : v8 g.1) (R0 : g.2.length ≤ 2)
    (u0 : ∀ x ∈ g.2, x7 C x) (hu : ¬ x7 C (p8 g)) :
    (∃ x y, ((Q8 g).1 = GateOp.and ∨ (Q8 g).1 = GateOp.or) ∧ (Q8 g).2 = [x, y] ∧ x ∈ C ∧ y ∈ C ∧
      x ≠ y ∧ x ≠ x5 ^^^ y) ∨ (∃ x, (Q8 g).1 = GateOp.not ∧ (Q8 g).2 = [x] ∧ x ∈ C) := by
  obtain ⟨o, l⟩ := g
  simp only at j8 R0 u0
  rcases j8 with rfl | rfl | rfl
  · rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
    · exact absurd (Or.inr (Or.inr rfl)) hu
    · exfalso; apply hu
      show x7 C (x &&& x5)
      rw [C3 x (w9 hC (u0 x (by simp)))]; exact u0 x (by simp)
    · left
      have e : p8 (GateOp.and, [x, y]) = x &&& y := by
        show x &&& (y &&& x5) = x &&& y
        rw [C3 y (w9 hC (u0 y (by simp)))]
      rw [e] at hu
      exact ⟨x, y, Or.inl rfl, rfl, k20 hC x y (u0 x (by simp)) (u0 y (by simp)) hu⟩
    · simp at R0
  · rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
    · exact absurd (Or.inr (Or.inl rfl)) hu
    · exfalso; apply hu
      show x7 C (x ||| 0)
      rw [Nat.or_zero]; exact u0 x (by simp)
    · left
      have e : p8 (GateOp.or, [x, y]) = x ||| y := by
        show x ||| (y ||| 0) = x ||| y
        rw [Nat.or_zero]
      rw [e] at hu
      exact ⟨x, y, Or.inr rfl, rfl, t35 hC x y (u0 x (by simp)) (u0 y (by simp)) hu⟩
    · simp at R0
  · right
    refine ⟨l.headD 0, rfl, rfl, V92 _ ?_ hu⟩
    cases l with
    | nil => exact Or.inr (Or.inl rfl)
    | cons x l => exact u0 x (by simp)
theorem w1 (T : Nat) : ∀ (L : List Q7) (C D B : List Nat), A8 D L → (∀ x ∈ D, x7 C x) →
    (∀ g ∈ L, v8 g.1 ∧ g.2.length ≤ 2) → (∀ v ∈ C, v < 2 ^ 64) → (∀ x ∈ B, x ∈ C) →
    (∀ x ∈ C, (∃ g ∈ L9 T C L, x ∈ g.2) → x ∈ B) → q6 B (L9 T C L)
  | [], _, _, _, _, _, _, _, _, _ => trivial
  | g :: L, C, D, B, ⟨G5, hw⟩, hD, hg, hC, M3, C5 => by
      have u0 : ∀ x ∈ g.2, x7 C x := by
        intro x hx
        rcases G5 x hx with h | h | h
        · exact hD x h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have K0 : ∀ g' ∈ L, v8 g'.1 ∧ g'.2.length ≤ 2 := fun g' hg' => hg g' (by simp [hg'])
      rw [x8] at C5 ⊢
      split
      · rename_i hd
        rw [if_pos hd] at C5
        rw [v7] at hd
        apply w1 T L C _ B hw _ K0 hC M3 C5
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hD x hx
        · rw [List.mem_singleton] at hx; subst hx; exact hd
      · rename_i hd
        rw [if_neg hd] at C5
        have e8 : ¬ x7 C (p8 g) := fun h => hd ((v7 _ _).mpr h)
        have W65 : ∀ x ∈ D ++ [p8 g], x7 (C ++ [p8 g]) x := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact K75 _ (hD x hx)
          · rw [List.mem_singleton] at hx; subst hx; exact Or.inl (List.mem_append_right _ (by simp))
        have S7 : ∀ v ∈ C ++ [p8 g], v < 2 ^ 64 := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact hC v hv
          · rw [List.mem_singleton] at hv; subst hv
            exact Z3 _ _ (fun x hx => w9 hC (u0 x hx))
        split
        · rename_i hk
          rw [if_pos hk] at C5
          rw [V1] at hk
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [F4]; exact fun h => e8 (Or.inl (M3 _ h))
          · rw [F4]; exact ⟨fun h => e8 (Or.inr (Or.inl h)), fun h => e8 (Or.inr (Or.inr h))⟩
          · have Q5 : ∀ x ∈ (Q8 g).2, x ∈ C → x ∈ B := fun x hx O38 =>
              C5 x O38 ⟨Q8 g, List.mem_cons_self .., hx⟩
            rcases shape hC g (hg g (by simp)).1 (hg g (by simp)).2 u0 e8 with
              ⟨x, y, j8, h2, hx, hy, l2, hc⟩ | ⟨x, j8, h2, hx⟩
            · exact Or.inl ⟨x, y, j8, h2, Q5 x (by simp [h2]) hx, Q5 y (by simp [h2]) hy, l2, hc⟩
            · exact Or.inr ⟨x, j8, h2, Q5 x (by simp [h2]) hx⟩
          · rw [F4]
            rcases hk with ⟨h, _⟩ | h
            · exact Or.inl h
            · exact Or.inr h
          · rw [F4]
            apply w1 T L (C ++ [p8 g]) _ (B ++ [p8 g]) hw W65 K0 S7
            · intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact List.mem_append_left _ (M3 x hx)
              · exact List.mem_append_right _ hx
            · intro x hx E1
              rcases List.mem_append.mp hx with hx | hx
              · obtain ⟨g', hg', F44⟩ := E1
                exact List.mem_append_left _ (C5 x hx ⟨g', List.mem_cons_of_mem _ hg', F44⟩)
              · exact List.mem_append_right _ hx
        · rename_i hk
          rw [if_neg hk] at C5
          apply w1 T L (C ++ [p8 g]) _ B hw W65 K0 S7
          · intro x hx; exact List.mem_append_left _ (M3 x hx)
          · intro x hx E1
            rcases List.mem_append.mp hx with hx | hx
            · exact C5 x hx E1
            · rw [List.mem_singleton] at hx; subst hx
              exact absurd ((V1 _ _ _).mpr (Or.inr E1)) hk
theorem normalize (T : Nat) (T6 : T ≠ 0 ∧ T ≠ 2 ^ 64 - 1) (L : List Q7) (o5 : A8 Q6 L)
    (hg : ∀ g ∈ L, v8 g.1 ∧ g.2.length ≤ 2) (M4 : T ∈ Q6 ++ W9 L) :
    ∃ E9 : List Q7, q6 Q6 E9 ∧ E9.length ≤ L.length ∧
      ((E9 = [] ∧ T ∈ Q6) ∨ (W9 E9).getLast? = some T) := by
  have R3 : ∀ x ∈ Q6, x7 Q6 x := fun x hx => Or.inl hx
  refine ⟨L9 T Q6 L, w1 T L Q6 Q6 Q6 o5 R3 hg A6 (fun x hx => hx) (fun x hx _ => hx),
    H4 T L Q6, ?_⟩
  by_cases he : L9 T Q6 L = []
  · exact Or.inl ⟨he, w3 T T6.1 T6.2 L Q6 Q6 o5 R3 M4 he⟩
  · exact Or.inr (o3 T L Q6 he)
end y2
namespace y2
open G4
def A5 (w : Nat) : Prop := w < 2 ^ 64 ∧ w ≠ 0 ∧ w ≠ y6
abbrev n4 (T : Nat) (S : List Nat) (b t : Nat) : Prop := G6 f8 A5 T S.toFinset b t
section v81
variable {W P : Type} [DecidableEq W] (ev : W → P → Bool) (ok : W → Prop) (H8 : W)
theorem l1 (b t : Nat) : G6 ev ok H8 {H8} b t := fun _ P2 => P2.1 b t
theorem v5 {S S' : Finset W} {b t : Nat} (hs : Z7 ev ok S S') (h : G6 ev ok H8 S' b t) :
  G6 ev ok H8 S b (t + 1) := fun Q P2 => P2.2.1 S S' b t hs (h Q P2)
theorem s0 {S S' : Finset W} {b t : Nat} (hs : k2 ev ok S S') (h : G6 ev ok H8 S' b t) :
  G6 ev ok H8 S (b + 1) t := fun Q P2 => P2.2.2 S S' b t hs (h Q P2)
theorem S10 {S : Finset W} {b t : Nat} (h : G6 ev ok H8 S b t) :
  ∀ b', b ≤ b' → G6 ev ok H8 S b' t := by
 refine h (fun S b t => ∀ b', b ≤ b' → G6 ev ok H8 S b' t) ⟨?_, ?_, ?_⟩
 ·intro b t b' _
  exact l1 ev ok H8 b' t
 ·intro S S' b t hs P2 b' hb
  exact v5 ev ok H8 hs (P2 b' hb)
 ·intro S S' b t hs P2 b' hb
  obtain ⟨x9, rfl⟩ : ∃ x9, b' = x9 + 1 := ⟨b' - 1, by omega⟩
  exact s0 ev ok H8 hs (P2 x9 (by omega))
theorem O55 {S : Finset W} {b t : Nat} (h : G6 ev ok H8 S b t) :
    S = {H8} ∨ (∃ t' S', t = t' + 1 ∧ Z7 ev ok S S' ∧ G6 ev ok H8 S' b t') ∨
      (∃ b' S', b = b' + 1 ∧ k2 ev ok S S' ∧ G6 ev ok H8 S' b' t) := by
  refine (h (fun S b t => (S = {H8} ∨ (∃ t' S', t = t' + 1 ∧ Z7 ev ok S S' ∧ G6 ev ok H8 S' b t') ∨
      (∃ b' S', b = b' + 1 ∧ k2 ev ok S S' ∧ G6 ev ok H8 S' b' t)) ∧ G6 ev ok H8 S b t)
    ⟨?_, ?_, ?_⟩).1
  · intro b t
    exact ⟨Or.inl rfl, l1 ev ok H8 b t⟩
  · intro S S' b t hs P2
    exact ⟨Or.inr (Or.inl ⟨t, S', rfl, hs, P2.2⟩), v5 ev ok H8 hs P2.2⟩
  · intro S S' b t hs P2
    exact ⟨Or.inr (Or.inr ⟨b, S', rfl, hs, P2.2⟩), s0 ev ok H8 hs P2.2⟩
end v81
def l6 (T : Nat) (L : List Q7) (v : Nat) : Bool := L.any (fun g => decide (v ∈ g.2)) || v == T
open PEqualNP.CircuitLowerBounds in
def z4 (g : Q7) : Bool :=
 match g.1 with
 | GateOp.not => true
 | _ => false
def g3 : List Q7 → Nat
 | [] => 0
 | g :: L => cond (z4 g) 1 0 + g3 L
def i4 : List Q7 → Nat
 | [] => 0
 | g :: L => cond (z4 g) 0 1 + i4 L
theorem U3 : ∀ L : List Q7, i4 L + g3 L = L.length
  | [] => rfl
  | g :: L => by
      have := U3 L
      simp only [i4, g3, List.length_cons]
      cases z4 g <;> simp only [cond] <;> omega
theorem z0 (T : Nat) (g : Q7) (L : List Q7) (v : Nat) :
  l6 T (g :: L) v = (decide (v ∈ g.2) || l6 T L v) := by
 simp only [l6, List.any_cons, Bool.or_assoc]
theorem N29 : y6 = x5 := by rw [F8]; rfl
theorem t74 (T : Nat) (L : List Q7) (A : List Nat) (x y u : Nat) (o : PEqualNP.CircuitLowerBounds.GateOp)
    (hu : l6 T L u = true) :
    ((A ++ [u]).filter (l6 T L)).toFinset =
      insert u (X4 (l6 T L y) y (X4 (l6 T L x) x (A.filter (l6 T ((o, [x, y]) :: L))).toFinset)) := by
  ext v
  simp only [Finset.mem_insert, z5, List.mem_toFinset, List.mem_filter, List.mem_append,
    List.mem_singleton]
  rw [z0]
  constructor
  · rintro ⟨hv | rfl, h⟩
    · exact Or.inr ⟨⟨⟨hv, by rw [h, Bool.or_true]⟩, fun e => e ▸ h⟩, fun e => e ▸ h⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨⟨⟨hv, h1⟩, h2⟩, o8⟩)
    · exact ⟨Or.inr rfl, hu⟩
    · refine ⟨Or.inl hv, ?_⟩
      by_cases ex : v = x
      · subst ex; exact h2 rfl
      · by_cases n55 : v = y
        · subst n55; exact o8 rfl
        · have e : decide (v ∈ [x, y]) = false := by simp [ex, n55]
          rw [e, Bool.false_or] at h1
          exact h1
theorem s27 (T : Nat) (L : List Q7) (A : List Nat) (x u : Nat) (o : PEqualNP.CircuitLowerBounds.GateOp)
    (hu : l6 T L u = true) :
    ((A ++ [u]).filter (l6 T L)).toFinset =
      insert u (X4 (l6 T L x) x (A.filter (l6 T ((o, [x]) :: L))).toFinset) := by
  ext v
  simp only [Finset.mem_insert, z5, List.mem_toFinset, List.mem_filter, List.mem_append,
    List.mem_singleton]
  rw [z0]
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
theorem H9 (T : Nat) (L : List Q7) (A : List Nat) (o : PEqualNP.CircuitLowerBounds.GateOp) (l : List Nat)
  (x : Nat) (hx : x ∈ A) (K2 : x ∈ l) : x ∈ (A.filter (l6 T ((o, l) :: L))).toFinset := by
 rw [List.mem_toFinset, List.mem_filter, z0]
 exact ⟨hx, by simp [K2]⟩
theorem last_cons (T : Nat) (g : Q7) (L : List Q7) (h : (W9 (g :: L)).getLast? = some T) :
  (L = [] ∧ p8 g = T) ∨ (W9 L).getLast? = some T := by
 cases L with
 | nil => left; simpa [W9] using h
 | cons g' L => right; simpa [W9, List.getLast?_cons_cons] using h
theorem D7 (T : Nat) : ∀ (L : List Q7) (A : List Nat), q6 A L → (∀ v ∈ A, v < 2 ^ 64) →
    ((L = [] ∧ T ∈ A) ∨ (W9 L).getLast? = some T) →
    G6 f8 A5 T (A.filter (l6 T L)).toFinset (i4 L) (g3 L)
  | [], A, _, _, R0 => by
      have M4 : T ∈ A := by
        rcases R0 with ⟨_, h⟩ | h
        · exact h
        · simp [W9] at h
      have e : (A.filter (l6 T [])).toFinset = {T} := by
        ext v
        simp only [List.mem_toFinset, List.mem_filter, Finset.mem_singleton, l6, List.any_nil, Bool.false_or,
          beq_iff_eq]
        constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨M4, rfl⟩
      rw [e]
      exact l1 f8 A5 T _ _
  | g :: L, A, ⟨L54, ⟨m3, hm⟩, x12, d23, Q69⟩, R3, R0 => by
      have G30 : (L = [] ∧ p8 g = T) ∨ (W9 L).getLast? = some T := by
        rcases R0 with ⟨h, _⟩ | h
        · exact absurd h (List.cons_ne_nil _ _)
        · exact last_cons T g L h
      have hu : l6 T L (p8 g) = true := by
        rcases d23 with h | ⟨g', hg', hv⟩
        · rcases G30 with ⟨_, e⟩ | h'
          · simp [l6, e]
          · subst h; simp [W9] at h'
        · simp only [l6, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
          exact Or.inl ⟨g', hg', hv⟩
      have hlast : (L = [] ∧ T ∈ A ++ [p8 g]) ∨ (W9 L).getLast? = some T := by
        rcases G30 with ⟨h, e⟩ | h
        · exact Or.inl ⟨h, by rw [e]; simp⟩
        · exact Or.inr h
      obtain ⟨o, l⟩ := g
      have B7 : ∀ (m8 : p8 (o, l) < 2 ^ 64), A5 (p8 (o, l)) := fun m8 =>
        ⟨m8, m3, by rw [N29]; exact hm⟩
      rcases x12 with ⟨x, y, F3, J19, hx, hy, l2, _⟩ | ⟨x, F3, G18, hx⟩
      · simp only at F3 J19
        subst J19
        have m8 : p8 (o, [x, y]) < 2 ^ 64 := Z3 _ _ (by
          intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl
          · exact R3 _ hx
          · exact R3 _ hy)
        have b0 : ∀ v ∈ A ++ [p8 (o, [x, y])], v < 2 ^ 64 := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact R3 v hv
          · rw [List.mem_singleton] at hv; rw [hv]; exact m8
        have q7 := D7 T L (A ++ [p8 (o, [x, y])]) Q69 b0 hlast
        rw [t74 T L A x y _ o hu] at q7
        have I1 : i4 ((o, [x, y]) :: L) = i4 L + 1 := by
          rcases F3 with rfl | rfl <;> simp only [i4, z4, cond] <;> omega
        have K6 : g3 ((o, [x, y]) :: L) = g3 L := by
          rcases F3 with rfl | rfl <;> simp only [g3, z4, cond] <;> omega
        rw [I1, K6]
        have T3 : p8 (o, [x, y]) ∉ (A.filter (l6 T ((o, [x, y]) :: L))).toFinset := by
          rw [List.mem_toFinset, List.mem_filter]
          exact fun h => L54 h.1
        rcases F3 with rfl | rfl
        · refine s0 f8 A5 T ⟨x, y, _, false, _, _, H9 T L A _ _ x hx (by simp),
            H9 T L A _ _ y hy (by simp), l2, T3, B7 m8, ?_, rfl⟩ q7
          intro i
          show (x &&& (y &&& x5)).testBit i.val = (x.testBit i.val && y.testBit i.val)
          rw [Nat.testBit_and, Nat.testBit_and, t8, decide_eq_true i.isLt, Bool.and_true]
        · refine s0 f8 A5 T ⟨x, y, _, true, _, _, H9 T L A _ _ x hx (by simp),
            H9 T L A _ _ y hy (by simp), l2, T3, B7 m8, ?_, rfl⟩ q7
          intro i
          show (x ||| (y ||| 0)).testBit i.val = (x.testBit i.val || y.testBit i.val)
          rw [Nat.or_zero, Nat.testBit_or]
      · simp only at F3 G18
        subst G18
        subst F3
        have m8 : p8 (PEqualNP.CircuitLowerBounds.GateOp.not, [x]) < 2 ^ 64 := l87 x (R3 x hx)
        have b0 : ∀ v ∈ A ++ [p8 (PEqualNP.CircuitLowerBounds.GateOp.not, [x])], v < 2 ^ 64 := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact R3 v hv
          · rw [List.mem_singleton] at hv; rw [hv]; exact m8
        have q7 := D7 T L _ Q69 b0 hlast
        rw [s27 T L A x _ _ hu] at q7
        have I1 : i4 ((PEqualNP.CircuitLowerBounds.GateOp.not, [x]) :: L) = i4 L := by
          simp only [i4, z4, cond]; omega
        have K6 : g3 ((PEqualNP.CircuitLowerBounds.GateOp.not, [x]) :: L) = g3 L + 1 := by
          simp only [g3, z4, cond]; omega
        rw [I1, K6]
        have T3 : p8 (PEqualNP.CircuitLowerBounds.GateOp.not, [x]) ∉
            (A.filter (l6 T ((PEqualNP.CircuitLowerBounds.GateOp.not, [x]) :: L))).toFinset := by
          rw [List.mem_toFinset, List.mem_filter]
          exact fun h => L54 h.1
        refine v5 f8 A5 T ⟨x, _, _, H9 T L A _ _ x hx (by simp), T3, B7 m8, ?_, rfl⟩ q7
        intro i
        show (x5 ^^^ x).testBit i.val = !x.testBit i.val
        rw [Nat.testBit_xor, t8, decide_eq_true i.isLt]
        cases x.testBit i.val <;> rfl
end y2
namespace y2
open G4
def O9 (S : List Nat) (g : Nat) : Bool := S.any (fun v => v == g) || g == 0 || g == y6
def b4 (k : Bool) (w : Nat) (S : List Nat) : List Nat := cond k S (S.filter (fun v => v != w))
def m4 (c : Bool) (a d : Nat) : Nat := cond c (a ||| d) (a &&& d)
def u4 (S : List Nat) (a : Nat) : List (List Nat) :=
 cond (O9 S (a ^^^ y6)) [] [b4 false a S ++ [a ^^^ y6], S ++ [a ^^^ y6]]
def d6 (S : List Nat) : List (List Nat) := S.flatMap (u4 S)
def pairs : List Nat → List (Nat × Nat)
 | [] => []
 | a :: l => l.map (fun d => (a, d)) ++ pairs l
def Y5 (S : List Nat) (a d g : Nat) : List (List Nat) :=
 [false, true].flatMap (fun D9 => [false, true].map (fun r9 => b4 D9 d (b4 r9 a S) ++ [g]))
def m2 (S : List Nat) (a d : Nat) (c : Bool) : List (List Nat) :=
 cond (O9 S (m4 c a d)) [] (Y5 S a d (m4 c a d))
def I3 (S : List Nat) : List (List Nat) :=
 (pairs S).flatMap (fun p => m2 S p.1 p.2 false ++ m2 S p.1 p.2 true)
def p7 (S : List Nat) (b t : Nat) : List (List Nat × Nat × Nat) :=
  (match t with
    | 0 => []
    | t' + 1 => (d6 S).map (fun c => (c, b, t'))) ++
  (match b with
    | 0 => []
    | b' + 1 => (I3 S).map (fun c => (c, b', t)))
theorem N55 {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : ∀ i : Fin 64, x.testBit i.val = y.testBit i.val) :
  x = y := g7 x y hx hy (fun p hp => h ⟨p, hp⟩)
theorem E88 : y6 < 2 ^ 64 := by rw [N29]; exact g6
theorem V28 {S : List Nat} {g : Nat} (hg : g ∉ S) (m3 : g ≠ 0) (hm : g ≠ y6) : O9 S g = false := by
 cases hb : O9 S g
 ·rfl
 ·exfalso
  simp only [O9, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hb
  rcases hb with (⟨v, hv, rfl⟩ | h) | h
  ·exact hg hv
  ·exact m3 h
  ·exact hm h
theorem C6 (k : Bool) (w : Nat) (S : List Nat) : (b4 k w S).toFinset = X4 k w S.toFinset := by
 cases k
 ·ext v
  simp only [b4, X4, cond, List.mem_toFinset, List.mem_filter, Finset.mem_erase, bne_iff_ne, ne_eq]
  exact and_comm
 ·rfl
theorem G1 (l : List Nat) (z : Nat) : (l ++ [z]).toFinset = insert z l.toFinset := by
 ext v
 simp [or_comm]
theorem U17 (r9 D9 : Bool) (a d : Nat) (X : Finset Nat) : X4 r9 a (X4 D9 d X) = X4 D9 d (X4 r9 a X) := by
 ext v
 simp only [z5]
 constructor <;> rintro ⟨⟨h1, h2⟩, o8⟩ <;> exact ⟨⟨h1, o8⟩, h2⟩
theorem O11 : ∀ (S : List Nat) (a d : Nat), a ∈ S → d ∈ S → a ≠ d → (a, d) ∈ pairs S ∨ (d, a) ∈ pairs S
  | [], _, _, ha, _, _ => by simp at ha
  | x :: l, a, d, ha, hd, H5 => by
      simp only [pairs, List.mem_append, List.mem_map, Prod.mk.injEq]
      rcases List.mem_cons.1 ha with rfl | ha'
      · rcases List.mem_cons.1 hd with rfl | hd'
        · exact absurd rfl H5
        · exact Or.inl (Or.inl ⟨d, hd', rfl, rfl⟩)
      · rcases List.mem_cons.1 hd with rfl | hd'
        · exact Or.inr (Or.inl ⟨a, ha', rfl, rfl⟩)
        · rcases O11 l a d ha' hd' H5 with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h)
theorem l65 (c : Bool) (a d i : Nat) : (m4 c a d).testBit i = s6 c (a.testBit i) (d.testBit i) := by
 cases c
 ·simp only [m4, s6, cond, Nat.testBit_and]
 ·simp only [m4, s6, cond, Nat.testBit_or]
theorem E64 (c : Bool) {a d : Nat} (ha : a < 2 ^ 64) (hd : d < 2 ^ 64) : m4 c a d < 2 ^ 64 := by
 cases c
 ·exact Nat.and_lt_two_pow a hd
 ·exact Nat.or_lt_two_pow ha hd
theorem T84 (c : Bool) (a d : Nat) : m4 c a d = m4 c d a := by
 cases c
 ·exact Nat.and_comm a d
 ·exact Nat.or_comm a d
theorem c95 (S : List Nat) (a d g : Nat) (r9 D9 : Bool) : b4 D9 d (b4 r9 a S) ++ [g] ∈ Y5 S a d g := by
 cases r9 <;> cases D9 <;> simp [Y5]
theorem c44 {S : List Nat} (R9 : ∀ w ∈ S, w < 2 ^ 64) {S' : Finset Nat}
  (h : Z7 f8 A5 S.toFinset S') : ∃ c ∈ d6 S, c.toFinset = S' := by
 obtain ⟨a, z, k, ha, B8, B7, Z8, rfl⟩ := h
 have ha' := List.mem_toFinset.1 ha
 have u91 := R9 a ha'
 have V42 : z = a ^^^ y6 := by
  apply N55 B7.1 (Nat.xor_lt_two_pow u91 E88)
  intro i
  have := Z8 i
  simp only [f8] at this
  rw [this, Nat.testBit_xor, S3, decide_eq_true i.isLt]
  cases a.testBit i.val <;> rfl
 subst V42
 have hb := V28 (S := S) (fun h => B8 (List.mem_toFinset.2 h)) B7.2.1 B7.2.2
 refine ⟨b4 k a S ++ [a ^^^ y6], List.mem_flatMap.2 ⟨a, ha', ?_⟩, ?_⟩
 ·unfold u4
  rw [hb]
  cases k <;> simp [b4]
 ·rw [G1, C6]
theorem Z88 {S : List Nat} (R9 : ∀ w ∈ S, w < 2 ^ 64) {S' : Finset Nat}
  (h : k2 f8 A5 S.toFinset S') : ∃ c ∈ I3 S, c.toFinset = S' := by
 obtain ⟨a, d, g, c, r9, D9, ha, hd, H5, hg, B7, Z8, rfl⟩ := h
 have ha' := List.mem_toFinset.1 ha
 have hd' := List.mem_toFinset.1 hd
 have E32 : g = m4 c a d := by
  apply N55 B7.1 (E64 c (R9 a ha') (R9 d hd'))
  intro i
  have := Z8 i
  simp only [f8] at this
  rw [this, l65]
 subst E32
 have hb := V28 (S := S) (fun h => hg (List.mem_toFinset.2 h)) B7.2.1 B7.2.2
 have hc : ∀ (x y : Nat), m4 c x y = m4 c a d → O9 S (m4 c x y) = false →
   ∀ r9 D9, b4 D9 y (b4 r9 x S) ++ [m4 c a d] ∈ m2 S x y false ++ m2 S x y true := by
  intro x y e A25 r9 D9
  cases c
  ·apply List.mem_append_left
   unfold m2
   rw [A25, ← e]
   exact c95 S x y _ r9 D9
  ·apply List.mem_append_right
   unfold m2
   rw [A25, ← e]
   exact c95 S x y _ r9 D9
 rcases O11 S a d ha' hd' H5 with hp | hp
 ·refine ⟨b4 D9 d (b4 r9 a S) ++ [m4 c a d], List.mem_flatMap.2 ⟨(a, d), hp, hc a d rfl hb r9 D9⟩, ?_⟩
  rw [G1, C6, C6]
 ·have e := T84 c d a
  refine ⟨b4 r9 a (b4 D9 d S) ++ [m4 c a d], List.mem_flatMap.2 ⟨(d, a), hp, hc d a e (by rw [e]; exact hb) D9 r9⟩, ?_⟩
  rw [G1, C6, C6, U17]
def N2 (x : Nat) : List Nat → List Nat
 | [] => [x]
 | y :: l => cond (Nat.ble x y) (x :: y :: l) (y :: N2 x l)
def t4 : List Nat → List Nat
 | [] => []
 | x :: l => N2 x (t4 l)
theorem T62 (x v : Nat) : ∀ l : List Nat, v ∈ N2 x l ↔ v = x ∨ v ∈ l
  | [] => by simp [N2]
  | y :: l => by
      unfold N2
      cases Nat.ble x y
      · simp only [cond, List.mem_cons, T62 x v l]
        tauto
      · simp only [cond, List.mem_cons]
theorem E23 (v : Nat) : ∀ l : List Nat, v ∈ t4 l ↔ v ∈ l
  | [] => Iff.rfl
  | x :: l => by
      simp only [t4, T62, E23 v l, List.mem_cons]
theorem Q33 (l : List Nat) : (t4 l).toFinset = l.toFinset := by
 ext v
 simp only [List.mem_toFinset, E23]
abbrev F7 := List Nat × Nat × Nat
def nth : List F7 → Nat → Option F7
 | [], _ => none
 | e :: _, 0 => some e
 | _ :: l, n + 1 => nth l n
theorem nth_mem : ∀ (l : List F7) (n : Nat) (e : F7), nth l n = some e → e ∈ l
  | [], _, _, h => by simp [nth] at h
  | x :: l, 0, e, h => by
      simp only [nth, Option.some.injEq] at h
      subst h; exact List.mem_cons_self ..
  | x :: l, n + 1, e, h => List.mem_cons_of_mem _ (nth_mem l n e h)
def R7 (D : List F7) (i : Nat) (k : F7) : Bool :=
 match nth D i with
 | some e => decide (e = (t4 k.1, k.2.1, k.2.2))
 | none => false
def T8 : List Nat → List (List Nat)
 | [] => [[]]
 | a :: l => T8 l ++ (T8 l).map (fun s => a :: s)
theorem N9 (p : Nat → Bool) : ∀ l : List Nat, l.filter p ∈ T8 l
  | [] => by simp [T8]
  | a :: l => by
      rw [List.filter_cons]
      cases p a
      · exact List.mem_append_left _ (N9 p l)
      · exact List.mem_append_right _ (List.mem_map.2 ⟨_, N9 p l, rfl⟩)
def o4 (B : Nat) : List F7 := (T8 Q6).flatMap (fun R => (List.range (B + 1)).map (fun t => (R, B - t, t)))
end y2
namespace W6
open G4 r3 y2
def S2 (k : Bool) (w : Nat) (L : List L3) : List L3 := cond k L (L.filter (fun e => !(Nat.beq e.1 w)))
theorem I5 (a w : Nat) : (!(Nat.beq a w)) = (a != w) := by
 cases h : Nat.beq a w
 ·have h' := Nat.ne_of_beq_eq_false h
  simp [h']
 ·have h' := Nat.eq_of_beq_eq_true h
  subst h'
  simp
theorem I9 (k : Bool) (w : Nat) (L : List L3) : (S2 k w L).map Prod.fst = b4 k w (L.map Prod.fst) := by
 cases k
 ·show (L.filter _).map Prod.fst = (L.map Prod.fst).filter _
  rw [List.filter_map]
  exact congrArg (List.map Prod.fst) (List.filter_congr (fun e _ => I5 e.1 w))
 ·rfl
def A4 (S : List Nat) (g : Nat) : Bool := S.any (fun v => Nat.beq v g) || Nat.beq g 0 || Nat.beq g y6
theorem w15 (a b : Nat) : Nat.beq a b = (a == b) := by
 cases h : Nat.beq a b
 ·have h' := Nat.ne_of_beq_eq_false h
  simp [h']
 ·have h' := Nat.eq_of_beq_eq_true h
  subst h'
  simp
theorem B9 (S : List Nat) (g : Nat) : A4 S g = O9 S g := by
 simp only [A4, O9, w15]
theorem t9 {k : Bool} {w : Nat} {L : List L3} {e : L3} (h : e ∈ S2 k w L) : e ∈ L := by
 cases k
 ·exact (List.mem_filter.1 h).1
 ·exact h
theorem F1 {α β γ δ : Type} (F : α → List β) (G : β → γ) (f : α → δ) (F' : δ → List γ)
    (h : ∀ a, (F a).map G = F' (f a)) : ∀ l : List α, (l.flatMap F).map G = (l.map f).flatMap F'
  | [] => rfl
  | a :: l => by
    simp only [List.flatMap_cons, List.map_append, List.map_cons, h, F1 F G f F' h l]
def f0 (L : List L3) (a : L3) : List (List L3) :=
 cond (A4 (L.map Prod.fst) (a.1 ^^^ y6)) [] [S2 false a.1 L ++ [F5 a], L ++ [F5 a]]
def r4 (L : List L3) : List (List L3) := L.flatMap (f0 L)
theorem F50 (L : List L3) (a : L3) : (f0 L a).map (List.map Prod.fst) = u4 (L.map Prod.fst) a.1 := by
 unfold f0 u4
 rw [B9]
 cases O9 (L.map Prod.fst) (a.1 ^^^ y6)
 ·simp only [Bool.cond_false, List.map_cons, List.map_nil, List.map_append, I9]
  rfl
 ·rfl
theorem Z82 (L : List L3) : (r4 L).map (List.map Prod.fst) = d6 (L.map Prod.fst) :=
 F1 _ _ _ _ (F50 L) L
def R5 : List L3 → List (L3 × L3)
 | [] => []
 | a :: l => l.map (fun d => (a, d)) ++ R5 l
theorem Y54 : ∀ L : List L3, (R5 L).map (fun p => (p.1.1, p.2.1)) = pairs (L.map Prod.fst)
  | [] => rfl
  | a :: l => by
    simp only [R5, pairs, List.map_append, List.map_map, List.map_cons, Y54 l]
    rfl
theorem U5 : ∀ (L : List L3) (p : L3 × L3), p ∈ R5 L → p.1 ∈ L ∧ p.2 ∈ L
  | [], _, h => by simp [R5] at h
  | a :: l, p, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
      exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hd⟩
    · have := U5 l p h
      exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩
def U8 (L : List L3) (a d g : L3) : List (List L3) :=
 [false, true].flatMap (fun D9 => [false, true].map (fun r9 => S2 D9 d.1 (S2 r9 a.1 L) ++ [g]))
def j3 (L : List L3) (a d : L3) (c : Bool) : List (List L3) :=
 cond (A4 (L.map Prod.fst) (m4 c a.1 d.1)) [] (U8 L a d (p5 c a d))
def E0 (L : List L3) : List (List L3) :=
 (R5 L).flatMap (fun p => j3 L p.1 p.2 false ++ j3 L p.1 p.2 true)
theorem I0 (c : Bool) (a d : L3) : (p5 c a d).1 = m4 c a.1 d.1 := by
 cases c <;> rfl
theorem u20 (L : List L3) (a d g : L3) : (U8 L a d g).map (List.map Prod.fst) = Y5 (L.map Prod.fst) a.1 d.1 g.1 := by
 simp only [U8, Y5, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.map_append,
  List.append_nil, I9]
theorem O68 (L : List L3) (a d : L3) (c : Bool) :
  (j3 L a d c).map (List.map Prod.fst) = m2 (L.map Prod.fst) a.1 d.1 c := by
 unfold j3 m2
 rw [B9]
 cases O9 (L.map Prod.fst) (m4 c a.1 d.1)
 ·simp only [Bool.cond_false]
  rw [u20, I0]
 ·rfl
theorem e41 (L : List L3) : (E0 L).map (List.map Prod.fst) = I3 (L.map Prod.fst) := by
 unfold E0 I3
 rw [← Y54]
 exact F1 (fun p : L3 × L3 => j3 L p.1 p.2 false ++ j3 L p.1 p.2 true) (List.map Prod.fst)
  (fun p : L3 × L3 => (p.1.1, p.2.1))
  (fun p : Nat × Nat => m2 (L.map Prod.fst) p.1 p.2 false ++ m2 (L.map Prod.fst) p.1 p.2 true)
  (fun p => by rw [List.map_append, O68, O68]) _
def h8 (L : List L3) (b t : Nat) : List (List L3 × Nat × Nat) :=
  (match t with
    | 0 => []
    | t' + 1 => (r4 L).map (fun c => (c, b, t'))) ++
  (match b with
    | 0 => []
    | b' + 1 => (E0 L).map (fun c => (c, b', t)))
theorem j20 (L : List L3) (b t : Nat) :
    (h8 L b t).map (fun k => (k.1.map Prod.fst, k.2)) = p7 (L.map Prod.fst) b t := by
  unfold h8 p7
  rw [List.map_append]
  congr 1
  · cases t with
    | zero => rfl
    | succ t' =>
      show List.map _ (List.map (fun c => (c, b, t')) (r4 L)) =
        List.map (fun c => (c, b, t')) (d6 (L.map Prod.fst))
      rw [← Z82, List.map_map, List.map_map]
      rfl
  · cases b with
    | zero => rfl
    | succ b' =>
      show List.map _ (List.map (fun c => (c, b', t)) (E0 L)) =
        List.map (fun c => (c, b', t)) (I3 (L.map Prod.fst))
      rw [← e41, List.map_map, List.map_map]
      rfl
theorem Z76 {L : List L3} (hL : ∀ e ∈ L, Good e) {c : List L3} (hc : c ∈ r4 L) :
  ∀ e ∈ c, Good e := by
 obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
 unfold f0 at hc
 rw [B9] at hc
 cases hb : O9 (L.map Prod.fst) (a.1 ^^^ y6)
 ·rw [hb] at hc
  simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hc
  intro e he
  rcases hc with rfl | rfl <;> rcases List.mem_append.1 he with he | he
  ·exact hL e (t9 he)
  ·rw [List.mem_singleton.1 he]; exact N22 (hL a ha)
  ·exact hL e he
  ·rw [List.mem_singleton.1 he]; exact N22 (hL a ha)
 ·rw [hb] at hc
  simp at hc
theorem o67 {L : List L3} (hL : ∀ e ∈ L, Good e) {a d g : L3} (hg : Good g) {c : List L3}
  (hc : c ∈ U8 L a d g) : ∀ e ∈ c, Good e := by
 obtain ⟨D9, -, hc⟩ := List.mem_flatMap.1 hc
 obtain ⟨r9, -, rfl⟩ := List.mem_map.1 hc
 intro e he
 rcases List.mem_append.1 he with he | he
 ·exact hL e (t9 (t9 he))
 ·rw [List.mem_singleton.1 he]; exact hg
theorem r16 {L : List L3} (hL : ∀ e ∈ L, Good e) {a d : L3} (ha : a ∈ L) (hd : d ∈ L) (cc : Bool)
  {c : List L3} (hc : c ∈ j3 L a d cc) : ∀ e ∈ c, Good e := by
 unfold j3 at hc
 rw [B9] at hc
 cases hb : O9 (L.map Prod.fst) (m4 cc a.1 d.1)
 ·rw [hb] at hc
  exact o67 hL (H40 cc (hL a ha) (hL d hd)) hc
 ·rw [hb] at hc
  simp at hc
theorem p96 {L : List L3} (hL : ∀ e ∈ L, Good e) {c : List L3} (hc : c ∈ E0 L) :
  ∀ e ∈ c, Good e := by
 obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
 have h2 := U5 L p hp
 rcases List.mem_append.1 hc with hc | hc
 ·exact r16 hL h2.1 h2.2 false hc
 ·exact r16 hL h2.1 h2.2 true hc
theorem N99 {L : List L3} (hL : ∀ e ∈ L, Good e) {b t : Nat} {k : List L3 × Nat × Nat}
    (hk : k ∈ h8 L b t) : ∀ e ∈ k.1, Good e := by
  unfold h8 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      exact Z76 hL hc
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      exact p96 hL hc
theorem A15 {S : List Nat} {g : Nat} (h : O9 S g = false) : g ∉ S := by
 intro hg
 have : S.any (fun v => v == g) = true := List.any_eq_true.2 ⟨g, hg, beq_self_eq_true g⟩
 simp only [O9, this, Bool.true_or] at h
 exact Bool.noConfusion h
theorem E5 : ∀ (l : List Nat) (g : Nat), l.Nodup → g ∉ l → (l ++ [g]).Nodup
  | [], g, _, _ => List.nodup_singleton g
  | x :: l, g, h, hg => by
    rw [List.cons_append]
    have h' := List.nodup_cons.1 h
    refine List.nodup_cons.2 ⟨?_, E5 l g h'.2 (fun hm => hg (List.mem_cons_of_mem _ hm))⟩
    intro hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h'.1 hx
    · exact hg (by rw [← List.mem_singleton.1 hx]; exact List.mem_cons_self ..)
theorem Y6 (k : Bool) (w : Nat) (S : List Nat) : (b4 k w S).Sublist S := by
 cases k
 ·exact List.filter_sublist ..
 ·exact List.Sublist.refl _
theorem J61 {L : List L3} (hL : (L.map Prod.fst).Nodup) {b t : Nat} {k : List L3 × Nat × Nat}
    (hk : k ∈ h8 L b t) : (k.1.map Prod.fst).Nodup := by
  unfold h8 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
      unfold f0 at hc
      rw [B9] at hc
      cases hb : O9 (L.map Prod.fst) (a.1 ^^^ y6)
      · rw [hb] at hc
        simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hc
        have hg := A15 hb
        rcases hc with rfl | rfl
        · show ((S2 false a.1 L ++ [F5 a]).map Prod.fst).Nodup
          rw [List.map_append, I9]
          exact E5 _ _ (hL.sublist (Y6 _ _ _)) (fun h => hg ((Y6 _ _ _).subset h))
        · show ((L ++ [F5 a]).map Prod.fst).Nodup
          rw [List.map_append]
          exact E5 _ _ hL hg
      · rw [hb] at hc
        simp at hc
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      obtain ⟨p, -, hc⟩ := List.mem_flatMap.1 hc
      have key : ∀ cc, c ∈ j3 L p.1 p.2 cc → (c.map Prod.fst).Nodup := by
        intro cc hc
        unfold j3 at hc
        rw [B9] at hc
        cases hb : O9 (L.map Prod.fst) (m4 cc p.1.1 p.2.1)
        · rw [hb] at hc
          have hg := A15 hb
          obtain ⟨D9, -, hc⟩ := List.mem_flatMap.1 hc
          obtain ⟨r9, -, rfl⟩ := List.mem_map.1 hc
          rw [List.map_append, I9, I9]
          have hs := (Y6 D9 p.2.1 _).trans (Y6 r9 p.1.1 (L.map Prod.fst))
          refine E5 _ (p5 cc p.1 p.2).1 (hL.sublist hs) ?_
          rw [I0]
          exact fun h => hg (hs.subset h)
        · rw [hb] at hc
          simp at hc
      rcases List.mem_append.1 hc with hc | hc
      · exact key false hc
      · exact key true hc
def X5 : List L3 → Nat
 | [] => 0
 | e :: l => Nat.lor e.2.2.2.2 (X5 l)
theorem n16 (i : Nat) : ∀ (l : List L3) (u : L3), u ∈ l → u.2.2.2.2.testBit i = true → (X5 l).testBit i = true
  | [], _, hu, _ => by simp at hu
  | v :: l, u, hu, h => by
    rw [X5, M2]
    rcases List.mem_cons.1 hu with rfl | hu
    · rw [h, Bool.true_or]
    · rw [n16 i l u hu h, Bool.or_true]
theorem k8 {T : Nat} {TD : L3} {L : List L3} (ok : Nat → Prop) (b t : Nat) (M4 : TD.1 = T) (y9 : Good TD)
  (hL : ∀ e ∈ L, Good e) (h : C4 TD (X5 L) = true) : ¬ G6 f8 ok T (L.map Prod.fst).toFinset b t := by
 intro E1
 have C7 := (J5 f8 (l4 T) ok T (fun _ => rfl) E1).1
 unfold C4 at h
 rw [Bool.not_eq_true'] at h
 obtain ⟨i, h1, h2⟩ := B4 h
 obtain ⟨M8, y0⟩ := (U2 y9 i).1 h1
 rw [M4] at y0
 obtain ⟨w, hw, t6⟩ := C7 ⟨i / 64, by omega⟩ ⟨i % 64, by omega⟩ y0
 obtain ⟨e, he, rfl⟩ := D0 hw
 have o8 : e.2.2.2.2.testBit i = true := (U2 (hL e he) i).2 ⟨M8, t6⟩
 rw [n16 i L e he o8] at h2
 exact Bool.noConfusion h2
def Y63 (TD : L3) (D : List F7) (L : List L3) (b t c x : Nat) : Bool :=
 match c with
 | 0 => C4 TD (X5 L)
 | 1 => a6 L b
 | 2 => L7 TD L t
 | 3 => e7 TD L t
 | 4 => n6 TD L b false x
 | 5 => n6 TD L b true x
 | _ => R7 D x (L.map Prod.fst, b, t)
def p3 (TD : L3) (D : List F7) (L : List L3) (b t H : Nat) : Bool := Y63 TD D L b t (H % 8) (H / 8 % 65536)
theorem n82 {T : Nat} {TD : L3} {D : List F7} {L : List L3} {b t H : Nat} (M4 : TD.1 = T)
    (y9 : Good TD) (hL : ∀ e ∈ L, Good e) (j6 : (L.map Prod.fst).Nodup)
    (hD : ∀ e ∈ D, e = (t4 (L.map Prod.fst), b, t) → ¬ n4 T e.1 e.2.1 e.2.2)
    (h : p3 TD D L b t H = true) : ¬ n4 T (L.map Prod.fst) b t := by
  unfold p3 at h
  generalize H % 8 = c at h
  generalize H / 8 % 65536 = x at h
  match c, h with
  | 0, h => exact k8 A5 b t M4 y9 hL h
  | 1, h => exact W7 A5 b t j6 h
  | 2, h => exact k1 A5 b t M4 y9 hL h
  | 3, h => exact i50 A5 b t M4 y9 hL h
  | 4, h => exact T2 A5 t M4 y9 hL j6 h
  | 5, h => exact T2 A5 t M4 y9 hL j6 h
  | n + 6, h =>
    change R7 D x (L.map Prod.fst, b, t) = true at h
    intro E1
    unfold R7 at h
    cases he : nth D x with
    | none => rw [he] at h; cases h
    | some e =>
      rw [he] at h
      have e1 := of_decide_eq_true h
      apply hD e (nth_mem D _ e he) e1
      rw [e1]
      show G6 f8 A5 T (t4 (L.map Prod.fst)).toFinset b t
      rw [Q33]
      exact E1
def j56 (H : Nat) : Nat := cond (Nat.blt (H % 8) 4) (H / 8) (H / 524288)
def r7 (TD : L3) (D : List F7) : List (List L3 × Nat × Nat) → Nat → Bool
 | [], _ => true
 | k :: G3, H => p3 TD D k.1 k.2.1 k.2.2 H && r7 TD D G3 (j56 H)
theorem Y0 (TD : L3) (D : List F7) : ∀ (G3 : List (List L3 × Nat × Nat)) (H : Nat), r7 TD D G3 H = true →
    ∀ k ∈ G3, ∃ H', p3 TD D k.1 k.2.1 k.2.2 H' = true
  | [], _, _, k, hk => by simp at hk
  | k0 :: G3, H, h, k, hk => by
    simp only [r7, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hk with rfl | hk
    · exact ⟨_, h.1⟩
    · exact Y0 TD D G3 _ h.2 k hk
theorem I6 : ∀ S : List Nat, (S.map mkD).map Prod.fst = S
 | [] => rfl
 | a :: l => congrArg (List.cons a) (I6 l)
def S4 : List L3 → List (List L3)
 | [] => [[]]
 | a :: l => S4 l ++ (S4 l).map (fun s => a :: s)
theorem o12 : ∀ L : List L3, (S4 L).map (List.map Prod.fst) = T8 (L.map Prod.fst)
  | [] => rfl
  | a :: l => by
    rw [List.map_cons]
    unfold S4 T8
    rw [← o12 l, List.map_append, List.map_map, List.map_map]
    rfl
theorem W1 : ∀ (L R : List L3), R ∈ S4 L → ∀ e ∈ R, e ∈ L
  | [], R, h, e, he => by
    simp only [S4, List.mem_singleton] at h
    subst h; simp at he
  | a :: l, R, h, e, he => by
    rcases List.mem_append.1 h with h | h
    · exact List.mem_cons_of_mem _ (W1 l R h e he)
    · obtain ⟨X3, R6, rfl⟩ := List.mem_map.1 h
      rcases List.mem_cons.1 he with rfl | he
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (W1 l X3 R6 e he)
def P9 : List L3 := Q6.map mkD
def R8 (B : Nat) : List (List L3 × Nat × Nat) :=
 (S4 P9).flatMap (fun R => (List.range (B + 1)).map (fun t => (R, B - t, t)))
theorem z28 (B : Nat) : (R8 B).map (fun k => (k.1.map Prod.fst, k.2)) = o4 B := by
 unfold R8 o4
 rw [F1 _ _ (List.map Prod.fst) (fun R => (List.range (B + 1)).map (fun t => (R, B - t, t)))
  (fun R => by rw [List.map_map]; rfl), o12, P9, I6]
theorem K34 {B : Nat} {k : List L3 × Nat × Nat} (hk : k ∈ R8 B) : ∀ e ∈ k.1, Good e := by
 obtain ⟨R, g9, hk⟩ := List.mem_flatMap.1 hk
 obtain ⟨t, -, rfl⟩ := List.mem_map.1 hk
 intro e he
 obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (W1 _ R g9 e he)
 exact f2 (A6 w hw)
theorem X1 : ∀ (L R : List L3), R ∈ S4 L → R.Sublist L
  | [], R, h => by
    simp only [S4, List.mem_singleton] at h
    subst h; exact List.Sublist.slnil
  | a :: l, R, h => by
    rcases List.mem_append.1 h with h | h
    · exact (X1 l R h).cons a
    · obtain ⟨X3, R6, rfl⟩ := List.mem_map.1 h
      exact (X1 l X3 R6).cons_cons a
theorem W38 : Q6.Nodup := by decide +kernel
theorem O93 {B : Nat} {k : List L3 × Nat × Nat} (hk : k ∈ R8 B) : (k.1.map Prod.fst).Nodup := by
 obtain ⟨R, g9, hk⟩ := List.mem_flatMap.1 hk
 obtain ⟨t, -, rfl⟩ := List.mem_map.1 hk
 have := (X1 _ R g9).map Prod.fst
 rw [P9, I6] at this
 exact W38.sublist this
end W6
namespace T7
open G4 r3 y2 W6
def m7 (j7 F6 : Nat) (e : L3) : Nat := Nat.land j7 (Nat.xor e.2.2.2.2 (Nat.land e.2.2.2.2 F6))
def u6 (n b' Y57 z35 J64 : Nat) : Bool := Nat.blt (b' + 1) (n + 1 - Y57) || !(Nat.beq (Nat.land z35 J64) z35)
def B5 (L : List L3) (n b' E4 sd : Nat) (a d g : L3) : List (List L3 × Bool) :=
  [false, true].flatMap (fun D9 => [false, true].map (fun r9 =>
    (S2 D9 d.1 (S2 r9 a.1 L) ++ [g],
      u6 n b' (o6 (!r9) + o6 (!D9)) (Nat.lor (cond r9 0 E4) (cond D9 0 sd)) g.2.2.2.2)))
def m9 (L : List L3) (n b' E4 sd : Nat) (a d : L3) (c : Bool) : List (List L3 × Bool) :=
 cond (A4 (L.map Prod.fst) (m4 c a.1 d.1)) [] (B5 L n b' E4 sd a d (p5 c a d))
def Y4 (L : List L3) (n b' E4 sd : Nat) (a d : L3) : List (List L3 × Bool) :=
 m9 L n b' E4 sd a d false ++ m9 L n b' E4 sd a d true
def i5 (L : List L3) (n b' j7 F6 : Nat) : List (List L3 × Bool) :=
 (R5 L).flatMap (fun p => Y4 L n b' (m7 j7 F6 p.1) (m7 j7 F6 p.2) p.1 p.2)
def l9 (t' k5 S8 : Nat) (z : L3) : Bool :=
 Nat.beq t' 0 && !(Nat.beq (Nat.land k5 (Nat.lor S8 (Nat.land z.2.1 z.2.2.2.2))) k5)
def q8 (L : List L3) (n b t' k5 S8 : Nat) (a : L3) : List (List L3 × Bool) :=
  cond (A4 (L.map Prod.fst) (a.1 ^^^ y6)) []
    [(S2 false a.1 L ++ [F5 a], Nat.blt (b + 1) n || l9 t' k5 S8 (F5 a)),
     (L ++ [F5 a], Nat.blt (b + 1) (n + 1) || l9 t' k5 S8 (F5 a))]
def k3 (L : List L3) (n b t' k5 S8 : Nat) : List (List L3 × Bool) := L.flatMap (q8 L n b t' k5 S8)
def D5 (L : List L3) (n b t j7 F6 k5 S8 : Nat) : List (List L3 × Nat × Nat × Bool) :=
  (match t with
    | 0 => []
    | t' + 1 => (k3 L n b t' k5 S8).map (fun c => (c.1, b, t', c.2))) ++
  (match b with
    | 0 => []
    | b' + 1 => (i5 L n b' j7 F6).map (fun c => (c.1, b', t, c.2)))
theorem a9 {α β γ : Type} (F : α → List β) (G : β → γ) (F' : α → List γ)
    (h : ∀ a, (F a).map G = F' a) : ∀ l : List α, (l.flatMap F).map G = l.flatMap F'
  | [] => rfl
  | a :: l => by
    simp only [List.flatMap_cons, List.map_append, h, a9 F G F' h l]
theorem t80 (L : List L3) (n b' E4 sd : Nat) (a d g : L3) :
  (B5 L n b' E4 sd a d g).map Prod.fst = U8 L a d g := rfl
theorem d38 (L : List L3) (n b' E4 sd : Nat) (a d : L3) (c : Bool) :
  (m9 L n b' E4 sd a d c).map Prod.fst = j3 L a d c := by
 unfold m9 j3
 cases A4 (L.map Prod.fst) (m4 c a.1 d.1)
 ·exact t80 L n b' E4 sd a d _
 ·rfl
theorem W78 (L : List L3) (n b' j7 F6 : Nat) : (i5 L n b' j7 F6).map Prod.fst = E0 L := by
 unfold i5 E0
 exact a9 _ _ _ (fun p => by rw [Y4, List.map_append, d38, d38]) _
theorem D90 (L : List L3) (n b t' k5 S8 : Nat) (a : L3) :
  (q8 L n b t' k5 S8 a).map Prod.fst = f0 L a := by
 unfold q8 f0
 cases A4 (L.map Prod.fst) (a.1 ^^^ y6) <;> rfl
theorem X61 (L : List L3) (n b t' k5 S8 : Nat) : (k3 L n b t' k5 S8).map Prod.fst = r4 L :=
 a9 _ _ _ (D90 L n b t' k5 S8) L
theorem K55 (L : List L3) (n b t j7 F6 k5 S8 : Nat) :
    (D5 L n b t j7 F6 k5 S8).map (fun k => (k.1, k.2.1, k.2.2.1)) = h8 L b t := by
  unfold D5 h8
  rw [List.map_append]
  congr 1
  · cases t with
    | zero => rfl
    | succ t' =>
      show List.map _ (List.map (fun c => (c.1, b, t', c.2)) (k3 L n b t' k5 S8)) =
        List.map (fun c => (c, b, t')) (r4 L)
      rw [← X61 L n b t' k5 S8, List.map_map, List.map_map]
      rfl
  · cases b with
    | zero => rfl
    | succ b' =>
      show List.map _ (List.map (fun c => (c.1, b', t, c.2)) (i5 L n b' j7 F6)) =
        List.map (fun c => (c, b', t)) (E0 L)
      rw [← W78 L n b' j7 F6, List.map_map, List.map_map]
      rfl
theorem X74 (w : Nat) : ∀ L : List L3, (L.map Prod.fst).Nodup →
    L.length ≤ (L.filter (fun e => !(Nat.beq e.1 w))).length + 1
  | [], _ => by simp
  | e :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    have K5 := X74 w l h.2
    rw [List.filter_cons]
    by_cases hw : e.1 = w
    · have d2 : ∀ x ∈ l, (!(Nat.beq x.1 w)) = true := by
        intro x hx
        rw [I5]
        simp only [bne_iff_ne, ne_eq]
        intro N8
        exact h.1 (by rw [hw, ← N8]; exact List.mem_map.2 ⟨x, hx, rfl⟩)
      have hb : ¬ ((!(Nat.beq e.1 w)) = true) := by rw [I5, hw]; simp
      rw [if_neg hb, List.filter_eq_self.2 d2, List.length_cons]
    · have hb : (!(Nat.beq e.1 w)) = true := by rw [I5]; simpa using hw
      rw [if_pos hb, List.length_cons, List.length_cons]
      omega
theorem Q1 (k : Bool) (w : Nat) (L : List L3) (h : (L.map Prod.fst).Nodup) :
  L.length ≤ (S2 k w L).length + o6 (!k) := by
 cases k
 ·exact X74 w L h
 ·simp [S2, o6]
theorem J31 (k : Bool) (w : Nat) (L : List L3) (h : (L.map Prod.fst).Nodup) : ((S2 k w L).map Prod.fst).Nodup := by
 rw [I9]
 exact h.sublist (Y6 _ _ _)
theorem f78 {w : Nat} {L : List L3} {e : L3} (h : e ∈ S2 false w L) : e ∈ L ∧ e.1 ≠ w := by
 have h' := List.mem_filter.1 h
 refine ⟨h'.1, ?_⟩
 have h2 := h'.2
 rw [I5] at h2
 simpa using h2
theorem R20 (i : Nat) : ∀ l : List L3, (X5 l).testBit i = true → ∃ u ∈ l, u.2.2.2.2.testBit i = true
  | [], h => by simp [X5] at h
  | v :: l, h => by
    rw [X5, M2] at h
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact ⟨v, List.mem_cons_self .., h⟩
    · obtain ⟨u, hu, h2⟩ := R20 i l h
      exact ⟨u, List.mem_cons_of_mem _ hu, h2⟩
theorem g42 {TD : L3} {L E9 : List L3} {a g : L3} {i : Nat} (j6 : (L.map Prod.fst).Nodup) (ha : a ∈ L)
  (hs : (m7 TD.2.2.2.2 (acc L 0 0).2 a).testBit i = true) (hg : g.2.2.2.2.testBit i = false)
  (x1 : ∀ e ∈ E9, e = g ∨ (e ∈ L ∧ e.1 ≠ a.1)) : C4 TD (X5 E9) = true := by
 unfold m7 at hs
 rw [e6, y8, e6] at hs
 have M4 : TD.2.2.2.2.testBit i = true := by
  revert hs; cases TD.2.2.2.2.testBit i <;> simp
 have R3 : a.2.2.2.2.testBit i = true := by
  revert hs; cases a.2.2.2.2.testBit i <;> simp
 have hC : (acc L 0 0).2.testBit i = false := by
  revert hs; rw [R3]; cases (acc L 0 0).2.testBit i <;> simp
 have a8 : (X5 E9).testBit i = false := by
  cases F3 : (X5 E9).testBit i
  ·rfl
  ·obtain ⟨u, hu, z7⟩ := R20 i E9 F3
   rcases x1 u hu with rfl | ⟨A3, t6⟩
   ·rw [hg] at z7; exact absurd z7 Bool.noConfusion
   ·have I64 : u ≠ a := fun h => t6 (by rw [h])
    rw [Z6 i L 0 0 u a A3 ha I64 z7 R3] at hC
    exact absurd hC Bool.noConfusion
 unfold C4
 cases hb : Nat.beq (Nat.land TD.2.2.2.2 (X5 E9)) TD.2.2.2.2
 ·rfl
 ·have he := Nat.eq_of_beq_eq_true hb
  have o8 : (Nat.land TD.2.2.2.2 (X5 E9)).testBit i = TD.2.2.2.2.testBit i := by rw [he]
  rw [e6, M4, a8] at o8
  exact absurd o8 (by decide)
theorem t94 {TD : L3} {L : List L3} {a d g : L3} {b' : Nat} (j6 : (L.map Prod.fst).Nodup)
  (ha : a ∈ L) (hd : d ∈ L) {c : List L3 × Bool}
  (hc : c ∈ B5 L L.length b' (m7 TD.2.2.2.2 (acc L 0 0).2 a) (m7 TD.2.2.2.2 (acc L 0 0).2 d) a d g)
  (hf : c.2 = true) : a6 c.1 b' = true ∨ C4 TD (X5 c.1) = true := by
 obtain ⟨D9, -, hc⟩ := List.mem_flatMap.1 hc
 obtain ⟨r9, -, rfl⟩ := List.mem_map.1 hc
 simp only [u6, Bool.or_eq_true] at hf
 rcases hf with hf | hf
 ·left
  show Nat.blt (b' + 1) (S2 D9 d.1 (S2 r9 a.1 L) ++ [g]).length = true
  rw [Nat.blt_eq] at hf ⊢
  have h1 := Q1 r9 a.1 L j6
  have h2 := Q1 D9 d.1 (S2 r9 a.1 L) (J31 r9 a.1 L j6)
  rw [List.length_append, List.length_singleton]
  omega
 ·right
  rw [Bool.not_eq_true'] at hf
  obtain ⟨i, h1, h2⟩ := B4 hf
  rw [M2] at h1
  rcases Bool.or_eq_true_iff.1 h1 with h1 | h1
  ·cases r9
   ·refine g42 j6 ha h1 h2 ?_
    intro e he
    rcases List.mem_append.1 he with he | he
    ·exact Or.inr (f78 (t9 he))
    ·exact Or.inl (List.mem_singleton.1 he)
   ·simp at h1
  ·cases D9
   ·refine g42 j6 hd h1 h2 ?_
    intro e he
    rcases List.mem_append.1 he with he | he
    ·have := f78 he
     exact Or.inr ⟨t9 this.1, this.2⟩
    ·exact Or.inl (List.mem_singleton.1 he)
   ·simp at h1
theorem U57 {TD : L3} {L : List L3} {b' : Nat} (j6 : (L.map Prod.fst).Nodup) {c : List L3 × Bool}
  (hc : c ∈ i5 L L.length b' TD.2.2.2.2 (acc L 0 0).2) (hf : c.2 = true) :
  a6 c.1 b' = true ∨ C4 TD (X5 c.1) = true := by
 obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
 have h2 := U5 L p hp
 have key : ∀ cc, c ∈ m9 L L.length b' (m7 TD.2.2.2.2 (acc L 0 0).2 p.1) (m7 TD.2.2.2.2 (acc L 0 0).2 p.2)
   p.1 p.2 cc → a6 c.1 b' = true ∨ C4 TD (X5 c.1) = true := by
  intro cc hc
  unfold m9 at hc
  cases hb : A4 (L.map Prod.fst) (m4 cc p.1.1 p.2.1)
  ·rw [hb] at hc
   exact t94 j6 h2.1 h2.2 hc hf
  ·rw [hb] at hc
   simp at hc
 rcases List.mem_append.1 hc with hc | hc
 ·exact key false hc
 ·exact key true hc
theorem M84 (i : Nat) : ∀ (l : List L3) (a : Nat), (nl l a).testBit i = true →
    a.testBit i = true ∨ ∃ u ∈ l, (Nat.land u.2.1 u.2.2.2.2).testBit i = true
  | [], _, h => Or.inl h
  | v :: l, a, h => by
    rcases M84 i l _ h with h | ⟨u, hu, h⟩
    · rw [M2] at h
      rcases Bool.or_eq_true_iff.1 h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨v, List.mem_cons_self .., h⟩
    · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, h⟩
theorem d42 {TD : L3} {L E9 : List L3} {z : L3} {t' : Nat}
  (x1 : ∀ e ∈ E9, e ∈ L ∨ e = z)
  (h : l9 t' (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0) z = true) : L7 TD E9 t' = true := by
 unfold l9 at h
 rw [Bool.and_eq_true, Bool.not_eq_true'] at h
 obtain ⟨S0, h⟩ := h
 obtain ⟨i, h1, h2⟩ := B4 h
 rw [M2, Bool.or_eq_false_iff] at h2
 have a8 : (nl E9 0).testBit i = false := by
  cases F3 : (nl E9 0).testBit i
  ·rfl
  ·rcases M84 i E9 0 F3 with m3 | ⟨u, hu, z7⟩
   ·simp at m3
   ·rcases x1 u hu with A3 | rfl
    ·rw [n5 i L 0 u A3 z7] at h2
     exact absurd h2.1 Bool.noConfusion
    ·rw [z7] at h2
     exact absurd h2.2 Bool.noConfusion
 unfold L7 A7
 rw [S0, Bool.true_and]
 cases hb : Nat.beq (Nat.land (Nat.land TD.2.1 TD.2.2.2.2) (nl E9 0)) (Nat.land TD.2.1 TD.2.2.2.2)
 ·rfl
 ·have he := Nat.eq_of_beq_eq_true hb
  have o8 : (Nat.land (Nat.land TD.2.1 TD.2.2.2.2) (nl E9 0)).testBit i =
    (Nat.land TD.2.1 TD.2.2.2.2).testBit i := by rw [he]
  rw [e6 (Nat.land TD.2.1 TD.2.2.2.2), h1, a8] at o8
  exact absurd o8 (by decide)
theorem P30 {TD : L3} {L : List L3} {b t' : Nat} (j6 : (L.map Prod.fst).Nodup) {c : List L3 × Bool}
  (hc : c ∈ k3 L L.length b t' (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0)) (hf : c.2 = true) :
  a6 c.1 b = true ∨ L7 TD c.1 t' = true := by
 obtain ⟨a, -, hc⟩ := List.mem_flatMap.1 hc
 unfold q8 at hc
 cases hb : A4 (L.map Prod.fst) (a.1 ^^^ y6)
 ·rw [hb] at hc
  simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl
  ·change (Nat.blt (b + 1) L.length || l9 t' _ (nl L 0) (F5 a)) = true at hf
   rw [Bool.or_eq_true] at hf
   rcases hf with hf | hf
   ·left
    show Nat.blt (b + 1) (S2 false a.1 L ++ [F5 a]).length = true
    rw [Nat.blt_eq] at hf ⊢
    have h1 := Q1 false a.1 L j6
    simp only [o6, Bool.not_false] at h1
    rw [List.length_append, List.length_singleton]
    omega
   ·right
    refine d42 ?_ hf
    intro e he
    rcases List.mem_append.1 he with he | he
    ·exact Or.inl (t9 he)
    ·exact Or.inr (List.mem_singleton.1 he)
  ·change (Nat.blt (b + 1) (L.length + 1) || l9 t' _ (nl L 0) (F5 a)) = true at hf
   rw [Bool.or_eq_true] at hf
   rcases hf with hf | hf
   ·left
    show Nat.blt (b + 1) (L ++ [F5 a]).length = true
    rw [List.length_append, List.length_singleton]
    exact hf
   ·right
    refine d42 ?_ hf
    intro e he
    rcases List.mem_append.1 he with he | he
    ·exact Or.inl he
    ·exact Or.inr (List.mem_singleton.1 he)
 ·rw [hb] at hc
  simp at hc
theorem I91 {TD : L3} {L : List L3} {b t : Nat} (j6 : (L.map Prod.fst).Nodup)
    {k : List L3 × Nat × Nat × Bool}
    (hk : k ∈ D5 L L.length b t TD.2.2.2.2 (acc L 0 0).2 (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0))
    (hf : k.2.2.2 = true) :
    a6 k.1 k.2.1 = true ∨ C4 TD (X5 k.1) = true ∨ L7 TD k.1 k.2.2.1 = true := by
  unfold D5 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      rcases P30 j6 hc hf with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      rcases U57 j6 hc hf with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
def V5 {α : Type} : List α → Nat → Option α
 | [], _ => none
 | e :: _, 0 => some e
 | _ :: l, n + 1 => V5 l n
theorem N1 {α : Type} : ∀ (l : List α) (n : Nat) (e : α), V5 l n = some e → e ∈ l
  | [], _, _, h => by simp [V5] at h
  | x :: l, 0, e, h => by
      simp only [V5, Option.some.injEq] at h
      subst h; exact List.mem_cons_self ..
  | x :: l, n + 1, e, h => List.mem_cons_of_mem _ (N1 l n e h)
def b8 (X0 : List (List (List F7))) (x : Nat) : Option F7 :=
  match V5 X0 (x / 128) with
  | some D2 =>
    match V5 D2 (x / 8 % 16) with
    | some g8 => V5 g8 (x % 8)
    | none => none
  | none => none
theorem f65 (X0 : List (List (List F7))) (x : Nat) (e : F7) (h : b8 X0 x = some e) :
  ∃ D2 ∈ X0, ∃ g8 ∈ D2, e ∈ g8 := by
 unfold b8 at h
 split at h
 ·rename_i D2 h2
  split at h
  ·rename_i g8 h1
   exact ⟨D2, N1 _ _ _ h2, g8, N1 _ _ _ h1, N1 _ _ _ h⟩
  ·cases h
 ·cases h
def l3 : List Nat → List Nat → Bool
 | [], [] => true
 | a :: l, b :: m => Nat.beq a b && l3 l m
 | _, _ => false
theorem t14 : ∀ (l m : List Nat), l3 l m = true → l = m
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [l3] at h
  | _ :: _, [], h => by simp [l3] at h
  | a :: l, b :: m, h => by
    simp only [l3, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, t14 l m h.2]
def w2 (e k : F7) : Bool := l3 e.1 k.1 && Nat.beq e.2.1 k.2.1 && Nat.beq e.2.2 k.2.2
theorem U39 {e k : F7} (h : w2 e k = true) : e = k := by
 obtain ⟨S, b, t⟩ := e
 obtain ⟨S', b', t'⟩ := k
 simp only [w2, Bool.and_eq_true] at h
 rw [t14 _ _ h.1.1, Nat.eq_of_beq_eq_true h.1.2, Nat.eq_of_beq_eq_true h.2]
def R2 (X0 : List (List (List F7))) (i : Nat) (k : F7) : Bool :=
 match b8 X0 i with
 | some e => w2 e (t4 k.1, k.2.1, k.2.2)
 | none => false
def e5 (TD : L3) (X0 : List (List (List F7))) (L : List L3) (b t c x : Nat) : Bool :=
 match c with
 | 0 => C4 TD (X5 L)
 | 1 => a6 L b
 | 2 => L7 TD L t
 | 3 => e7 TD L t
 | 4 => n6 TD L b false x
 | 5 => n6 TD L b true x
 | _ => R2 X0 x (L.map Prod.fst, b, t)
def D8 {α : Type} (X : List (List (List α))) : List α := (X.map List.flatten).flatten
def E3 (X : List (List (List (F7 × Nat)))) : List (List (List F7)) := X.map (List.map (List.map Prod.fst))
theorem K43 {α : Type} {X : List (List (List α))} {e : α} : e ∈ D8 X ↔ ∃ F6 ∈ X, ∃ y4 ∈ F6, e ∈ y4 := by
 unfold D8
 rw [List.mem_flatten]
 constructor
 ·rintro ⟨l, R0, he⟩
  obtain ⟨F6, I7, rfl⟩ := List.mem_map.1 R0
  obtain ⟨y4, I4, a73⟩ := List.mem_flatten.1 he
  exact ⟨F6, I7, y4, I4, a73⟩
 ·rintro ⟨F6, I7, y4, I4, he⟩
  exact ⟨F6.flatten, List.mem_map.2 ⟨F6, I7, rfl⟩, List.mem_flatten.2 ⟨y4, I4, he⟩⟩
theorem P91 {X : List (List (List (F7 × Nat)))} {e : F7} (h : ∃ D2 ∈ E3 X, ∃ g8 ∈ D2, e ∈ g8) :
  e ∈ (D8 X).map Prod.fst := by
 obtain ⟨D2, R84, g8, z82, he⟩ := h
 obtain ⟨F6, I7, rfl⟩ := List.mem_map.1 R84
 obtain ⟨y4, I4, rfl⟩ := List.mem_map.1 z82
 obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
 exact List.mem_map.2 ⟨p, K43.2 ⟨F6, I7, y4, I4, hp⟩, rfl⟩
theorem D54 {α : Type} (p : α → Bool) (X : List (List (List α)))
  (h : X.all (fun F6 => F6.all (fun y4 => y4.all p)) = true) : (D8 X).all p = true := by
 rw [List.all_eq_true] at h ⊢
 intro e he
 obtain ⟨F6, I7, y4, I4, he⟩ := K43.1 he
 have h2 := List.all_eq_true.1 (h F6 I7) y4 I4
 exact List.all_eq_true.1 h2 e he
def s34 (W : List (List (List Nat))) (i : Nat) : Nat :=
  match V5 W (i / 64) with
  | some a =>
    match V5 a (i / 8 % 8) with
    | some b => (V5 b (i % 8)).getD 0
    | none => 0
  | none => 0
def x4 (W : List (List (List Nat))) (w : Nat) : Nat → Nat → List Nat
 | 0, _ => []
 | n + 1, v => s34 W (v % 2 ^ w) :: x4 W w n (v / 2 ^ w)
def p49 (W : List (List (List Nat))) (w : Nat) (l : List Nat) : List (F7 × Nat) :=
 l.map (fun e => ((x4 W w (e % 16) (e / 4096), e / 16 % 16, e / 256 % 16), e / 2 ^ (12 + w * (e % 16))))
theorem s69 {T : Nat} {TD : L3} {X0 : List (List (List F7))} {L : List L3} {b t c x : Nat} (M4 : TD.1 = T)
    (y9 : Good TD) (hL : ∀ e ∈ L, Good e) (j6 : (L.map Prod.fst).Nodup)
    (hD : ∀ e, (∃ D2 ∈ X0, ∃ g8 ∈ D2, e ∈ g8) → e = (t4 (L.map Prod.fst), b, t) → ¬ n4 T e.1 e.2.1 e.2.2)
    (h : e5 TD X0 L b t c x = true) : ¬ n4 T (L.map Prod.fst) b t := by
  match c, h with
  | 0, h => exact k8 A5 b t M4 y9 hL h
  | 1, h => exact W7 A5 b t j6 h
  | 2, h => exact k1 A5 b t M4 y9 hL h
  | 3, h => exact i50 A5 b t M4 y9 hL h
  | 4, h => exact T2 A5 t M4 y9 hL j6 h
  | 5, h => exact T2 A5 t M4 y9 hL j6 h
  | n + 6, h =>
    change R2 X0 x (L.map Prod.fst, b, t) = true at h
    intro E1
    unfold R2 at h
    cases he : b8 X0 x with
    | none => rw [he] at h; cases h
    | some e =>
      rw [he] at h
      have e1 := U39 h
      apply hD e (f65 X0 _ e he) e1
      rw [e1]
      show G6 f8 A5 T (t4 (L.map Prod.fst)).toFinset b t
      rw [Q33]
      exact E1
def T56 (b6 n H : Nat) : Nat :=
 cond (Nat.blt (H % 8) 4) (H / 8) (cond (Nat.blt (H % 8) 6) (H / 2 ^ (3 + n)) (H / 2 ^ (3 + b6)))
end T7
namespace w8
open G4 r3 y2 W6 T7
def g4 (W : List (List (List Nat))) (w : Nat) : Nat → Nat → List (F7 × Nat)
  | 0, _ => []
  | k + 1, v =>
    (fun e : Nat => ((x4 W w (e % 16) (e / 4096), e / 16 % 16, e / 256 % 16), e / 2 ^ (12 + w * (e % 16))))
      (v / 2 ^ 16 % 2 ^ (v % 2 ^ 16)) :: g4 W w k (v / 2 ^ (16 + v % 2 ^ 16))
def P8 (o : Option Nat) (f : Nat → Option Nat) : Option Nat :=
 match o with
 | none => none
 | some h => f h
theorem y7 {o : Option Nat} {f : Nat → Option Nat} {r : Nat} (h : P8 o f = some r) :
  ∃ x, o = some x ∧ f x = some r := by
 cases o with
 | none => cases h
 | some x => exact ⟨x, rfl, h⟩
def L0 (TD : L3) (X0 : List (List (List F7))) (b6 m : Nat) (L : List L3) (b t H : Nat) : Bool :=
 e5 TD X0 L b t (H % 8) (cond (Nat.blt (H % 8) 6) (H / 8 % 2 ^ m) (H / 8 % 2 ^ b6))
def B6 (TD : L3) (X0 : List (List (List F7))) (b6 : Nat) (S : List Nat) (g : Nat) (L : List L3) (m b t : Nat)
    (f : Bool) (H : Nat) : Option Nat :=
  cond f (some H) (cond (A4 S g) (some H) (cond (L0 TD X0 b6 m L b t H) (some (T56 b6 m H)) none))
theorem g46 {TD : L3} {X0 : List (List (List F7))} {b6 : Nat} {S : List Nat} {g : Nat} {L : List L3}
  {m b t : Nat} {f : Bool} {H r : Nat} (h : B6 TD X0 b6 S g L m b t f H = some r) :
  f = true ∨ A4 S g = true ∨ ∃ c x, e5 TD X0 L b t c x = true := by
 cases f
 ·cases hb : A4 S g
  ·cases hk : L0 TD X0 b6 m L b t H
   ·unfold B6 at h
    rw [hb, hk] at h
    cases h
   ·exact Or.inr (Or.inr ⟨_, _, hk⟩)
  ·exact Or.inr (Or.inl rfl)
 ·exact Or.inl rfl
theorem q97 {f b : Bool} {P : Prop} (hb : b = false) (e : f = true ∨ b = true ∨ P) : f = true ∨ P := by
 rcases e with e | e | e
 ·exact Or.inl e
 ·rw [hb] at e; cases e
 ·exact Or.inr e
def d0 (L : List L3) (a d g : L3) (r9 D9 : Bool) : List L3 := S2 D9 d.1 (S2 r9 a.1 L) ++ [g]
def Z4 (n b' E4 sd : Nat) (g : L3) (r9 D9 : Bool) : Bool :=
 u6 n b' (o6 (!r9) + o6 (!D9)) (Nat.lor (cond r9 0 E4) (cond D9 0 sd)) g.2.2.2.2
def X7 (TD : L3) (X0 : List (List (List F7))) (b6 : Nat) (L : List L3) (n b t' k5 S8 : Nat) :
    List L3 → Nat → Option Nat
  | [], H => some H
  | a :: l, H =>
    P8 (B6 TD X0 b6 (L.map Prod.fst) (a.1 ^^^ y6) (S2 false a.1 L ++ [F5 a]) n b t'
        (Nat.blt (b + 1) n || l9 t' k5 S8 (F5 a)) H) fun H1 =>
    P8 (B6 TD X0 b6 (L.map Prod.fst) (a.1 ^^^ y6) (L ++ [F5 a]) (n + 1) b t'
        (Nat.blt (b + 1) (n + 1) || l9 t' k5 S8 (F5 a)) H1) fun H2 =>
    X7 TD X0 b6 L n b t' k5 S8 l H2
theorem C33 {TD : L3} {X0 : List (List (List F7))} {b6 : Nat} {L : List L3} {n b t' k5 S8 : Nat} :
    ∀ (l : List L3) (H r : Nat), X7 TD X0 b6 L n b t' k5 S8 l H = some r →
    ∀ a ∈ l, ∀ k ∈ q8 L n b t' k5 S8 a, k.2 = true ∨ ∃ cc x, e5 TD X0 k.1 b t' cc x = true
  | [], _, _, _, a, ha, _, _ => by simp at ha
  | a0 :: l, H, r, h, a, ha, k, hk => by
    unfold X7 at h
    obtain ⟨H1, h1, h⟩ := y7 h
    obtain ⟨H2, h2, o8⟩ := y7 h
    rcases List.mem_cons.1 ha with rfl | ha
    · unfold q8 at hk
      cases hb : A4 (L.map Prod.fst) (a.1 ^^^ y6)
      · rw [hb] at hk
        simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hk
        rcases hk with rfl | rfl
        · exact q97 hb (g46 h1)
        · exact q97 hb (g46 h2)
      · rw [hb] at hk
        simp at hk
    · exact C33 l H2 r o8 a ha k hk
theorem T96 {o : Option Nat} (h : o.isSome = true) : ∃ r, o = some r := by
 cases o with
 | none => cases h
 | some r => exact ⟨r, rfl⟩
def b5 (x k m : Nat) : Nat := Nat.lor (Nat.land x m) (Nat.shiftLeft (Nat.xor x (Nat.land x m)) k)
theorem T15 (x k m p : Nat) : (b5 x k m).testBit p = true ↔
  (x.testBit p = true ∧ m.testBit p = true) ∨ (k ≤ p ∧ x.testBit (p - k) = true ∧ m.testBit (p - k) = false) := by
 unfold b5
 rw [M2, e6, H6, y8, e6]
 cases x.testBit p <;> cases m.testBit p <;> cases x.testBit (p - k) <;> cases m.testBit (p - k) <;> simp
def W5 (g w x : Nat) : Prop :=
 ∀ p, x.testBit p = true ↔ (p < 4096 ∧ p % (64 * g) < g ∧ w.testBit (g * (p / (64 * g)) + p % (64 * g)) = true)
theorem q0 {g h w x m : Nat} (hx : W5 g w x) (hm : ∀ p, m.testBit p = true ↔ (p < 4096 ∧ p % (64 * g) < h))
    (T50 : h < g)
    (w65 : ∀ p, p < 4096 → p % (64 * g) < h →
      p % (64 * h) < h ∧ h * (p / (64 * h)) + p % (64 * h) = g * (p / (64 * g)) + p % (64 * g))
    (G23 : ∀ p, p < 4096 → p % (64 * h) < h → ¬ p % (64 * g) < h →
      63 * h ≤ p ∧ (p - 63 * h) % (64 * g) < g ∧ h ≤ (p - 63 * h) % (64 * g) ∧
      g * ((p - 63 * h) / (64 * g)) + (p - 63 * h) % (64 * g) = h * (p / (64 * h)) + p % (64 * h))
    (l32 : ∀ p, 63 * h ≤ p → p - 63 * h < 4096 → (p - 63 * h) % (64 * g) < g → ¬ (p - 63 * h) % (64 * g) < h →
      p < 4096 ∧ p % (64 * h) < h ∧
      g * ((p - 63 * h) / (64 * g)) + (p - 63 * h) % (64 * g) = h * (p / (64 * h)) + p % (64 * h)) :
    W5 h w (b5 x (63 * h) m) := by
  intro p
  have u36 : m.testBit (p - 63 * h) = false ↔ ¬ (p - 63 * h < 4096 ∧ (p - 63 * h) % (64 * g) < h) := by
    rw [← hm]; simp
  rw [T15, hx p, hx (p - 63 * h), hm p, u36]
  constructor
  · rintro (⟨⟨h1, -, o8⟩, -, h5⟩ | ⟨m3, ⟨h1, h2, o8⟩, U4⟩)
    · obtain ⟨e1, e2⟩ := w65 p h1 h5
      exact ⟨h1, e1, by rw [e2]; exact o8⟩
    · have C9 : ¬ (p - 63 * h) % (64 * g) < h := fun k9 => U4 ⟨h1, k9⟩
      obtain ⟨e1, e2, N0⟩ := l32 p m3 h1 h2 C9
      exact ⟨e1, e2, by rw [← N0]; exact o8⟩
  · rintro ⟨h1, h2, o8⟩
    by_cases c : p % (64 * g) < h
    · obtain ⟨-, e2⟩ := w65 p h1 c
      exact Or.inl ⟨⟨h1, by omega, by rw [← e2]; exact o8⟩, h1, c⟩
    · obtain ⟨e1, e2, N0, P1⟩ := G23 p h1 h2 c
      exact Or.inr ⟨e1, ⟨by omega, e2, by rw [P1]; exact o8⟩, fun k9 => absurd k9.2 (by omega)⟩
def r8 (G h : Nat) : Nat → Nat
 | 0 => 0
 | n + 1 => Nat.lor (2 ^ h - 1) (Nat.shiftLeft (r8 G h n) G)
theorem V7 (G h : Nat) (k9 : h ≤ G) : ∀ n p, (r8 G h n).testBit p = true ↔ (p < G * n ∧ p % G < h)
  | 0, p => by simp [r8]
  | n + 1, p => by
    rw [r8, M2, H6, Nat.testBit_two_pow_sub_one, Nat.mul_succ]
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
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, V7 G h k9 n (p - G)]
      constructor
      · rintro (h1 | ⟨-, h2, o8⟩)
        · omega
        · exact ⟨by omega, o8⟩
      · rintro ⟨h1, h2⟩; exact Or.inr ⟨by omega, by omega, h2⟩
theorem c98 : ∀ p, (r8 4096 32 1).testBit p = true ↔ (p < 4096 ∧ p % (64 * 64) < 32) :=
 V7 4096 32 (by decide) 1
theorem n74 : ∀ p, (r8 2048 16 2).testBit p = true ↔ (p < 4096 ∧ p % (64 * 32) < 16) :=
 V7 2048 16 (by decide) 2
theorem i70 : ∀ p, (r8 1024 8 4).testBit p = true ↔ (p < 4096 ∧ p % (64 * 16) < 8) :=
 V7 1024 8 (by decide) 4
theorem s91 : ∀ p, (r8 512 4 8).testBit p = true ↔ (p < 4096 ∧ p % (64 * 8) < 4) :=
 V7 512 4 (by decide) 8
theorem T53 : ∀ p, (r8 256 2 16).testBit p = true ↔ (p < 4096 ∧ p % (64 * 4) < 2) :=
 V7 256 2 (by decide) 16
theorem b93 : ∀ p, (r8 128 1 32).testBit p = true ↔ (p < 4096 ∧ p % (64 * 2) < 1) :=
 V7 128 1 (by decide) 32
def i9 (w : Nat) : Nat :=
 b5 (b5 (b5 (b5 (b5 (b5 w (63 * 32) (r8 4096 32 1)) (63 * 16) (r8 2048 16 2)) (63 * 8) (r8 1024 8 4))
  (63 * 4) (r8 512 4 8)) (63 * 2) (r8 256 2 16)) (63 * 1) (r8 128 1 32)
theorem j91 {w : Nat} (hw : w < 2 ^ 64) : i9 w = D4 w := by
 have m3 : W5 64 w w := by
  intro p
  by_cases hp : p < 64
  ·rw [show 64 * (p / (64 * 64)) + p % (64 * 64) = p by omega]
   exact ⟨fun h => ⟨by omega, by omega, h⟩, fun h => h.2.2⟩
  ·rw [K47 hw (by omega)]
   simp only [Bool.false_eq_true, false_iff]
   rintro ⟨h1, h2, -⟩
   omega
 have h1 := q0 m3 c98 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have h2 := q0 h1 n74 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have o8 := q0 h2 i70 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have U4 := q0 o8 s91 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have h5 := q0 U4 T53 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have C9 := q0 h5 b93 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 apply Nat.eq_of_testBit_eq
 intro p
 apply Bool.eq_iff_iff.2
 unfold i9
 rw [C9 p, p6]
 simp only [Bool.and_eq_true, decide_eq_true_eq]
 constructor
 ·rintro ⟨N7, O5, i2⟩
  exact ⟨⟨N7, by omega⟩, by rw [show p / 64 = 1 * (p / (64 * 1)) + p % (64 * 1) by omega]; exact i2⟩
 ·rintro ⟨⟨N7, O5⟩, i2⟩
  exact ⟨N7, by omega, by rw [show 1 * (p / (64 * 1)) + p % (64 * 1) = p / 64 by omega]; exact i2⟩
def a34 (w : Nat) : L3 := d1 w (i9 w)
theorem B66 : ∀ (S : List Nat), (∀ w ∈ S, w < 2 ^ 64) → S.map a34 = S.map mkD
  | [], _ => rfl
  | w :: S, h => by
    rw [List.map_cons, List.map_cons, B66 S (fun v hv => h v (List.mem_cons_of_mem _ hv))]
    show d1 w (i9 w) :: _ = d1 w (D4 w) :: _
    rw [j91 (h w (List.mem_cons_self ..))]
end w8
namespace w8
open G4 r3 y2 W6 T7
def Sub (x y : Nat) : Prop := ∀ i, x.testBit i = true → y.testBit i = true
section Q39
variable {T : Nat} {TD : L3} {L : List L3}
theorem T9 (M4 : TD.1 = T) (y9 : Good TD) (hL : ∀ e ∈ L, Good e) {F6 : Nat} (I7 : Sub (acc L 0 0).2 F6)
  {e : L3} (he : e ∈ L) {p : Nat} (h : (J8 TD e F6).testBit p = true) :
  p < 4096 ∧ p % 64 = 0 ∧ ∀ hp : p / 64 < 64, L8 f8 (l4 T) (L.map Prod.fst).toFinset e.1 ⟨p / 64, hp⟩ := by
 unfold J8 Y7 at h
 simp only [e6, f5, Bool.and_eq_true, decide_eq_true_eq] at h
 obtain ⟨h1, hp1, hp2⟩ := h
 refine ⟨hp1, hp2, fun hp => ?_⟩
 obtain ⟨j, hj, w7⟩ := (M9 _ _).1 h1
 simp only [y8, e6] at w7
 have e1 : (p + j) / 64 = p / 64 := by omega
 have e2 : (p + j) % 64 = j := by omega
 have hu : TD.2.2.2.2.testBit (p + j) = true ∧ e.2.2.2.2.testBit (p + j) = true ∧
   F6.testBit (p + j) = false := by
  revert w7
  cases TD.2.2.2.2.testBit (p + j) <;> cases e.2.2.2.2.testBit (p + j) <;>
   cases F6.testBit (p + j) <;> simp
 obtain ⟨J7, g2, s5⟩ := hu
 rw [U2 y9, e1, e2, M4] at J7
 have C8 := (U2 (hL e he) _).1 g2
 rw [e1, e2] at C8
 refine ⟨⟨j, hj⟩, J7.2, C8.2, fun v hv Q4 => ?_⟩
 obtain ⟨e', f3, rfl⟩ := D0 hv
 show e'.1.testBit (p / 64) = e'.1.testBit j
 by_contra t6
 have o8 : e'.2.2.2.2.testBit (p + j) = true := by
  rw [U2 (hL e' f3), e1, e2]; exact ⟨J7.1, t6⟩
 have G9 : e' ≠ e := fun m3 => Q4 (by rw [m3])
 have U4 := I7 _ (Z6 (p + j) L 0 0 e' e f3 he G9 o8 g2)
 rw [s5] at U4
 exact Bool.noConfusion U4
theorem m60 (M4 : TD.1 = T) (y9 : Good TD) (hL : ∀ e ∈ L, Good e) {F6 : Nat} (I7 : Sub (acc L 0 0).2 F6)
    {e e' : L3} (he : e ∈ L) (f3 : e' ∈ L)
    (t6 : e.1 ≠ e'.1) (h : pr (e, J8 TD e F6) (e', J8 TD e' F6) = true) :
    A9 f8 (l4 T) (L.map Prod.fst).toFinset e.1 e'.1 := by
  have key : ∀ f : L3, Good f → O2 (Nat.land (J8 TD e F6) (J8 TD e' F6)) f.2.2.2.1 = true →
      ∃ x y : Fin 64, L8 f8 (l4 T) (L.map Prod.fst).toFinset e.1 x ∧
        L8 f8 (l4 T) (L.map Prod.fst).toFinset e'.1 x ∧
        L8 f8 (l4 T) (L.map Prod.fst).toFinset e.1 y ∧
        L8 f8 (l4 T) (L.map Prod.fst).toFinset e'.1 y ∧ f.1.testBit x.val ≠ f.1.testBit y.val := by
    intro f hf hv
    obtain ⟨p, f7, h1, h2, o8, U4⟩ := H7 hv
    rw [e6, Bool.and_eq_true] at h1 h2
    obtain ⟨N7, O5, i2⟩ := T9 M4 y9 hL I7 he h1.1
    obtain ⟨-, -, d8⟩ := T9 M4 y9 hL I7 f3 h1.2
    obtain ⟨V6, q5, j1⟩ := T9 M4 y9 hL I7 he h2.1
    obtain ⟨-, -, X2⟩ := T9 M4 y9 hL I7 f3 h2.2
    have r1 : p / 64 < 64 := by omega
    have A2 : f7 / 64 < 64 := by omega
    rw [(hf p).2.2.1] at o8
    rw [(hf f7).2.2.1] at U4
    simp only [N7, O5, V6, q5, decide_true, Bool.true_and] at o8 U4
    refine ⟨⟨p / 64, r1⟩, ⟨f7 / 64, A2⟩, i2 r1, d8 r1, j1 A2, X2 A2, ?_⟩
    show f.1.testBit (p / 64) ≠ f.1.testBit (f7 / 64)
    rw [o8, U4]; exact Bool.noConfusion
  unfold pr P5 at h
  dsimp only at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨x, y, s1, s2, Q0, k7, hd⟩ := key e (hL e he) h
    exact ⟨t6, x, y, s1, s2, Q0, k7, Or.inl hd⟩
  · obtain ⟨x, y, s1, s2, Q0, k7, hd⟩ := key e' (hL e' f3) h
    exact ⟨t6, x, y, s1, s2, Q0, k7, Or.inr hd⟩
theorem F72 (M4 : TD.1 = T) (y9 : Good TD) (hL : ∀ e ∈ L, Good e) {F6 : Nat} (I7 : Sub (acc L 0 0).2 F6)
  {e : L3} (he : e ∈ L)
  (h : T0 TD (e, J8 TD e F6) = true) : l5 f8 (l4 T) (L.map Prod.fst).toFinset e.1 := by
 unfold T0 at h
 dsimp only at h
 rw [Bool.or_eq_true] at h
 rcases h with h | h
 ·obtain ⟨p, f7, h1, h2, o8, U4⟩ := H7 h
  rw [e6, Bool.and_eq_true] at h1 h2
  obtain ⟨N7, O5, i2⟩ := T9 M4 y9 hL I7 he h1.1
  obtain ⟨V6, q5, j1⟩ := T9 M4 y9 hL I7 he h2.1
  have r1 : p / 64 < 64 := by omega
  have A2 : f7 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [(y9 p).2.2.1] at t1
  rw [(y9 f7).2.2.1] at t2
  rw [(hL e he p).2.2.1] at o8
  rw [(hL e he f7).2.2.1] at U4
  simp only [N7, O5, V6, q5, decide_true, Bool.true_and, M4] at o8 U4 t1 t2
  refine ⟨⟨p / 64, r1⟩, ⟨f7 / 64, A2⟩, i2 r1, j1 A2, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (f7 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (f7 / 64)
   rw [o8, U4]; exact Bool.noConfusion
 ·obtain ⟨p, f7, h1, h2, o8, U4⟩ := H7 h
  rw [e6, Bool.and_eq_true] at h1 h2
  obtain ⟨N7, O5, i2⟩ := T9 M4 y9 hL I7 he h1.1
  obtain ⟨V6, q5, j1⟩ := T9 M4 y9 hL I7 he h2.1
  have r1 : p / 64 < 64 := by omega
  have A2 : f7 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [y8, (y9 p).2.2.1, f5] at t1
  rw [y8, (y9 f7).2.2.1, f5] at t2
  rw [(hL e he p).2.2.1] at o8
  rw [(hL e he f7).2.2.1] at U4
  simp only [N7, O5, V6, q5, decide_true, Bool.true_and, M4, Bool.xor_true, Bool.not_eq_true'] at o8 U4 t1 t2
  refine ⟨⟨p / 64, r1⟩, ⟨f7 / 64, A2⟩, i2 r1, j1 A2, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (f7 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (f7 / 64)
   rw [o8, U4]; exact Bool.noConfusion
def B2 (TD : L3) (C : List L3) (F6 len b : Nat) (β : Bool) : Bool :=
 Nat.blt (b + 2) (len + C.length + o6 β) && z1 pr (C.map (fun e => (e, J8 TD e F6))) &&
  (!β || (C.map (fun e => (e, J8 TD e F6))).all (T0 TD))
theorem g40 (ok : Nat → Prop) (t : Nat) (M4 : TD.1 = T) (y9 : Good TD) (hL : ∀ e ∈ L, Good e)
  (j6 : (L.map Prod.fst).Nodup) {C : List L3} (W0 : ∀ e ∈ C, e ∈ L) (U0 : (C.map Prod.fst).Nodup)
  {F6 len b : Nat} (I7 : Sub (acc L 0 0).2 F6) (hlen : len ≤ L.length) {β : Bool}
  (h : B2 TD C F6 len b β = true) : ¬ G6 f8 ok T (L.map Prod.fst).toFinset b t := by
 intro E1
 have C5 := J5 f8 (l4 T) ok T (fun _ => rfl) E1
 unfold B2 at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨⟨m8, v9⟩, j2⟩ := h
 have V0 : ∀ i ∈ (C.map Prod.fst).toFinset, ∃ e ∈ C, e.1 = i := by
  intro i hi; rw [List.mem_toFinset, List.mem_map] at hi; exact hi
 have v3 : S5 f8 (l4 T) (L.map Prod.fst).toFinset (C.map Prod.fst).toFinset β := by
  refine ⟨fun w hw => ?_, ?_, ?_⟩
  ·obtain ⟨e, he, rfl⟩ := V0 w hw
   exact List.mem_toFinset.2 (List.mem_map_of_mem (W0 e he))
  ·intro i hi j hj hij
   obtain ⟨J9, U7, rfl⟩ := V0 i hi
   obtain ⟨M0, X6, rfl⟩ := V0 j hj
   have t6 : (J9, J8 TD J9 F6) ≠ (M0, J8 TD M0 F6) :=
    fun m3 => hij (by rw [(Prod.mk.inj m3).1])
   rcases w5 pr _ v9 _ (List.mem_map_of_mem (f := fun e => (e, J8 TD e F6)) U7)
    _ (List.mem_map_of_mem (f := fun e => (e, J8 TD e F6)) X6) t6 with h1 | h1
   ·exact m60 M4 y9 hL I7 (W0 _ U7) (W0 _ X6) hij h1
   ·exact r50 f8 (l4 T) (m60 M4 y9 hL I7 (W0 _ X6) (W0 _ U7) (Ne.symm hij) h1)
  ·intro hb i hi
   obtain ⟨J9, U7, rfl⟩ := V0 i hi
   rw [hb] at j2
   simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at j2
   exact F72 M4 y9 hL I7 (W0 _ U7)
    (j2 _ (List.mem_map_of_mem (f := fun e => (e, J8 TD e F6)) U7))
 have h1 := C5.2 _ β v3
 rw [List.toFinset_card_of_nodup j6, List.toFinset_card_of_nodup U0] at h1
 simp only [List.length_map] at h1
 have h2 : b + 2 < len + C.length + o6 β := by rw [← Nat.blt_eq]; exact m8
 omega
end Q39
theorem y12 (i : Nat) {l₁ l₂ : List L3} (hs : l₁.Sublist l₂) : ∀ (y4 F6 N4 w0 : Nat),
    (y4.testBit i = true → N4.testBit i = true) → (F6.testBit i = true → w0.testBit i = true) →
    ((acc l₁ y4 F6).1.testBit i = true → (acc l₂ N4 w0).1.testBit i = true) ∧
    ((acc l₁ y4 F6).2.testBit i = true → (acc l₂ N4 w0).2.testBit i = true) := by
  induction hs with
  | slnil => intro y4 F6 N4 w0 h1 h2; exact ⟨h1, h2⟩
  | cons a _ K5 =>
    intro y4 F6 N4 w0 h1 h2
    simp only [acc]
    apply K5
    · intro h; rw [M2, h1 h]; rfl
    · intro h; rw [M2, h2 h]; rfl
  | cons_cons a _ K5 =>
    intro y4 F6 N4 w0 h1 h2
    simp only [acc]
    apply K5
    · intro h
      rw [M2] at h ⊢
      rcases Bool.or_eq_true_iff.1 h with h | h
      · rw [h1 h]; rfl
      · rw [h, Bool.or_true]
    · intro h
      rw [M2, e6] at h ⊢
      rcases Bool.or_eq_true_iff.1 h with h | h
      · rw [h2 h]; rfl
      · rw [Bool.and_eq_true] at h
        rw [h1 h.1, h.2]; simp
theorem q71 (g : L3) : ∀ (l : List L3) (y4 F6 : Nat), acc (l ++ [g]) y4 F6 =
    (Nat.lor (acc l y4 F6).1 g.2.2.2.2, Nat.lor (acc l y4 F6).2 (Nat.land (acc l y4 F6).1 g.2.2.2.2))
  | [], _, _ => rfl
  | e :: l, y4, F6 => by
    rw [List.cons_append]
    simp only [acc]
    exact q71 g l _ _
theorem v16 (k : Bool) (w : Nat) (L : List L3) : (S2 k w L).Sublist L := by
 cases k
 ·exact List.filter_sublist
 ·exact List.Sublist.refl _
theorem L63 {k : Bool} {w : Nat} {L : List L3} {e : L3} (he : e ∈ L) (h : (k || !(Nat.beq e.1 w)) = true) :
  e ∈ S2 k w L := by
 cases k
 ·rw [Bool.false_or] at h
  exact List.mem_filter.2 ⟨he, h⟩
 ·exact he
theorem x44 {S : List Nat} {x : Nat} (h : A4 S x = false) : x ∉ S := by
 intro hx
 have h1 : S.any (fun v => Nat.beq v x) = true := List.any_eq_true.2 ⟨x, hx, Nat.beq_refl x⟩
 unfold A4 at h
 rw [h1] at h
 simp at h
def d9 (TD : L3) (L : List L3) (n y4 F6 b' x : Nat) (a d g : L3) (r9 D9 : Bool) : Bool :=
  (fun C : List L3 => C.all (fun e => (r9 || !(Nat.beq e.1 a.1)) && (D9 || !(Nat.beq e.1 d.1))) &&
    B2 TD C (Nat.lor F6 (Nat.land y4 g.2.2.2.2)) (n + 1 - (o6 (!r9) + o6 (!D9))) b' (Nat.beq (x % 2) 1))
  (Z2 (g :: L) (x / 2))
theorem E54 {T : Nat} {TD : L3} {L : List L3} {a d g : L3} {r9 D9 : Bool} {b' t x : Nat}
  (M4 : TD.1 = T) (y9 : Good TD) (j6 : (L.map Prod.fst).Nodup) (O4 : g.1 ∉ L.map Prod.fst)
  (n0 : ∀ e ∈ d0 L a d g r9 D9, Good e) (w49 : ((d0 L a d g r9 D9).map Prod.fst).Nodup)
  (h : d9 TD L L.length (acc L 0 0).1 (acc L 0 0).2 b' x a d g r9 D9 = true) :
  ¬ G6 f8 A5 T ((d0 L a d g r9 D9).map Prod.fst).toFinset b' t := by
 unfold d9 at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨hm, hf⟩ := h
 refine g40 A5 t M4 y9 n0 w49 (C := Z2 (g :: L) (x / 2)) ?_ ?_ ?_ ?_ hf
 ·intro e he
  have f3 := (n9 (g :: L) (x / 2)).subset he
  rcases List.mem_cons.1 f3 with rfl | heL
  ·exact List.mem_append_right _ (List.mem_singleton_self _)
  ·have hc := List.all_eq_true.1 hm e he
   rw [Bool.and_eq_true] at hc
   exact List.mem_append_left _ (L63 (L63 heL hc.1) hc.2)
 ·exact (List.nodup_cons.2 ⟨O4, j6⟩).sublist ((n9 (g :: L) (x / 2)).map Prod.fst)
 ·intro i hi
  have hs : (d0 L a d g r9 D9).Sublist (L ++ [g]) :=
   ((v16 D9 d.1 _).trans (v16 r9 a.1 L)).append_right [g]
  have h2 := (y12 i hs 0 0 0 0 id id).2 hi
  rw [q71] at h2
  exact h2
 ·have h1 := Q1 r9 a.1 L j6
  have h2 := Q1 D9 d.1 (S2 r9 a.1 L) (J31 r9 a.1 L j6)
  show L.length + 1 - (o6 (!r9) + o6 (!D9)) ≤ (S2 D9 d.1 (S2 r9 a.1 L) ++ [g]).length
  rw [List.length_append, List.length_singleton]
  omega
def o7 (TD : L3) (X0 : List (List (List F7))) (b6 : Nat) (L : List L3) (n y4 F6 : Nat) (a d g : L3) (G : Nat)
    (r9 D9 : Bool) (m b' t : Nat) (f : Bool) (H : Nat) : Option Nat :=
  cond f (some H) (cond (A4 (L.map Prod.fst) G) (some H)
    (cond (Nat.beq (H % 8) 7)
      (cond (d9 TD L n y4 F6 b' (H / 8 % 2 ^ (n + 2)) a d g r9 D9) (some (H / 2 ^ (n + 5))) none)
      (cond (L0 TD X0 b6 m (d0 L a d g r9 D9) b' t H) (some (T56 b6 m H)) none)))
theorem Y3 {TD : L3} {X0 : List (List (List F7))} {b6 : Nat} {L : List L3} {n y4 F6 : Nat} {a d g : L3}
    {G : Nat} {r9 D9 : Bool} {m b' t : Nat} {f : Bool} {H r : Nat}
    (h : o7 TD X0 b6 L n y4 F6 a d g G r9 D9 m b' t f H = some r) (hb : A4 (L.map Prod.fst) G = false) :
    f = true ∨ (∃ c x, e5 TD X0 (d0 L a d g r9 D9) b' t c x = true) ∨
      ∃ x, d9 TD L n y4 F6 b' x a d g r9 D9 = true := by
  cases f
  · cases h7 : Nat.beq (H % 8) 7
    · cases hk : L0 TD X0 b6 m (d0 L a d g r9 D9) b' t H
      · unfold o7 at h
        rw [hb, h7, hk] at h
        cases h
      · exact Or.inr (Or.inl ⟨_, _, hk⟩)
    · cases hc : d9 TD L n y4 F6 b' (H / 8 % 2 ^ (n + 2)) a d g r9 D9
      · unfold o7 at h
        rw [hb, h7, hc] at h
        cases h
      · exact Or.inr (Or.inr ⟨_, hc⟩)
  · exact Or.inl rfl
def O3 (TD : L3) (X0 : List (List (List F7))) (b6 : Nat) (L : List L3) (n y4 F6 b' t E4 sd : Nat) (a d : L3)
    (c : Bool) (H : Nat) : Option Nat :=
  P8 (o7 TD X0 b6 L n y4 F6 a d (p5 c a d) (m4 c a.1 d.1) false false (n - 1) b' t
      (Z4 n b' E4 sd (p5 c a d) false false) H) fun H1 =>
  P8 (o7 TD X0 b6 L n y4 F6 a d (p5 c a d) (m4 c a.1 d.1) true false n b' t
      (Z4 n b' E4 sd (p5 c a d) true false) H1) fun H2 =>
  P8 (o7 TD X0 b6 L n y4 F6 a d (p5 c a d) (m4 c a.1 d.1) false true n b' t
      (Z4 n b' E4 sd (p5 c a d) false true) H2) fun m93 =>
  o7 TD X0 b6 L n y4 F6 a d (p5 c a d) (m4 c a.1 d.1) true true (n + 1) b' t
      (Z4 n b' E4 sd (p5 c a d) true true) m93
def j4 (T : Nat) (TD : L3) (X0 : List (List (List F7))) (k : List L3 × Bool) (b t : Nat) : Prop :=
  k.2 = true ∨ (∃ cc x, e5 TD X0 k.1 b t cc x = true) ∨
    ((∀ e ∈ k.1, Good e) → (k.1.map Prod.fst).Nodup → ¬ G6 f8 A5 T (k.1.map Prod.fst).toFinset b t)
theorem l0 {T : Nat} {TD : L3} {X0 : List (List (List F7))} {L : List L3} {a d g : L3} {r9 D9 : Bool}
    {b' t : Nat} {f : Bool} (M4 : TD.1 = T) (y9 : Good TD) (j6 : (L.map Prod.fst).Nodup)
    (O4 : g.1 ∉ L.map Prod.fst)
    (e : f = true ∨ (∃ c x, e5 TD X0 (d0 L a d g r9 D9) b' t c x = true) ∨
      ∃ x, d9 TD L L.length (acc L 0 0).1 (acc L 0 0).2 b' x a d g r9 D9 = true) :
    j4 T TD X0 (d0 L a d g r9 D9, f) b' t := by
  rcases e with e | e | ⟨x, e⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (fun hg b1 => E54 M4 y9 j6 O4 hg b1 e))
theorem w64 {T : Nat} {TD : L3} {X0 : List (List (List F7))} {b6 : Nat} {L : List L3} {b' t E4 sd : Nat}
  {a d : L3} {c : Bool} {H r : Nat} (M4 : TD.1 = T) (y9 : Good TD) (j6 : (L.map Prod.fst).Nodup)
  (h : O3 TD X0 b6 L L.length (acc L 0 0).1 (acc L 0 0).2 b' t E4 sd a d c H = some r) :
  ∀ k ∈ m9 L L.length b' E4 sd a d c, j4 T TD X0 k b' t := by
 intro k hk
 unfold m9 at hk
 cases hb : A4 (L.map Prod.fst) (m4 c a.1 d.1)
 ·rw [hb] at hk
  have O4 : (p5 c a d).1 ∉ L.map Prod.fst := by rw [I0]; exact x44 hb
  unfold O3 at h
  obtain ⟨H1, h1, h⟩ := y7 h
  obtain ⟨H2, h2, h⟩ := y7 h
  obtain ⟨m93, o8, U4⟩ := y7 h
  have e1 := l0 M4 y9 j6 O4 (Y3 h1 hb)
  have e2 := l0 M4 y9 j6 O4 (Y3 h2 hb)
  have N0 := l0 M4 y9 j6 O4 (Y3 o8 hb)
  have P1 := l0 M4 y9 j6 O4 (Y3 U4 hb)
  obtain ⟨D9, -, hk⟩ := List.mem_flatMap.1 hk
  obtain ⟨r9, -, rfl⟩ := List.mem_map.1 hk
  cases D9 <;> cases r9
  ·exact e1
  ·exact e2
  ·exact N0
  ·exact P1
 ·rw [hb] at hk
  simp at hk
def j5 (TD : L3) (X0 : List (List (List F7))) (b6 : Nat) (L : List L3) (n y4 F6 b' t j7 : Nat) :
    List (L3 × L3) → Nat → Option Nat
  | [], H => some H
  | p :: Y9, H =>
    P8 (O3 TD X0 b6 L n y4 F6 b' t (m7 j7 F6 p.1) (m7 j7 F6 p.2) p.1 p.2 false H) fun H1 =>
    P8 (O3 TD X0 b6 L n y4 F6 b' t (m7 j7 F6 p.1) (m7 j7 F6 p.2) p.1 p.2 true H1) fun H2 =>
    j5 TD X0 b6 L n y4 F6 b' t j7 Y9 H2
theorem U65 {T : Nat} {TD : L3} {X0 : List (List (List F7))} {b6 : Nat} {L : List L3} {b' t j7 : Nat}
    (M4 : TD.1 = T) (y9 : Good TD) (j6 : (L.map Prod.fst).Nodup) :
    ∀ (Y9 : List (L3 × L3)) (H r : Nat),
    j5 TD X0 b6 L L.length (acc L 0 0).1 (acc L 0 0).2 b' t j7 Y9 H = some r →
    ∀ p ∈ Y9, ∀ k ∈ Y4 L L.length b' (m7 j7 (acc L 0 0).2 p.1) (m7 j7 (acc L 0 0).2 p.2) p.1 p.2,
      j4 T TD X0 k b' t
  | [], _, _, _, p, hp, _, _ => by simp at hp
  | p0 :: Y9, H, r, h, p, hp, k, hk => by
    unfold j5 at h
    obtain ⟨H1, h1, h⟩ := y7 h
    obtain ⟨H2, h2, o8⟩ := y7 h
    rcases List.mem_cons.1 hp with rfl | hp
    · unfold Y4 at hk
      rcases List.mem_append.1 hk with hk | hk
      · exact w64 M4 y9 j6 h1 k hk
      · exact w64 M4 y9 j6 h2 k hk
    · exact U65 M4 y9 j6 Y9 H2 r o8 p hp k hk
def K9 (TD : L3) (X0 : List (List (List F7))) (b6 : Nat) (L : List L3) (n b t j7 y4 F6 k5 S8 H : Nat) :
    Option Nat :=
  P8 (match t with
      | 0 => some H
      | t' + 1 => X7 TD X0 b6 L n b t' k5 S8 L H) fun H1 =>
  match b with
  | 0 => some H1
  | b' + 1 => j5 TD X0 b6 L n y4 F6 b' t j7 (R5 L) H1
theorem N91 {T : Nat} {TD : L3} {X0 : List (List (List F7))} {b6 : Nat} {L : List L3} {b t j7 k5 S8 H r : Nat}
    (M4 : TD.1 = T) (y9 : Good TD) (j6 : (L.map Prod.fst).Nodup)
    (h : K9 TD X0 b6 L L.length b t j7 (acc L 0 0).1 (acc L 0 0).2 k5 S8 H = some r) :
    ∀ k ∈ D5 L L.length b t j7 (acc L 0 0).2 k5 S8, j4 T TD X0 (k.1, k.2.2.2) k.2.1 k.2.2.1 := by
  intro k hk
  unfold K9 at h
  obtain ⟨H1, h1, h2⟩ := y7 h
  unfold D5 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      unfold k3 at hc
      obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
      rcases C33 L H H1 h1 a ha c hc with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      unfold i5 at hc
      obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
      exact U65 M4 y9 j6 (R5 L) H1 r h2 p hp c hc
def B3 (T : Nat) (X0 : List (List (List F7))) (b6 : Nat) (e : F7 × Nat) : Bool :=
  e.1.1.all (fun w => Nat.ble w y6) && e.1.1.any (fun w => w != T) && r5 e.1.1 &&
    (fun L : List L3 => (K9 (mkD T) X0 b6 L L.length e.1.2.1 e.1.2.2 (mkD T).2.2.2.2 (acc L 0 0).1 (acc L 0 0).2
      (Nat.land (mkD T).2.1 (mkD T).2.2.2.2) (nl L 0) e.2).isSome) (e.1.1.map a34)
theorem V11 (T : Nat) (M4 : T < 2 ^ 64) (X : List (List (List (F7 × Nat)))) (b6 : Nat)
    (d2 : (D8 X).all (B3 T (E3 X) b6) = true) :
    ∀ e ∈ (D8 X).map Prod.fst, ¬ n4 T e.1 e.2.1 e.2.2 := by
  have y9 : Good (mkD T) := f2 M4
  suffices H : ∀ n, ∀ e ∈ (D8 X).map Prod.fst, e.2.1 + e.2.2 < n → ¬ n4 T e.1 e.2.1 e.2.2 from
    fun e he => H _ e he (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro e _ h; omega
  | succ n K5 =>
    intro e he m8 E1
    obtain ⟨⟨⟨S, b, t⟩, hs⟩, O8, rfl⟩ := List.mem_map.1 he
    have b1 := List.all_eq_true.1 d2 _ O8
    simp only [B3, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, bne_iff_ne, ne_eq] at b1
    obtain ⟨⟨⟨hb, ⟨w, hw, s38⟩⟩, j6⟩, hk⟩ := b1
    have f9 : ((S.map mkD).map Prod.fst).Nodup := by rw [I6]; exact q68 S j6
    have R9 : ∀ w ∈ S, w < 2 ^ 64 := by
      intro w hw
      have := Nat.le_of_ble_eq_true (hb w hw)
      rw [F8] at this
      exact Nat.lt_of_le_of_lt this (Nat.sub_lt (Nat.two_pow_pos 64) Nat.one_pos)
    rw [B66 S R9] at hk
    obtain ⟨b99, hk⟩ := T96 hk
    have hL : ∀ e ∈ S.map mkD, Good e := by
      intro e he
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 he
      exact f2 (R9 w hw)
    have y95 : ∀ c b' t', (c, b', t') ∈ p7 S b t → b' + t' < b + t → n4 T c b' t' → False := by
      intro c b' t' hc Q14 P7
      have I7 : (c, b', t') ∈ (h8 (S.map mkD) b t).map (fun k => (k.1.map Prod.fst, k.2)) := by
        rw [j20, I6]; exact hc
      obtain ⟨⟨E9, x9, t''⟩, V3, z9⟩ := List.mem_map.1 I7
      simp only [Prod.mk.injEq] at z9
      obtain ⟨rfl, rfl, rfl⟩ := z9
      have n0 := N99 hL V3
      have r6 := J61 f9 V3
      rw [← K55 (S.map mkD) (S.map mkD).length b t (mkD T).2.2.2.2 (acc (S.map mkD) 0 0).2
        (Nat.land (mkD T).2.1 (mkD T).2.2.2.2) (nl (S.map mkD) 0)] at V3
      obtain ⟨⟨L2, p70, t2, f⟩, L61, b24⟩ := List.mem_map.1 V3
      simp only [Prod.mk.injEq] at b24
      obtain ⟨rfl, rfl, rfl⟩ := b24
      rcases N91 rfl y9 f9 hk _ L61 with hf | ⟨s41, x0, B7⟩ | hfast
      · rcases I91 (TD := mkD T) f9 L61 hf with hc | hc | hc
        · exact W7 A5 _ _ r6 hc P7
        · exact k8 A5 _ _ rfl y9 n0 hc P7
        · exact k1 A5 _ _ rfl y9 n0 hc P7
      · refine s69 (T := T) rfl y9 n0 r6 (fun e2 E89 Z94 => K5 e2 (P91 E89) ?_) B7 P7
        rw [Z94]
        simp only at m8 ⊢
        omega
      · exact hfast n0 r6 P7
    rcases O55 f8 A5 T E1 with h1 | ⟨t', S', rfl, C2, z3⟩ | ⟨b', S', rfl, C2, z3⟩
    · have : w ∈ S.toFinset := List.mem_toFinset.2 hw
      rw [h1, Finset.mem_singleton] at this
      exact s38 this
    · obtain ⟨c, hc, z6⟩ := c44 R9 C2
      refine y95 c b t' ?_ (by omega) (by show G6 f8 A5 T c.toFinset b t'; rw [z6]; exact z3)
      unfold p7
      exact List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩)
    · obtain ⟨c, hc, z6⟩ := Z88 R9 C2
      refine y95 c b' t ?_ (by omega) (by show G6 f8 A5 T c.toFinset b' t; rw [z6]; exact z3)
      unfold p7
      exact List.mem_append_right _ (List.mem_map.2 ⟨c, hc, rfl⟩)
theorem n18 (T B : Nat) (M4 : T < 2 ^ 64) (T6 : T ≠ 0 ∧ T ≠ 2 ^ 64 - 1) (i3 : T ∉ Q6)
    (X : List (List (List (F7 × Nat)))) (X0 : List (List (List F7))) (u7 : X0 = E3 X) (b6 : Nat)
    (d2 : X.all (fun F6 => F6.all (fun y4 => y4.all (B3 T X0 b6))) = true) (B1 : Nat)
    (o9 : r7 (mkD T) ((D8 X).map Prod.fst) (R8 B) B1 = true) :
    ∀ s, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x => T.testBit (PEqualNP.MetaComplexity.tableIndex x)) s →
      B + 1 ≤ s := by
  subst u7
  have K7 := D54 _ X d2
  intro s hs
  by_contra m8
  obtain ⟨P6, o, hg, n67, S9, Q14⟩ := Y26 T s M4 hs
  obtain ⟨L, o5, e34, K0, l7⟩ := X11 T T6.1 P6 o hg S9
  obtain ⟨E9, b1, hle, hlast⟩ := normalize T T6 L o5 K0 l7
  rcases hlast with ⟨_, L90⟩ | hlast
  · exact i3 L90
  have E1 := D7 T E9 Q6 b1 A6 (Or.inr hlast)
  have hsum := U3 E9
  have a5 := S10 f8 A5 T E1 (B - g3 E9) (by omega)
  have O8 : ((Q6.filter (l6 T E9)), B - g3 E9, g3 E9) ∈ o4 B :=
    List.mem_flatMap.2 ⟨_, N9 _ Q6, List.mem_map.2 ⟨g3 E9, List.mem_range.2 (by omega), rfl⟩⟩
  rw [← z28] at O8
  obtain ⟨⟨R, b', t'⟩, hk, z9⟩ := List.mem_map.1 O8
  simp only [Prod.mk.injEq] at z9
  obtain ⟨e1, rfl, rfl⟩ := z9
  obtain ⟨H, B7⟩ := Y0 _ _ _ _ o9 _ hk
  have n7 := n82 (T := T) rfl (f2 M4) (K34 hk) (O93 hk)
    (fun e he _ => V11 T M4 X b6 K7 e he) B7
  rw [e1] at n7
  exact n7 a5
end w8
namespace C67
open G4 r3 y2 W6 T7 w8
open PEqualNP.CircuitLowerBounds in
theorem H90 (g : Q7) : (Q8 g).1 = g.1 := by
 obtain ⟨o, l⟩ := g
 cases o <;> rfl
theorem Y50 (g : Q7) : z4 (Q8 g) = z4 g := by
 unfold z4
 rw [H90]
theorem Q3 (T : Nat) : ∀ (L : List Q7) (C : List Nat), g3 (L9 T C L) ≤ g3 L
  | [], _ => Nat.le_refl _
  | g :: L, C => by
      rw [x8]
      have h1 := Q3 T L C
      have h2 := Q3 T L (C ++ [p8 g])
      split
      · show _ ≤ cond (z4 g) 1 0 + g3 L
        cases z4 g <;> simp only [cond] <;> omega
      · split
        · show cond (z4 (Q8 g)) 1 0 + g3 _ ≤ cond (z4 g) 1 0 + g3 L
          rw [Y50]
          omega
        · show _ ≤ cond (z4 g) 1 0 + g3 L
          cases z4 g <;> simp only [cond] <;> omega
open PEqualNP.CircuitLowerBounds in
theorem W50 : ∀ (P6 : List Gate) (w : List Nat) (o : Nat),
    g3 (k6 w P6) = PEqualNP.NotBracket.notCount ⟨P6, o⟩
  | [], _, _ => rfl
  | g :: P6, w, o => by
      have K5 := W50 P6 (A1 w g) o
      simp only [PEqualNP.NotBracket.notCount, List.filter_cons] at K5 ⊢
      show cond (z4 (g.op, g.inputs.map fun i => w.getD i 0)) 1 0 + g3 (k6 (A1 w g) P6) = _
      rw [K5]
      obtain ⟨op, N2⟩ := g
      cases op <;> simp [z4] <;> omega
open PEqualNP.CircuitLowerBounds in
theorem v48 (T : Nat) (M4 : T < 2 ^ 64) (C : Circuit) (G7 : PEqualNP.MetaComplexity.FanInTwo C)
    (Z8 : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = T.testBit (PEqualNP.MetaComplexity.tableIndex x)) :
    (∀ g ∈ C.gates, v8 g.op ∧ g.inputs.length ≤ 2) ∧ (d4 C.gates).getD C.output 0 = T ∧
      ∀ v ∈ d4 C.gates, v < 2 ^ 64 := by
  have j8 : ∀ g ∈ C.gates, v8 g.op := by
    intro g hg
    have := (G7 g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact this
  have m8 := (Y8 0 (by decide) C.gates Q6 _ j8 rfl A6).2
  refine ⟨fun g hg => ⟨j8 g hg, (G7 g hg).2⟩, ?_, m8⟩
  apply g7 _ _ (W8 _ m8 _) M4
  intro p hp
  have hw := (Y8 p hp C.gates Q6 (M5 p) j8 (x29 p hp) A6).1
  have he : C.eval (M5 p) = T.testBit (PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => p.testBit i)) :=
    Z8 (fun i : Fin 6 => p.testBit i)
  rw [M74 p hp] at he
  rw [← he, K4]
  show _ = (C.wires (M5 p)).getD C.output false
  unfold Circuit.wires
  rw [← hw]
open PEqualNP.CircuitLowerBounds in
theorem t38 (T B G8 : Nat) (M4 : T < 2 ^ 64) (T6 : T ≠ 0 ∧ T ≠ 2 ^ 64 - 1) (i3 : T ∉ Q6)
  (X : List (List (List (F7 × Nat)))) (X0 : List (List (List F7))) (u7 : X0 = E3 X) (b6 : Nat)
  (d2 : X.all (fun F6 => F6.all (fun y4 => y4.all (B3 T X0 b6))) = true) (B1 : Nat)
  (o9 : r7 (mkD T) ((D8 X).map Prod.fst) ((R8 B).filter (fun k => Nat.ble k.2.2 G8)) B1 = true)
  (C : Circuit) (G7 : PEqualNP.MetaComplexity.FanInTwo C) (K8 : C.size ≤ B)
  (hnot : PEqualNP.NotBracket.notCount C ≤ G8)
  (Z8 : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = T.testBit (PEqualNP.MetaComplexity.tableIndex x)) : False := by
 subst u7
 have K7 := D54 _ X d2
 obtain ⟨hg, S9, _⟩ := v48 T M4 C G7 Z8
 obtain ⟨h1, h2, o8, U4⟩ := o2 C.gates Q6
 have K0 : ∀ g ∈ k6 Q6 C.gates, v8 g.1 ∧ g.2.length ≤ 2 := by
  intro g hg'
  obtain ⟨M6, q9, e1, e2⟩ := U4 g hg'
  rw [e1, e2]; exact hg M6 q9
 have l7 : T ∈ Q6 ++ W9 (k6 Q6 C.gates) := by
  rw [h2]
  rw [d4, List.getD_eq_getElem?_getD] at S9
  cases h : (C.gates.foldl A1 Q6)[C.output]? with
  | none => rw [h] at S9; exact absurd S9.symm T6.1
  | some v => rw [h] at S9; subst S9; exact List.mem_of_getElem? h
 have R3 : ∀ x ∈ Q6, x7 Q6 x := fun x hx => Or.inl hx
 have b1 := w1 T (k6 Q6 C.gates) Q6 Q6 Q6 h1 R3 K0 A6 (fun x hx => hx) (fun x hx _ => hx)
 have hle := H4 T (k6 Q6 C.gates) Q6
 have K6 := Q3 T (k6 Q6 C.gates) Q6
 rw [W50 C.gates Q6 C.output] at K6
 have hlast : (W9 (L9 T Q6 (k6 Q6 C.gates))).getLast? = some T := by
  by_cases he : L9 T Q6 (k6 Q6 C.gates) = []
  ·exact absurd (w3 T T6.1 T6.2 _ Q6 Q6 h1 R3 l7 he) i3
  ·exact o3 T _ Q6 he
 have Q35 : C.size = C.gates.length := rfl
 have q41 : PEqualNP.NotBracket.notCount ⟨C.gates, C.output⟩ ≤ G8 := hnot
 generalize L9 T Q6 (k6 Q6 C.gates) = E9 at b1 hle K6 hlast
 have E1 := D7 T E9 Q6 b1 A6 (Or.inr hlast)
 have hsum := U3 E9
 have a5 := S10 f8 A5 T E1 (B - g3 E9) (by omega)
 have O8 : ((Q6.filter (l6 T E9)), B - g3 E9, g3 E9) ∈ o4 B :=
  List.mem_flatMap.2 ⟨_, N9 _ Q6, List.mem_map.2 ⟨g3 E9, List.mem_range.2 (by omega), rfl⟩⟩
 rw [← z28] at O8
 obtain ⟨⟨R, b', t'⟩, hk, z9⟩ := List.mem_map.1 O8
 simp only [Prod.mk.injEq] at z9
 obtain ⟨e1, rfl, rfl⟩ := z9
 have X53 : (R, B - g3 E9, g3 E9) ∈ (R8 B).filter (fun k => Nat.ble k.2.2 G8) :=
  List.mem_filter.2 ⟨hk, by show Nat.ble (g3 E9) G8 = true; rw [Nat.ble_eq]; omega⟩
 obtain ⟨H, B7⟩ := Y0 _ _ _ _ o9 _ X53
 have n7 := n82 (T := T) rfl (f2 M4) (K34 hk) (O93 hk)
  (fun e he _ => V11 T M4 X b6 K7 e he) B7
 rw [e1] at n7
 exact n7 a5
end C67
namespace U
open G4 r3 y2 W6 T7 w8 C67
def T : Nat := 18408358065174651040
def B : Nat := 11
def G8 : Nat := 1
def b6 : Nat := 9
def W : List (List (List Nat)) := [[[0x77007700ff00ff, 0x5577557755ff55ff, 0x8800880088008800, 0x8888000088880000, 0x8888888800000000, 0x8888888888008800, 0x8888888888888888, 0xa0a0a0a0a0a0a0a0], [0xa8a8a0a0a8a8a0a0, 0xa8a8a8a8a8a8a8a8, 0xaa00aa0000000000, 0xaa00aa00aa00aa00, 0xaa888888aa888888, 0xaa88aa8800000000, 0xaa88aa8888888888, 0xaa88aa88aa00aa00], [0xaa88aa88aa88aa88, 0xaaaa000000000000, 0xaaaa0000aaaa0000, 0xaaaaa0a0a0a0a0a0, 0xaaaaaaaa00000000, 0xaaaaaaaa88008800, 0xaaaaaaaa88888888, 0xaaaaaaaaa0a0a0a0], [0xaaaaaaaaaa000000, 0xaaaaaaaaaa00aa00, 0xaaaaaaaaaa88aa88, 0xaaaaaaaaaaaaaaaa, 0xcc00cc0000000000, 0xcc00cc00cc00cc00, 0xcc88cc88cc88cc88, 0xcccc0000cccc0000], [0xcccc888800000000, 0xcccc8888cccc8888, 0xcccccc00cccccc00, 0xcccccccc00000000, 0xcccccccc88008800, 0xcccccccccc00cc00, 0xcccccccccccccccc, 0xececa0a0ececa0a0], [0xecececececececec, 0xeecceecc00000000, 0xeecceeccaa00aa00, 0xeecceecceecceecc, 0xeeeeeeeecccccccc, 0xeeeeeeeeeeeeeeee, 0xf000f000f000f000, 0xf0f0a0a0f0f0a0a0], [0xf0f0f0f0f0f0f0f0, 0xfcfcf0f0fcfcf0f0, 0xfcfcfcfcfcfcfcfc, 0xff000000ff000000, 0xff00aa00ff00aa00, 0xff00ff0000000000, 0xff00ff00cc00cc00, 0xff00ff00ff00ff00], [0xff888888ff888888, 0xff88ff88ff00ff00, 0xff88ff88ff88ff88, 0xffaaaaaaff000000, 0xffaaffaa00000000, 0xffaaffaaff00ff00, 0xffaaffaaffaaffaa, 0xffccccccff000000]],
 [[0xffccccccffcccccc, 0xffccffcc00000000, 0xffccffcccccccccc, 0xffccffccff00ff00, 0xffccffccffccffcc, 0xfff0fff0fff0fff0, 0xffff000000000000, 0xffff0000cccc0000], [0xffff0000ffff0000, 0xffffa0a0a0a0a0a0, 0xffffa0a0ececa0a0, 0xffffa0a0ffffa0a0, 0xffffaaaa00000000, 0xffffaaaacccc8888, 0xffffaaaaffffaaaa, 0xffffcccccccccccc], [0xffffeeeecccccccc, 0xfffff0f0f0f0f0f0, 0xffffff0000000000, 0xffffff00cccccc00, 0xffffff00ffffff00, 0xffffffff00000000, 0xffffffff88888888, 0xffffffffa0a0a0a0], [0xffffffffaa00aa00, 0xffffffffaaaaaaaa, 0xffffffffcc00cc00, 0xffffffffcccc0000, 0xffffffffcccc8888, 0xffffffffcccccccc, 0xffffffffecececec, 0xfffffffff0f0f0f0], [0xffffffffff000000, 0xffffffffff00ff00, 0xffffffffffccffcc]]]
def x6 : Nat := 7
def n88 := g4 W x6 8 0x407a13a1393884e664438b884e8e213a13b88742742742780fc0742747109c5c42742742703642788742702642763109ccc427427684e84f10e84f10f10f10e3a21380f443a13b1910f80e02d10e84f5643a6ec131b18702b7b889c89c89cd8c89d9139139138075dab21d37606c5dc02cacab223ba6ec0d8b38021c276d09d09d09d09d09d09e03e21eac874dd81f362ee015da23a23b907447c07688e88f20e88e88e88e88e5c447447447447ab21bb04c6c80bb808741389904f04ec03a09e09e09dc13c13c13c138f209e09e09e09e03e09f01f01eac874dd31b0e2ee027565dab21d37361c59c010f443b443a21da21f00ee40e110e887903a21d10eda21d10e887443d88887903a21d10e887ab21bb04c6c3021880166
def f64 := g4 W x6 8 0x15aec872dcd87156003d88e911d11c1b911d205e492488e12492ab21bb04c6c003b805ee648159248e15d90dd81b000cc00cd223b7606c002b001b5602ac86e98d87000ce009576437361c002b001b63863863863863863863863863863863863923923923923a23863863923983a23c43c43c43863c63863c43c47983a2386393818f18e18f18e18f18e18f18f18e9d0c78c7ab21bb04c6c18c3812e423a11e20e8476847423a11d08e847423b883a11d08f80771070847423c41d08e8476d08e847ab21d376098d861880173
def M15 := g4 W x6 8 0x12392392385b123a23923923a23a23a43a43d590c131b16105dc032e8e91d43dd90c0d8b082cc00ab23923923853123923923923c2848ec0e41ec0e48e48e10c16303b03d590dd31b0e105dc046e8e51ca39478a30721e0fd76437361c20b30045c2742742707109da13a13a13a1384b213a13a13b0d109d09c2188603b5590e5bb04c6c5dc04863913b44e89c1f88c06ebb21cb7606c59802133488ee5bb0362ac007bf8380bd564396e98d871670059
def H87 := g4 W x6 8 0x8473078478470f630784720f6c423c23c7211e11e4466ec131b082ee01bf8748ec1d23cf90dd81b082cc00c187187247247247247247187247247307247bb56437606c20bb806560e60e88e88e88e88e88e88ec0e60e88e88f764376098d8417700cbc39870d648e91c87a4748e91c87b0748e91cc398730e61cc3a470b630ec1c298c3a4748e12c91d23a47bb21bb036105d8060a1e43c8798730f2421e61cc3847488edd81b082cc014383a23a23863223a23907983b6111d11d11d11f1956437607cd8417700ddc3a4760e91edc86ec0d841660060
def e98 := g4 W x6 8 0x61c91c61c61c91cc1c91c91c43891eed590dd81b0c2ee01659c1bc19c1bc19c19c19c99c19c99c19c99c19c19c19c19c99c19c99c19c19c19c19c19c19c19cc9c49cc9c19c49cc9c19c49c49c19c19c19c19c99c91d9406724712e067187247067267067067267127227ad564376098d8c3816560e88e90e88e90e88e88f5a4376098d94177008fc0e88744388f221d10ec076607088744388b181d10e887443a21d10e607443a21d10e887443d590dd826361820c400b8e0e90ec0e60e90e90e90e90e90e90f76437606c30417700b3c1d11d11c43911d11d81cc1d11eb486ec131b082ee014f8748ec1d23dd90dd81b082cc00c183a2387f223a23907a23a23a23907b03a23a23a2387707306f223983a23867223a23a23a23983a23983983983a2385f183b03857183a23983a3888e2e22384f22393888e2e223939564376098d84187027d
def A78 := g4 W x6 8 0x1471471472472872871471470b6287bb56430362c30bb8059487487c07740e1a43a43a43a43b156430566c58617700ab90e90f80ed21d21e81d21d21d21d21d21dbab21826364058bb8064c8e48e2bd80f08f08e48e2ac48e48e48f48f08f08e48f48e48e48e48f48e48f48f08f8a123d23d238607607a07a0f607c07607607e076072472d091c2b891e91c91e91e11c05a11cb4607e07607e07ab21ba6361c30c3815a538540160981a3c3564374c6c386178007ba38a70a38a38147147147147850c1c43c51c51c29803aed590dcd870c2ee01df661bb21b9b0e1859c010f07183911c88e447223911c88e44713e223911c88e4471838c1c60e447303b1838223911c45860e447223911c88e447ad564376098d8618801be
def W18 := g4 W x6 8 0x423a11e20e8476847423a11d08e8476220e847423e01dc41c211d08f107423a11d08eda11d08f564446ec131b0c31002eda11da11d08e8476108e847b1108f207423a11d08e847c03b9038903c81e94423a11d08f207423a11db423a11d08e847423998847423939564376098e9b0c31003f981cc0e6071a6303b3038908c0766070607303914228c07603981cc0e33c607303981c4b8c0e607303914228c07603981cc0eca181cc0e32d564376098d940c310040983b3071223039284a1839838875d90dd81b28185dc029e23983a23b03983a23a23d590dd82c36185dc024223a23a23887223a23b03983a23a23a23a23a23d590dd82636105dc036221d10f207443a21d10e887443a21d10f2079038c03b9038443a21e40e887443a21d10e8874d110e887443c81d10e887443b28887443968887443a21d10e03c887443939564376098d8b0c31004c323923a23a23c23a239238bf123923923d23a23a23923923923923923a23e23923ba47090e90f08e90e90e88e90e2ec90e48e5a12385f123d23923d23a23e23a23e23a438b7243969564304c6c586187027d
def D55 := g4 W x6 8 0x48e3ecc7b891c53891c91c79891de1bb21bb036185dc02b74c3223b7606c30b38021ccbb21bb0366430b3802261d23b0748f76437606c28b30030607423a11c75908e607423a11d08e847423a11d80ecc0e1981da11d08e84763108e607423a11d08e847423a11d08e66211d08e32d56437609919b0c31003cd83a23a23b03b44730744744744744744744744744710ebb21bb0466c30bb807960e60e88e88f20e88e88e88f40f40e88e88e88e38c88e88e88e88f41e88e60e60e60e60e60e88fa2183d03d07983d83d8384474474470ce3076c223a23813223a23a23d07a23d83d83f3111eac86ec0f9b0c30e053587648e30e30e48e60e48e48e48e48e18c48f6eac86ec0d8617700cd
def u63 := g4 W x6 8 0x223a23a238c3a23a83a23a238c3a23a23a23a23a23d59109bb036185dc039211dc41c211d08e847423a11d08e847423a11d08e847883a11f00ee20e108e847883a11d08e847423938847423917211d08e4e211d08f5643766c131b0c31003eb09d09e21d09da13a13a1397109d09d09d09d09d09dc43a13a13e03bab21c376098d8bb808d41e20f223911db020f223911c88e447303981c88e60766070447223938447223a8a447223883c88e447223911c88f7eac86ec131b0c310036d08e847807e01da11d8423a11d08e8477807c03a11f00ef00e108e847807a11d08e84747108e84727108e8476d08e847ab222b76098d8618801c1c1c60e447223911c88e447223911c75860e447223911c88e4471838c1c60e447303b1838223911c88e1cc307223911c88e447223ddab21bb04c6c30c400f2e1c61c81861c61c91c91c91c7f891c43c91c91c91c91c91c43cc1c91c91c61c6c1871871871a618718718724717e1873071562472470ee11e0de187247247036247247247bb56437606c30c38130630e3ec21e21e21e30e30e30e30e22410f1871870d6630e05d564476ec0d861770103
def B24 := g4 W x6 8 0x48e48e48e21e48ed41c123923923923a83923923923d5a321ba636185dc03a70e30e30e4bc30ec61c44860e30e30e1ecc4cab3e437606c30bb8067e224426664470447223911c88e4472238ff111d8c42562238af3058088e44727088e44724e223911c9c22381c223911c88ed911c88f86ac86ec131b0c31003dd2f04301c7864466ec131b0c2f000d1330cf90dd81b0c2ce0089ee04a0588a30d08cab21bb04c6cc86178008588e88e88e3cc88e88ec0e60e88e88e9c447307447447447447447ab21bb04c6c28bb8088e8470847807a11da11d08e847423b423a11c8f908e847c03a11f00ef00e108e847807a11d08eda11d08e84733108e84727108e847ab21bb56098d8618801e7
def l43 := g4 W x6 8 0x42705f0d44e89e13a27c4e89cad913c2784f0bd13a27c4e89d1395742784f0bd13e2744ec1d83c27a0f43d83f0744f89d83b07e0ec1d83f07ab2dba84c6c5d807e6f05e49c9392724e49ca981792730e61c4798724e61ef5596dd31b16600e2bd13a2744e54c0bc17a2721ec1d13b07ab2dba8466c59802daf49c2f49c8f61d2761ef4b6e8cd8aa803de8e68e52d84f28f84ec4ec4f44f44f84f84ec4fc4ec4e6e313f13d13da3b13f13e13b39c677189f89d89f89f89df8c4ec4f44f44f84f84ec4ec4ec4e68e68e68e68f84faa313b23f23d83bd905590dd82d4c6c65c0a8627113889d909c089c44e2271138b8227113938227113889c44e227213909c5c113889c44e2e089c44e22733044ec44e147213911d82c186ac86ec16a63631003f341e50c4dc48d41e46c44dc0f41fc0e43dc0e42c41c3bd60f60e39c37c36dc0fc0f60e35d60f60f60e31c30d60fc0e2cd60ed6c028c26c24c20d60e8ed8382702301f003339c0ee6703b39564376098d861970291d8266228307107883c41e4fc3071838c1c60e30718393b0c1c60e307183ac830788820f630703071838c1c3f860e3071838c1c1d1838c1c5c21807041e20fab223376098d861880238
def F97 := g4 W x6 8 0x4f4474474472f604f04f04f44744720f6074476076074474472e64474474472ae4474474e223d596dd323361c5dc05b67a4709e91c87b0748ec1d23a472a648e91eecb6e8cd8716600c2ce19c378670ce1bc338672ce19cb38670ce19cb39272b624e49c9397306705f0d24e19c638c738e31c639c70ce31c678c738e19cb38c730f5eacb6e98d8bb00fade89d13a272a605e0bd1390f60e89d83d796dd323362cc016d08e09e88e88f08e88e88e5ac88e32c23c27c23c27a23e23a23e23a23a23967423c23a23e23a23b03b03c23d03d07b03f03a23e23b03f03b03f03b03b03f03a23a23c23c27c2795f223a23a23a23b62ac86ea131b0e30e05693c13c91c91c91c91c91cb1891cc1cc1cc1c43cc1c91cc1c13c13cadaf5590dd31b0e2ee02393d11d11cb1813d11c83d81d11d81d11c13c13cab9d590dd423361c5dc038e7a4721ec1d23b0709e13ca9af486e8cd871660096
def y81 := g4 W x6 8 0xb396733632e8cf19cb39672ce59eb39678cee1dc3d27a4fa1dc3b4768f51ea7b47c8ed1dc3b47ab2131b161c61805ab3833833833993033833833833833943943943943923923827ddab2131b161c5dc04133833833993033833833833833833a43a43a23827a23a23a23d5909919b161c5dc041338670cea1d2384fbb2119b161c59801d31c33c31c33c31c31c31cb1c31cb1c31cb1c31c31c31c91cb5891d452472473160c704f2470c71873871873871871873870c718718f1873870c72c71873070c76c063867867977063863863923863d7ab21ba6361c61c0ac27a23a23963027a23907b03a23b03827827973223baf21ba6466c38bb8071cc719f3558eb1e63ac7d8e60c5fd31e27e5723ac770ee1e63d87b1ee1fc3ac7d8ee1f83ac72ee58eb1d63ec7c8e57cb1eacb6e98d8718601b79e09e09e48e48e48e48e48e48e5ec09e48e60e60e60e21e60e48e60e48e48e56c48e48e48e48f76acb6e98d871770170
def v98 := g4 W x6 8 0x2792724e6cc13c9390f613c10fab1dba6241c59802722722722736e22722722704f04f20f22722704f04f04f04f04f20fab21ba6464838bb8089c9c939b304f21e13c2790fbb21ba3241c59802364743d89e10f8edd1920e2aa00bbce39c738e71ce39e73b4768f19e339ab1a74a794e39e53f0768eb1d63cc799eb1da3ac7d0eb1eac87cdd3071860169a70a70a70a70a70a73073073070a70a73460a730728728708fbb5643e6e9838bb8082c9c49c49c49cd1849c49c49c49c49d81d81d41c43d41d41d41eac87cdd3230e2ee020d4e29c53b0750e23eec87cdd1871660075
def e95 := g4 W x6 8 0x49c49cc9c49c49c49c49c89ced889c89c89ceb941c49cc9cc9c093893993893993893c9824e64e44e24e64e24e64e24e73c24e5a113b2844e15c60ee0e60e60e61e60ea0e60ec0e60e60ee0e60ee0f564374c6ca0718702b389ce9889c89c113913c1844e44e72c44e44e14cc0e41f764374c6ca0717700f0e9800b02c131929564446e98d940e2f000ff65d9111b9b281c59c010e9c29c29c29c29d9cb053898c29c29c29c29c7814e14e14e14e90e11e14e90f5643d6e98d871770136b2ec87add31b0e2ce0087a734e33e63ca794e70c6ed49e93c4f98e69cd3ca7b1f29e93d2719f31e63ccf98f31e63c4f98f61ec7cc7ab21ba6241c618062e4e24e24e6fc09e09e09e24e24e6dc09e24e24e21e09e09e09e21f76ac86e989071770112
def G48 := g4 W x6 8 0x42730e0be13c2784e0bc17c2785f09e13c2730e61cfda13b84f09e17c2784f09e1798730f09cc3b30f61e13c2f30f41e8798730f61eac86e9d31b17601dfc382f05ec1782f661c17987ab21ba7466c598024a11c13e09d2c4473e682784f82784f447447704f04e88e7bc88f04f04f09f04f88ec4139d7413c13e0b04e364139e7413f0904f88f04f04e88e88f08f09e88f04f88e88f88e88e88e88f88e88f564446e98d8718702a293893893a23a23a238938939eb093893893cb049c49c49c49c49c49d11d11c13d11d11d11eac882dd31b0e2ee02c73c91c91e5848e48e7acc91c123b3a6814f1a4424724704fbb564446e6c38bb807d53a4714e29c53a4748e13eec882dcd87166008bcf1a09dc13c13c13c13c13c1389904f04f04f04f04eac82782780fc07827c07ab21ba6364038bb809cd976ac86e6c8071670043
def m80 := g4 W x6 8 0x10d85885d564374c6c787167005d84d76437363c38ab0020c2602ac86e98d87020ce009d76437361c082b001b44e44e09f08f04f04e44e44e82c44ed882784f82722740e227a2782784f227a27227227227227a27227a2782784f227227a27227a27227a2704f84784784f84784784784784784f84784f84f3fe227a27ab21ba63e6c38c3816044ed804f227227406227227961139138279138278278278278279fb5590dd19f361c5dc04664e24ec91c91c91c49c49c49e5824e24e80c48e24e24e24e24e24e48e24e48e48e09f6eac86e98d87177014e93a4724e49d2392748e13edc86e8cd87166008c
def e73 := g4 W x6 8 0x1782fa0e0bd82f741c17d079321ba6466c598023e4e24e24e48e48e48e24e24e24e24e48e24e48e48e48e09f76ac86e8cd8717700fa89c89c89d11d11d11c89c89d11c89c89c89d11c13d11d11eec86e9919b0e2ee01f72724e8bc91d2384f48e49c93a4744648e49c9392724e6dc49cd192399312724e14c91cb192384f2f648e91d23a4748f76437466c38bb00d94f24e49c2792724e6cc49c2792709e13c27a2b488edd19b0e2cc019d785e17d0e17ba1c50e17d0f2a437466c554022e7a23a23827827b44744744604f44744770285887d42223a23827a23a23a23d5910dba6361c5dc04d27a47705436a224748e13eec886dcd87166008a
def J32 := g4 W x6 8 0x1893893827827827893893893a2f312712704f12712712737e12712712704f12704f04f04f4b6127ab223b74c6c38bb80bd5ec1782f05ea1d43a2b02f60bd4388f6a1c28705ea1eaca90dd31b16600e391c91e9809ec91c123923a53123b49e8164424714e24704fc3764374c6c38bb807ec9d2392724e91c93a4709f764374a6c38b3004659764374c6cc87167004389c89d23911d11c13d11c89d1d91b919889c89d05911d11c89d342271b111d13911d2c22722722722737622734e44732e2272272271b089c2b911cc5911c13cbf911d11d11d11cb3911d11d644472d2ac86e9919b0e30e056f13913913a4336089c89e9809e44e44e09e44e09e09e09e8fc09e09f223374c8cd87177011993a4724e49d2392748e13e7c86e8cd87166008c
def K11 := g4 W x6 8 0x267a7b26f6c799fb1d31925a67a0f1f76c7b4e77d69ed39c75a735ed8e67d69c598c7b63ccf30ed8fb1f6396f6c7ab21ba6361c65806929db014e19e14e14e14e14e19e14e34e24e24e91c24e24e24e9dc14e34e09e18e14e14e34e14e14e34e14e34e14e34e14e34e14e19e14e24e18e18e19e18e19e18e18e19e19e9cc14e34e18e18e09e18f564466e98d8718702be93893893d3049c49c91c91c91c49c49d219923893893893893893923893923923827d59f21ba6361c5dc053b38670de19d8670ce1bc338670de19c338670ce19d43a8747e05e0bc33a8705e19c638c758e31c638cf0ce31d8c758e19c378c750f564c86e98d8bb00edd3867853867853853867853b2c7014e14e14e96123a6b123a57123863827923863b0a71b029d33829c29c29c29e150a795029cb1c29c57829cb1c31cb1c31cb1c31c31c33c31c31c31c91c31f0d590dd31b0e30e053d13913913a53113a23913913d3089c89c89d11d11c89c89d11c89c89c89d11c13d11d11d11eac86e9929b0e2ee02c927693cc49c49c49c49c49c49c49c49c49c49c49c49d5824e26283887893a83d590dd31b321c5dc04de4e36093a5f093893923a5848e5a123a57123827923893a3b2372330938939239ef1238938d824ed20938939db0938939c30939ab12399b0938938ab12396b12396848e48e09e60c48e48e48e48e48f76ac86e98d8718702b6
def H70 := g4 W x6 8 0x13c09e447223911c88e44769088e4472d088e447027911c88e447223911d4b888e447223981cc0e607107981c88ecc0e0c0e447223998447223938447223813c09ea2c447223911c88e447bb564376098d8718802999e847423813d08e847423a11d08ea5c04f423a11c09e04f423a11d08e84759108e8472d081ec07423b6038603b01d08e84763108e04f027a87211d08e847423a11ccc423a11d08e2e211d08e4e5590dd826466c38c40156cf44744704f44744744744744744720f6074476c0e181d11d11d9888e09e09ea0c88e88e88e88e88f76437608cd87177017f84704f44744784744744788f44719611e13e11e13d11f11d11f11d11d11e11e11d11d11d81d81e11e21e23e21f81d11f11e21f81e21f81d81d81d11d11e11e13e13d3a88e88e88e88e88eeac86ec931b0e30e052719c37c7533a678ce99f33a678de99e33a67cce99d33e6751650e8cf0bf1b89d33c678de99da3b478cf51ea7b474cf99e33a67cced1f83d596dd8263630c03d9781781791391391391391391397089c89c89c89c89c89d4180bc89c89cc1cc1cc1c43c89c89cc1eed596dd826362ee02f17a13a13a13a13a13a13a83017a13817817a13a13a13a13a7109c83d09d09d81d81eacb6ec1323362ee02917a2744e89d1382f44e89c87a2744ec1eecb6ec119b16600b5
def Z30 := g4 W x6 8 0x90e90ed41d21d21cc1d21d21d21d21d21dbab21826366458bb8064c87487660e141d21d21d21db4871624304c6ca0b17700ab88e88e88e88e88e88e88f88e88eacc88f88e88f09e88f88e88f88e88eabc88e88e88f09e88f88e88e88e88f08f40e88e88f88e88f88e88e2dc88e88e2ec88e88ee11d11d11d11d11de238ab2182b4c6c58c38148c4e44e44e84e84e44e44eaac44e44e44f2c227227427227227447447447ab218294c6c58bb809463863923923cb091c91d558a4247247247618e031dddab2182b362c5dc03964e89c93a47bb21829362c598018231c33d31d31e31d31d31d51931f31e31e33d31f31d31f31d31f31d4f94da31e13f11d31f11d49931f31da1da1e31ea1ea3da1fa1d31f31da1df438687e074c737131f31e31e33e33d47931f31d31f31d31f31f11dcc4c7cc7ab21bb04c6c38cb8181e3867863867863863863963863963863863863863923a47923a8a48e48e18e09e48e18e30e70e30e70e30e30e18e30e31e30e70e18e58e30e60e18e18ec31c33c33cba18e18e18e48e18f7eac86e98d87187028f
def S46 := g4 W x6 8 0x93893b22722712712712796093893adb093893893913893863863863923dbab21826362c5dc04aa4e89c93a47b721823362c59801824e24e64e24e24e24e24e44eb4c44e24e44e84e24e24ecc9c093893893893a93893913893993893993893a93893a93913b2844e17c90eaec90e24e90e90e24e90e90e90eafc90e5a5590c131b282c61c09f2272274272272272270b6487487487bb21826365058bb8059e3963863867863863867863963863963863963863863863863963923acb063ac7123863923863863863963923abf063923abb0638c3863863963923923863b2c7018e18e18e18e48e18eec5590c131b1630e051d13913913ac3113913913d3089c89c89d09d09d09c89c89c89d11d11d11eac8609921b162ee02518e18f4c0c70c724724758629091c91c91d8638247776c486098d8b17700e593a2724e91eec86090d8b1660060
def K24 := g4 W x6 8 0x1271271272272271271272271270c70c7247bb56430466c58bb806544e44e44e84e84e84e44e44e44e18e18e88f764304c8cd8b17700cb939275e644e89c63a2724e49d13a2724e49c9392724e89cc98939270b618e31c638c718e89d23aeb0c7bb21823362c5d8060b1c6392724e49c1792718e13e447608cd8b166009688e88e88e09e88e88e88e88e88ebac88e88e88e88e16223b7564305498d8b1770100c748e91d23bbb2182a362c598018a272274478278278272272275c62276c413c13c17913adf113d13c13c17c17ad489e89c89c89c89c89c89e09e0bc89c89e89c89e89c89e89d11d11e09d11d11e09d11e13d11d11e13c89e89eac86098f9b1630e053313b6111c89c89d6d911c89c89e5805e44e88f56430467cd8b17700d1
def S30 := g4 W x6 8 0x95ec6d33f53cafd4ec4cc2d2bd73a67ea7b4eb5d69ed3da7d4e67d69c61967b63cafd8fb1f53ab76c7ab21826362c65805fa9db014e14e15e14e14e14e15e15eb50a71a712712760e0a712712762e0a71a70c70a70a70a71a70a70a70a71a70a71a70a70a70af0a71270c70cf0c70a70c70c70cf0a71a70c70a74470c7ab223304c6c58c3814bc9c49c49e5824e24e44e44e24e24ec0cc49c49c49c89c49c91c91c91c91eacf90c131b162ee0255271b049d87849c49c89cb42272b089c89c31c89c49d7f97d97b849c49c89c89c49c6c12769049c49d69849c49c49c89ccd849c49c5f831cb40c72d031d63831c31c31c31c89c91d57831eed590c131b1630e0521893893863863863ad049c49c49d799893893893893893893817893863863863893c23d5911d826362c5dc054e2722760e4274274474272275fe5f65ee2272275c64274272274b089c6c4274b109cac22722722722722742732e2272272271b089c2f911d11c0bd11d11d09d11d11d11d77911cb4ab21826466c58c3813dc23913913913b0336089c89e5908e05e44f08f223304c8cd8b17700d393a2724e91e7c8608cd8b1660060
def J92 := g4 W x6 8 0xa3923923cb091c91d9d891c91c91d8a3bbb56444606c58bb8060d38a744e91eec882c0d8b166005f887443a21c60e887443a21d10e887443b18381838c1c241c60e887443a21cb4443a21cb4443a21d10e887443a21c744438c1d10e887443a21d10e887443b2b221d10e4e5590dd826365058c40130e726706706f06706706f0672670672672676e033833b26700ce0ce0ce4ce0ce4ce0ce4ce0ce0ce0ce0ce0ce0ce4ce24e66033b2f093833893893833b0670670672672276560672270f019c31c31c19c99c19c19c99c49c89ec5590dd8263630e05fd9c19d380cec19c0338338338938939b049d85844e0ce44e44f76c486ec131b177010588ed11db1874474874474471874474474474472e223a23a23a23d590dd82636645dc043a27227227427704e84e44e44e44e44e44e84e44f84e44e66113e13913c17913e13a13e13e13b7089f09c89f09c89d91889c89c89e0bc89d09f09d8227c27227227427827907907427c27227427c27227c2742701e2274274b2ac86ec15a63630e06039d833806760ce24e24e6c1271273609383383844e0ce44e44f76ac86ec159b1770105
def i58 := g4 W x6 8 0x108e847423813d08e847423a11d08ed6c847423a11c09e847423a11dab908e8472d108e847308230211c32211d08e847027a11d08e847423a11d08e84769e423a11c9cab21bb04c8cd8b1880259c70c70c70c70c70c70c74474476a60c71504c088e88e18e18e18e18e18e18e88e88ed2c18f76437608cd8b177016488e88e88e09e88e88e88e88e88ed4c88e88e88e16223a23b7564436098d8b1770100a3a4748e91ddd910d81b162cc00c713b2272272272272274274272e113913913913b4b113b227227427427227427ab21bb05498d8bb809d67649c938670ce89d13dd90dd82a362cc010511d11d11f11d11da1911f11d11e13d11d11d11d11d11f11d11f11d11d9f911d11d11e13d11d11d11d11e11e41d11f11d11c5b911d11f11d11d11d11d11dc23a23a23a23a23a23bab222304c6c58c3813b49c49c49d09d09c49c49d9d849c49c49e5824e24e24e24e84e88e88e88f564416098d8b1770127
def I14 := g4 W x6 8 0x84e84f10e84ed09d09d09d09d09d09dc43a13a13e03d590e9bb04c6c5dc03ab40d02c2304c00e038054bb564447cdd81b17800968c70cf4c76e64c7cc78c78cf4c7cc74c74c78c74c74c7cc74c7cc76d66be8c784fc4768e4c7cc78c74c74c766e8c79879877516c098e98f98f88e31c98eccc98f98f18f19e98f98e98f98e98f98f88ec9c98f98f564376098d8b19702dcc72c70c70cf0c70c70cf0c72c70c72c70c70c70c70c70c72c72476de0c76ce2470c72470c70c70c72c724757e0c72470c71870c70c72c72472470c70c7618e18e18e18e48e18ef0d590c131b1630e04e713913913b63113913913d3089c89c89d09d09d09c89c89c89d11d11d11eac8609929b162ee02518e0c7063831cb4063831cb4063831db3818e0c7063831c18e0c7063911c88ed6c447223b3f031c18e49088e150260223911c18e0c727018e0c727018e0c765e063831c18e0c7063911c88ec8c0c7bb564376098d8b18802b5c70c7a6063923923b63123923923b247786ec86098d8b17700c093a2724e91eec86094d8b1660060
def k76 := g4 W x6 8 0x30e1870c3861c5c0c3861ccc0c3861c30e66061c30e0d08a39b141ca0e187283941c6c0c3861dc9830e1870c38d8dec1870c3861c1601c05072839ab061eed590f9bb04c6c62008c2284609802c0d04c0d00c986ec87cdd826362f00133838c1c60e3071838c1d40ea0733060e3077261838c1c60e3071838c1c60e2e0c1c60e6638f034503a81ca210c0a075039a70c1c60f5643e6ec13233631003d987187187187187187507507360c38c38c39b1c582c070283a839a30c3dd90f9bb0466c5dc048f846058e2c1a0292ac886f9bb04c6c5e002026070380a9764437cdd81b167006289c89d09d09e41d09c89c89c89c89d09d09c89d89c89c89c89ec1d09ccc427227227227627227627227b07227b074276fe42727089d89c89d89cc1d09cc1cc1cc1d09d8c307607e07307b07427307b07427b07ab21bb04c78d8c3816ac21c32421e10f087219087843c21e10e2e421e10edfce10f807843e01f00ec637b421e10f0878439590876210f087843a690878438c03e01da4ab2223e6ec131b188020f
def k42 := g4 W x6 8 0x1107189107883b883c03ddda20f10761b1107883c41e01f00f43601f00f883c41c5c883c41d1c883c41e01f00f883c41eac888dd8263648620070fb70c8320006ddab22237606c90bc0039e406d58f11bb0364859c01371c31c31c31c31c31c31c31c31c31c31c31c91c91c91c91d11c31c31c91c61d11c61c61c61c31e31c31ca1ca3c61d11c31e31c31cb1c31cb1cb1c7a18e58e48e66063963d590dd826364461c09738e38e38f38e38eeac38f38e38f38ee9d88f18f18ea8ea8f28ea8e38f38ea8fa8fa8efcc4754773e72e9479871c79c798770e706c47d075471c71c71c71c78c76b19c038ea8fa8fa8e6bc38f30f5643e6ec131b19702a6938938e38938e38938e3a13a9884e18e84e84ee8c84e4e093893893893893a93893a93a13a13893a93893893893893a93893a93a13a138938938638e3a138638638638e3a138e3863a1393818e28ea8e18e84f5643c6ec131b18702d4c7063831c18e0c717018e0c7746063831c18e66031c18ec18e018e447063911c88e2e031c3239b031c463063831c18e1e031c18e088e4471b30d590f9bb04c6c620082a13a13a13863a13b427427427427427618e84e84e88f5643d6ec131b17700ea
def M68 := g4 W x6 8 0x2247b603200370dd90dd82636485e001d320370c76ec131b242ce009b81cc0e6077a6303981cc0ef2c19081e40f6c484207903cdd8c0e607303981c81e43081e40f303981cc0e607550c0e607172ac86ec13233648620073f0730779e78e6c48841e41e6dc60e60e60e41e0e107907983983dd90dd82336485dc04320f78674441e83cd9983b0741e83d83c76ec119b242cc0163e3801a0e039564436ec131b242f000e1e18036ec886dd81b242ce00a9323c36ec0d92156003d
def X27 := g4 W x6 8 0x46738e99d33c678ce99d33c678ce99d33bfb3f7467b0f89e33c674ce71ce3c6738e71d33e678cf19fa39c7b0f564376084d8c300cc670670670670670670672272277e6227067187187067307227b9564376084d8bb808260e84e84efcc84e60e84e84e84e84e84e84ec0e60e84f56437608501b17700efce89c33b0744f724376080d8b30034f0e70efad11f30f30e51f50f50f50f11f50ef9cf5d50f60eefd11f11f50e70e70e70ed8387987d90e1ea1ea3ea3ce38e1ec1ce1ea3ce1dd9a61ea3e61d9ca87a8fa87a8fa87a8fb0704eab21bb04c6c90cb814661c30e18761870187047861c623df30c3861db0187047823c1d0c3861c5c0c3861d1c0c3861c30e187047823c11e08fc3564376098d9218801bfc1c60e3077c60c8891ef841e20f1838c1de99dd860e307183b6222083c41e70c3071838c1c5c1838c1d1c1838c1c41e07041e20f1838c1eed590dd826364862007fbdb107983983bcf3b7183b624420f20f37e307660e60e5c20f20f7563b76098d921770112
def x83 := g4 W x6 8 0x30e0bcc398705ec17b0730f36437608cd8b30047e744e19d13a27bb21a30466c59801a70e0bd13b44e89cc3dd90dd7a3362cc00f304e60e84e84f04e84e84e84f04f04e84e84e84f03c84f02d04f60e84f60e84f84e84f84e84f84e84f84e84e66213c07413d83a13d83a13e13a13e13a13e13a13e13983983c13983983a13e13c13c13f03983d83a13d83983d83a13d83d590dd826426c61c0c8f3833833833833833833913913c031138338c38c3833983913ddab21bb0426c5dc04130730742742742742742742742766213a13a139b109d09d81cc1d09eac86ec11a1362ee023309d09d09e01909cc1d09d09d09d09d09d09d81cc1d09eac86ec1320362ee01e19d1386760e89eec86ec101b1660069
def R25 := g4 W x6 8 0x427427227227227227227227227806227427187227227307187bb324376098d8bb808467067067067067067067227227836227067187227067227227bb564346098d8bb808261c61c89c89c89c89c89c0bc89c89e0b889c61c61c61d9139138c3ddab21baf4c6c5dc0457071838c1e17860e30701780be15860e607303c2700bc60e3078461838c1c60f02c3071838c1c5c1838c1e03860e30701780bcc0e6076c00bcc0e307183d59d21bb04c8cd8c40117c2742742766183a13a1397109cc1d09d09d09d09d09d09d81cc1d09e6486ec1323362ee023509d09d09e0d909cc1d09d09d09d09d09d09d09cc1d09eac868c1323362ee01e183817a13a13c17183983983a13a13a13a13b427427307307ab21baf4c8cd8bb807f61c61c61e0f861c61c0bc0be0d861cc1cc1e0b80bc61c61c61e0180bdb005e60e30f767486ec119b177014b
def L60 := g4 W x6 8 0x2339c74ce99e33a674ce99e33c674ce99e2da2ba33d87c4e99e33a6738e71e339c738e99f33c678cfd1ce3d879921bb04c6c618066213a13913913913913913913913c53113a138c39139139838c3d09921bb04c6c5dc042213a13a13c53183983a13a13a13a13a13a13b03983a13cc90dd826406c5dc03c33a270cec1d13d090dd820362cc00d319ce3a674cf19d33a674cf19d33a674cf0ed0ad19ec3e274cf19d33a6738f19ce39c74cf99d33a67ccf89ec3d590d18263630c033119ce3a674cf19d33a674cf19e37a674ce99e1ba13a33d87c4e99e33a6738e71e339c7671d33e678ce99f339c7b0f564375e98d8c300d361c30e2e061c30f10c1870c3861e1f830e18701780bc05e18701780be1d860e3070c38c1c60f0dc02f0c3861e11830e1870c3c0f00bc30e1870c3b6005e3070c3ddab3a4376098d8c4012461c61c61d3830e30e05e05e05e60e60e05e30e30f07c30e30e30ecc02f187187187605e60e30f566c86ec131b177016f
def r87 := g4 W x6 8 0x108e847423c7b211cc0e607423a11d08e847423a11d08ecc0e108ec07303981cc0e607423a11d08e847423a11d08f1ad5643760b131b28310038183a23983a23b03983a23a23a238875d90dd82636505dc02ce2722722742782742722722722722722742722762722762722722f22722f227c27427c27227627227627227227627227227227c27427227227227427827307307427c27227427c2722762730765089cc1c67aac86ec16263630e059b10e887443c6f181d981c221d80e607443a21d10e887443a21d10f1ac607443a21d10e887443d590dd826365020c400b960e90ec0e60e90e90e90e90e90e90f76437606ca0417700b388e88e88e21c60e60e88ec0e88f5643760b0d8417700a88679c71c78c69d22fa19c71c1be19e19e71e19e1be1be27a19e19e19e19e19e71e19ed1ed1e25a19e1be19e19e19e23a19a19e71e61f348267fe86798782f8678678671c71c71c76c0e3c33c37c33c33da38e3cc3d59d21bb04c6c65c0b8b38e38338e38338e38338e3833933833933833933833933833833833933833933833933833933833833833833913c3f113c2f11399844f01c0ce30e44e0ce0ce0ce18e38e44e38e18e38e44e38e0ce18e18e0ce4ce0ce0ce68e18e30f566486ec131b187031e
def Y13 := g4 W x6 8 0x111d11d11d21d11d21cc1d11d11d11d11d11d11d11ed486ec131b282ee01c908e847423823c11e847423823d08ed86c070847603b01d80e08f423a11d08e8474239388474238aa847423a11d08f5643764c131b28310037108e847423861d08ed08e847423a11d08ed861c061d08e847443861d08e8476d08e847423a11eac87add826365062005cf1d09e47909c9c42733031c5c42747109d09d863a13a13a13827a23a1393884e2e213a13a13c8b213827a13a1393884e66213a13b4274270c74270c70c70c71d109d95831d09c9c0c744739e0c7427ab21eb76098d8c38159f04f04f04f04f04ec31e09e09c13e4467add826362ee015d21c84ed09d09cd884ed09d09ce5909eec87add826362ee01716488ef5bb04c6c59c010e21da21da21db1838443a41c60e887443b6887443a21d10e307443a21d10e887443cc8887ab21bb04c6ca0a1880166
def K40 := g4 W x6 8 0x1a488f11bb0365059c010e5b8118d0cab22237607cd94178006a996e4446ec0d94167004495e0c940b0940d08cab21bb04c6ca1017800889976437606ca10167004488e88e88f29c88e60e88ec0e60e88e88e88e88e88e88e88e6c447ab21bb04c6c68bb8088e1d23b0748f76437606c68b30030423b423b423a11d8423a11e4f908e10f423a11d08ed20e108e907483a11c21e847423b6847423a11d08e847423a11ccc423a11c9cab21bb04c74d9418801e7
def g21 := g4 W x6 8 0x41e41e41ecc1e5f8c1cc1cc1c48841e60ecc1e438c1cc1c35a4476ec131b282ee020508e847423cd7181cc0e847423a11d08e84766070847603b303b423981d08e847423a11d08e847423998847423a11c5c423a11c65aac86ec13233650620079f07447447607688e60e88e88e88e88e88e88e88e88e21d76437608cd9417700f2c0e607303b625d881e607303ccf181c8a181c81e40f996303b303890840f303981cc0e3a181cc0e60721843081e40f303981cc0e19c607303a1a6073038b9564376098f9b28310046f83983983cb73307122303983b230c1cc1c31adc86ec131b282ee01a111d11d11d983844708f307447447447447447447447ab21bb14c6ca0bb8075423a11d08e290323423a11d08e847986976423b0c2600c92cc8473ae418847423a11c9c423a11e55908e8476d08e847423a11d8c423d59111bb04c6ca0c400f84bf223b95e4473a644744794e4477764446ec0d9417700af
def r42 := g4 W x6 8 0x60ed11cc1d11d81cc1d11d11d11d11d11c3da7c86ec131b282ee019d87223911d911c111c88e447223911d861c88ec30e088e4870c3911c88e4476c88e447223911f0d590dd826365062005ce11da11c211c30e8476847423a11da11d08f32211d861c211c30e1871d108e8870c3a11d08eda11d08e84733108e84727108e847423a11eac86ed5826365062007f211d08ec30e108e847423a11d08e847423a11d08ec30e108e187423a21c30e847423a11d08e4e211d08f3bc8474238b8847423a11d08f5643766c131b2831003eb09d09d09c31d09da13a13a1397109d09d09d09d09db0c7427427447ab21db76098d8bb808d423a11d08e08f443b423b0847423a11db4438443a21d08e887047a11d08e84727108e84727108e8476d08e847423a11eac88add82636506200707071838c1c88e447223911c88e447223911c88e447223cd7111c60e307630704473038c1c60e447223911c88e447223911c88e1dd76ac86ec131b2831003cb83983cdf223a23907a23a23a23907b03a23a23983983a23cc3223a23a239838d860e60e60e60e88eb4c60ec0e76c60e60e34c60e88e88f22c88e88e88e88e88e1cd1bc1bd764376098d941870261
def u21 := g4 W x6 8 0x23386f4ce99e33a674ce99e33a674ce99d93b278cf49f13bb133c674ce99e8da33d87c8e99f33a674cf99d93d87b521bb04c6c618068223a23a23b487088e90e60e88e88e88e88e88e88e88f6a4376098d9517700ea86706f06f86786786786786f62717619e1be19e1be19e1be19e1be19d89e19e1be19e19e19d89d89e19e89f09e19d89db0c4f26d0cf09fc0f0cf0df0cfc4fc0f44d0cf84ea4cc4fc0f5643764c131b197028488708f08f88788788788760788788f887887887607607887a07c078878876076c0fc0ec0f10f10f11f10fc0f10f11f10ee21f81d81f81d81d81c9c60715621e23e21e23e21e23e21e23e21f81e21f81f81db8c0fc0ec0fc0f564376098d891870300b39b38b3ae38b38b38b39b3933cb8ce77099c99d31c99c59cd9c59cd9cd9df82ce2ce2ce2ce4ce4ce2ce6ce64ee6193993aa3ac3d0b1339939938e3b9d00e38e38e3933d682ce68ee8e64eb0f66ac86ec131b19702a093849c24e12717024e12763024e127093998127093849c84e427631849c24e12763024e127093849c24e127213b0c160093a21c84ec07b3564446ec131b18801f8e1ce1e81a7da7b8a3e799a1da1ca3da1e759a1e73a71a6d8a3e69a63a51a4d9a1ce1d9d80e1ce1ce1d9b96b8e1da1cef8e1c6b8e1d1d38776692e926906671a1cdc6876723fa3ba39841aac86ec131b2832e051f8784784784728728784728f8478478472873078479fe847847847847847187187187387387108e30f08f320c39439478c39838c3b6211e11ce1ce1f3908f08f23d08f08f08e51f08f08e1fd223376098d941870299
def k49 := g4 W x6 8 0xd2ac88edd81b202ce0087a23a23c83a23c07c83a23b447447447447ab21bb03e6c80bb8063453857a53b4a78a74a7ca74a74a78a74a74a7694f4cd4bd14f05f84ee63114e94e94f49d9651f253e53c53c57a53e53a53e53a53e53a53ca3453c47e43a53e53a53a53e53e138db643ae894f94f564376098e9b19702a7a7053b053b053b053b053829c14ec84e427a56213b00a70539980a7053829c14e0a7053924213829c84e4270c80a7bb564376098e9b18801b882768276827413d2b209d04ec209d04e8276d04e827413a09d04ec6209c05e827413a09d04e82733104e82727104e827413a09d04e31104f56437609919d3631004074ec29da13b014e14e14e14e84e84e6c0a70a742742719029eec86ec119d362ee02019c1bc19c1bc19c1bc19c1bc19c99c19c99c19c99c19c99c19c19c19c99c19c99c19c99c19c99c19c19c19c19c19cc9c49cc9c19cc9c49cc9c19c49c49c6c067067067067267227a4606726722793e067187247067267067067267127227b5564376098d8c38195447447690e111d21d11d11d3888e60e88e88e88e88e88e88e88f564376098d95177010b
def z56 := g4 W x6 8 0x33833833833833b06706712760ce84e0ce84e84f764446ec119b17700da9389389389389a24ec49c49d09dc13a13893893893893893893c17893a13893d57093a13a13c17893c17893893cbb413c43893a13d3b443a13c17893c13c17c43a13d59111bb03e6c61c093a9d8538539b029c29cd8c49c053b96e227127227b7564446ec0d8bb806dc23a11e20e8476847423a11d08e84761c41dc41d08f8076847423c41d08e847423a11d8c423a11d08e847ab222376098d90188019780fa96447447720e88e88e88f01f80e88e88e88f50c88f20e88f4ec88e88ed11d11e41e59a41e41e41d6444716e907c073ce907688e88e4e223cab483a3888e8e223b7f2239382dcdc44747111c9c44763111d64ab21bb04c6c80c3816eca547248860380e039564466ec131b202f0011532acf90dd81b202ce00894fcc91dcaf03848e78c48e48e48f29c48e48f76ac86ec0d9017700d1
def a17 := g4 W x6 8 0x14e14f5ec14e14e14e14e363196c0a70a71b2bbab9829c29c29c49d998029eb7849d893893853853853853853853853853853893853d67053913cc3017bbb053913d4337b093b3f0539139ef5dab22237606c61c0a6f0a70a70a716b0a70a7624e24e14e14f2fcedd4fc24e05f5644788dd81b17700f6a70a70a70a70a7614ec29c29c29d09d09c49d09eec88905bb0362ee01b74e29c578a714e29c9392724e29eb58938a714e29c538a714e29c938a718e31c638a744f29c31c93b3b0a744e7ad764416ec0d8bb00d153853ab029c29c29eb5829c29cd8c49c113913893913e1bb22237606c5dc03b69c53b44e49d13dd910dbb0362cc00db9064008c131ddab22237606cb0bc003944e227113889c44ec44e227113889eaf844e8276044e227113a09db113889c44e827413a09c44e827ab22237609919b1880187
def C64 := g4 W x6 8 0x82fb36c27672c9ac7b09d5c82f476c5b09dc17e13c17e13c17e13e13a3b84e6e613e13d8357f563417c17d5b613b58c613e13d0b4c7417bbf6139b954d53ce0d84ed1d84f84e7dd84e37d564446ec131b1970290d8093849c24e26849c24e127093a381270938b81276827413849c24e12743424e127093849c24e127093849ecb824e8276104e89104e127a9641380beac88d11bb04c6c620089a9c29c29c29c29cd814e14e6c614ed9138227a8e227227ab3e4446ec0d8bb8079c9c24e12733024e127093849c24ec24ed04ec24e127093849c24e127aee093849c24ec6049d04ec049c24e827093a09d04e827ab222416ec131b18801db93893897893897893897893a9884e05e84e24f61c84e4e093893893893893a93893a93893a13893a93a93d73093893893897893a93a93db049d49c49d09c49c49c49d49d09c61c61c49d49d09e55861d09da1849d09cf9849d09eac882dd8263630e061f27093849c24e12727024e127b0e093849c24e66049c24ec84e024e127093849c24e127093958127093d6f049c84ec049c84e127213909c84f86ac888dd82636310041127127127127127624e24e24e24f5ac24e24e24ec49d09d09d09eac886dd826362ee021927093849c24e4e049c24e66049c24e12733024e127093b213b093b093849c24e127093849eaf824e127213b0127093849d82109c24e427213909c24e427bb564446ec131b1880231
def W77 := g4 W x6 8 0x49c49db127127127b5612712742742702fab221b7607cd8bb80626712f06712f06706760ce4e0339380cf6dc0ce0ce0ce0ce64e0ce64e0ce0ce0ce0ce0ce0ce0ce64e24e64e64fac067127327327b5e127127127aae06706712706732718745419c61e67861c61c61c19d6f819c89d03849c89c71add590dd8263630e061d9c19d38c19d833812712736033893893bb66067227227c36e4376098d8bb80794cb721bb04c6cc8b38022670ce4bc338670ce19c338670ce19c3386724e49c93dab0670ce49c3398730e61cc38675b60ce89d01893a270c6b721bb0466c5d806869c53b44e49d13db910dbb0362cc00db19c3786f8cf19e33c670df19e33c678ce4bc97c67a4f0be33c67a4f4bec3ccb467b0f61e33c6f8cf13ed1a93d87ab21bb14c6c618068e4e49c47c8784f09c9392724e49e13c2724f49c9392724f49c93d2784f23c93d2724e23c47c8791f21e43c87a0f41eac86e98d8817601aa
def q47 := g4 W x6 8 0x413b413b413a09eed904ed04e827413b682741380bd04e827413a09d04e8274138c4413d590dd8264670d8c400b053b0a7684ec053853853853853a13a138c814f76437608ce1b17700d3847423a11ee9908e607423a11d08e847423a11d80ecc0ecc0e847423a11d08e847ab21bb04c8cd84188014cc1cc1d11d11d11d11d11d11d81d9838307447447447447447bb21bb0466c20bb8080d13917dcb417c17c17917d13d13d13c17c17917917dc3513b620beada0be89e89e8bc8bedda89e8be0bd1da27a2fa27a2fa2fb4ea27a2fb079a6b07b07b0782f5cea2782f41ea27b071ceb075d289c13aac86ec131f3632e057d13889c44ec84e044e227113889c44e26889c44ed8113b113889c44e4e089c44e8e089c44f6dc227213909c44e22707444e227b8e21380bc84e0d084f86ac86ec131f3631004496cc4a0684611886039564376098f9b322f0011913913917913a13817a13913913913913913a13913b6089c89edf909c89c89c8bc89c8bc8bed7889d09c89c89c8bc89c89c8bc8bf5844e44e60e60e60e60e84eb8c44e05e82c44e84e19c60e44f56437608cf9b18702a5
def I59 := g4 W x6 8 0x14e49c538a7786bde24e0be44786dd81b166008d98eec886dd81b2c2ce008f11da23a23df3223b13111d0f911d11c1c4474474474472e223a23a23a23914bd6ab21bb04c6c78bb80a15ef30e24743648e91d2392979d76437606c78b3004e5e3488edd81b1e2ac008511d223a23de7223a488e85c924911c2492485590dd82636041dc033ef19248e84c9247090bb21bb0360419801f24476ec0d810560036
def X65 := g4 W x6 8 0x113889c44e227113b113889c44e227c36113889c44ec44e227413b6227113889d04e827413889d04f564436ec132336310030927127127127127624e24e24e24e84ec093893893a13a13a13893a13dd910dbb0466c5dc046e4e24f84c24e4e09399824e2e093a3824e84ec0bd09c49c49c49c49c49d1c12717049d09c49f05b03b01849c49c49edf849d8c12733049d09d893893893a13817bcb0938b884f7dce3c84ed5c24e84e89c24e84f564436ec131b18702dac49c49c49c49c49c49f07849dc13c13817c88d0dbb04c6c5dc031a9c53b44e49d13cf910dbb0362cc00db4e14e14e14e14e14e14e6c614ec49c053853853913913893913ddab221b7606c5dc042e4e24ec49c49c49c49c49cd824e44ec093893a13913a13893a13dd910dbb04c6c5dc04329c53dff0a714e6c14e29c53927649c938a714e29c538a714e29c938a7bf605ef1c29d13df338b1276a614e89d11aec886dd81b17601a6
def W62 := g4 W x6 8 0x67067067c76067067c6e60ce019c19c0bc0bc0bc0bc43c19c0bc43eed490dd823362ee022d9da2744e19d83a27a721bb0466c59801df386760e0bd8386760ec1ea476ec119b166008ace0cec19c033833833833833a13833a13a13e2f0338338c80ce84e84f7643766c119b1770120a714ec5392744e49d13dd90fdbb0362cc01079c19c19c19c19d833b00ce24e24ec19d09c19d09d09eec88add823362ee01d99c19c19c19d806706706706742706742742736033833a13b03833a13dd90dd82e466c5dc047f07bf6660e244607660e60e60e46038c0ec0e60e60e60e21d76437608cd9617700fe
def u37 := g4 W x6 8 0xce0ce0ce0ce0cec19c19c49d833913833913913e1bb21bb0466c5dc036b3b06706706760ce0ce84ec213a139b019c19c64067427427bb21bb5608cd8bb807fe706722f06706706706706706706706706706706722f06722f067abe067a56067627067627227227227c0e0670672270673073073073070675f606742746e0676274271d62274270e6bb21bb04c8cd8c381424bc97e4f64b64363f63332764e4bd93e2b62712f25f86d80d76cc9d93b27c468467a67266b65ee64ea5c8ccc9ee9837aec86ec119b18601b3cf8dc19c338670ce4bc3386725e19c3386724e4bc9392725e49c93dff0670ce49cc398779e30e49cc38675e60ce0bd178939870d6911dbb0466c5d8076b3833833b06700ce0ce24ec19f23819c89c89f15d90dd823362ee01a3c265d90dd823366859c012f3b06700ce0ce0cec19c19d09db427427360338338338c80ce84e84f764376cc119b177011a
def q14 := g4 W x6 8 0x2f01780bf3d805ec05e005e02f01780bf1f805e02f017e7700bc05e02f17005e02f47005e02f01780bc05e02f017883c05e02f017883ead490dd826466c62007d213b42742766213a13a13971a13a13a13b03a13d290dd826466c5dc036213b684e84e84e84ecc42742742736213b03a13d590dd823446c5dc036209d04ec05e104e827413a09d04e827413e33209d04e82741380bd04e827413a09c9c413a09f37904e82717104e8274138c4413a09c05e827ab21bb3609919b188020693893893893893b1274274272e093893893893e2f093893893b127427427427ab21fb76098d8bb809cc4e227113889c44ed04ec089c44f8ac227113889d889c44e227113a38227113938227413b6227113889d04e827413889d04f564456ec13233631003a504e827413a09d8413a09c05e827413a09f13904e827413a09d04e827413a09d04e8e209d04e82733104e82727104e827603a09d04e827ab21bb05c9919b18801f9ce0ce25e0ce25e0ce25e0ce0ce0cf97c0cf96c0ce0ce0ce0ce0ce64e0ce64e0ce0ce0ce0ce24e24e24f82c0ce0ce24e0ce30e0ce64e44f35c30e30e30e0cebfc0ce44e8ec24e44e1dd76ac86ec119b1870284
def x31 := g4 W x6 8 0x307183924249a6c6073038c1c60f88d59cc60ed8c1e22181d8c1c60e307183c7b0c1c60e2300e181cc0e3071838c1c4faed590dd826365862007124806404631330dd90dd82636585e001d221cc1d21d21e21d21d21d21e21d21d21d21cc1cc1e21cc1f01d21e21d21d21da43c43c43a43a43e43a43a43e43983b30748727121c7488788f88788f487c87487c87487c87487c87307330c1d64ab21bb04c6cb0c38155c5e45fa3da1da0d9fd9ccc4ec4e45ec4f9ad99cc4f98d95d94c45e45f70d58d4bcc4ec4e45eae117ab987d85d77cce313ab8c4e6e313cdb4333d739735f30b313a9b24b3138ef313ae975c20d56437609919b197029fbe09e09c89c89c89c89c8bc89c89e09c89c89c8bc89c8bc8bf45889c89e09c89c89c89db044e44e45e45f5c227227c2682722722722f30730730722730782760e22702f48e2273072278270fe9119bb04c8cd8c38150e70ce4bc338670ce19c338670ce19c3386724e49c93e0f0670ce49c3398730e61cc38676060ce89d21893a270f69f21bb0466c5d8068627113889d909c089c44e227113889c44f97c2276227113889c84ed889c44e227213909c84e227213e1ab21bb04c8cd8c400c3c13b413841380bd04ed04e827413a09f2d904ed04e82733104e827413a09db413a09d04e66209d04e4e209d04e8274138c4413a09d04e827ab21bb5609919b1880203
def W29 := g4 W x6 8 0x19c0ce2e019c0cfaec067033819c0ce067d6e033819c0cec0ce00ce067033819c05e02fc7e413a09d04e067087843c05e10f03380bc21f76ad490dd8263631003f19c19c19c19c19c19c19d833833913913e3b113913913913983983833983913d5a721bb04c6c5dc04df06706706706702f02fc6e704e21e21e0ce05e21f56a476ec131b17700dece067033819c0ce4e019c0cec0ce00ce0672700ce0672700ce067d5e033819c0ce067033819c84e427c66213819c84e427d56033819c8a109c0ce1900ce427213ddab21bb36098d8c40124e70674e033833833b067024e24e6c127644e0ce44e44f82ec86ec131b17700efa70a70a7360538539b189380a7614e24e44e44e24e44f76ac880dd81b17700f0ce067033819c9c033819c9c033819c0ce067033b033b033b033819c0cec049c24f8ac067093849d819c8a109c0ce427033909c84f76ac88add8263631003cf9c0ce067033819c0ce067033819c0cec019c0ce4e019c0ce4e019c0ce66019c0ce067213909f13884e4272138d8067033981c84e067213981c0ce427bb5643760b931b1880225
def o44 := g4 W x6 8 0x19c0ce4e019c0ce4e019c0ce067033819c0ce06760676c0ce00ce067033819c0ce067033849c24e36049c24f97c1276067113819c4a019c44e067113889f0ddab21bb04c6c62008bf38339386667019c19c19c19f6b819c19d938019c19c19c19c19c19c19c19c19c19c19c49f698ccd9e127127127ade06760ce24e0ce44fb2c0cfa6c05ef7ce6c0ced9c0ce44e95c24e44e3fd86ec86ec131b187029ac19c19c19c19c19c49c49c5ac49c49dec73db0338178fb61911dbb04c6c5dc03db3833833833833b06706712760ce44e0ce44e44f86ec86ec129b17700dace19c978670ce19c338670ce19c338670ce49c93927ad60ce19c9386730e61cc39870ced8c19d13a5312744e3cd764376094d8bb00d0ec73447616223a4f0f7223a23a23a23a238f35d90dd82636645dc03474911dbb04c6cc8b38021e7033b033b033b0338033819c0ce067033b033819c84e427cb6213b64272138d8067033914213819c32019c84e427bb564376ac131b18801b7
def d15 := g4 W x6 8 0x50e50e90e90e50e90e50e50eca1ca3ca1d21ca1d81d81ca1c83e03d21e21ca1ca1da1ca1ca1ca1ca3ca1da1d21e23ca1d943b43943b43b03943b43943b43943947943947a43c47a43c47943b43943b43b43b7181ccc607516ac86ec131b2e30e05fd0ce0de8cf0de8cf8cf0cf0de8cf8ce8ce8cee19d19d19d19e19d19d19f19d8d4ecd686782f86786f467c67c2746770ce8ce8cf3ad0cf09e8cf8ce8cf8cf88e8cf8ce8ce8cf8cf84e43d564456ec131b197028986706f467467867467c6746746786786f467467c676119cdc467c6786786f467c67d46cce86782fc27467867467c2773119f19d19d91e19e91d91d19f19d19d19f19d91f91d19f19f09f81eac86ec17263632e052f2f5704bf7784bc4bf7599cdc66736fb6db61b5fb598c9d9c327370c9cc9c4bcc9f53b518c9f31b2bb2984bc4bec1abfa998c9cc9cc9cdcd3ed2e3279ce9c688e7ce73e6d662632753e4c632721620ebb564376098d8cb815b6760ce0ce25e0ce25e0cfb5c0ce0cfadc0ce0ce8e033897833833833897833833897897a7419c4bc19c19c19c49c4bc4bf27849d893893897893897893d7b0338338938338c3cdf0c38c3be30c38e824e8e0c3833b0f033817a5f0938c390355911dbb04c6c61c0cd73819c0ce067606760676067033819c0ce127093e4b049d819f7380ce25044e067113889f15dab21bb04c6c6200593c8e60e12846038265dab21bb04c6cd0bc0043e7033b033b60676067033819ccc033819c0ce067033b033819c84e427c86213b64272138d8067033914213819c32019c84e427bb564376cc131b18801db
def O69 := g4 W x6 8 0x19d833833837833837833837833833837833837833833b06706706f06706f06706f067067067067067227cf622733019c1bc19c89c89c19c19c19c19c89c53c31c53c19c53c19c31c31c19c1bc19c19c1bc31c89ead290dd8263630e05b904e84e84e84f04e84ed09d09e09e09d09d09d09d09f3ba09da13a13c17a13a13a13c17a1399884f05f04f05e84f05e84f05e84f05e84f05e84f05f20e84f04f20f20e84f05f04f04f05f04e84f41f20f41e84f41f56437609911b18702e186706f467467c6786770de119f89919f19d19d19e19d19d19d19f19d19f19d19f19f59b39a19e0bf09d19f19f09f85919f19e19d19d19e79a19e31e31d19f19e31d74467c67467467c67c27236ab21bb36098d8cb8152e706f06706f06706706f0672670672672676e033833b26700ce0ce0ce4ce0ce4ce0ce0ce0ce0ce0ce0ce0ce0de24e66033eaf093833893893833b067067067267227e1e0672270670c70c7067267067067267127227c1564376098d8c38174447688eda23a43a23a238c3a23a23a23a2397111d11d11d11eac86ec131b302ee02052712712782f12733049e0bc49e0bc49d09dc13a13893e13a13e13e13b7049c49c49c49c49f09c49f09c49d09c49f55849c49c49e0bc49d09f09d8127127127427827887127c27427e0e887427c27127427c27127427ab220376098d8c38175688e88ed11f01da23a23c83a23a23a23a2397111d11d11d11eac86ec131b182ee02056716f16716f16716726746f26746f2672674672671676c0b38b78b3933933933a37993a9a64e64e2ce25e85e4ce8ce2ce2ce6ce68fbfc2ce68e8ce29e68e4ce8de2ce4cea8c64e44d7eac86ec131b1970281
def N20 := g4 W x6 8 0x30e88fcec88e88ec61d11d11d11c23d21d11d11d11f65911c23ee3911d11da23a238c3b4471871871871d111d5f861d21d33861c95911c9c4471d061d1c44747111dd1911c9c57e6e22393888e4e223b1888e49d564376098d9918702da847847630e30f08e11ee11e11e11e11e11e4466ec131b322ee018f0ce0de8ced9c10ce8cf8cf0cf0de8cf8ce8ce8cf0ce8ce8ced19d19f19d19f19f61b41a19e0bf09da33e13f19ccdcac8cf8cf0ce8ce8cf3dd0cf09f88e8cf8cf88eba233e33a33a33e33e139235590ddab04c6c65c0a9e4e24e24ea4e24ea4e24e25e24e25e24ea6213c13a13893e13a13e13893893893893893a93893a93893a13893a93893a93893897893897893e13a13e13893a93893a93893a13c138c3893a93a13f2f0c3a13e13893a13e13893a93a1391f559109bb04c6c61c0cb223a23a23b03b307088e88e60e88e88e88e88e88e88e88e6c447ab21bb04c6c70bb8085e9cd3aa754e69c57b2776327a4ec9f13b2734e69cd39a754e69d93b2734e71e939c754fc9c71d93f2734ec9f93d59109bb03630c033d11d11d11d8c38447507447447187447447447447447ab22137606c70bb8075433c37837f1f433837837c33c33b86f10cf0cf0cf0df0cf0df0cf0cf0cf0cfafd9fd0cf0df05fc6d0cf05f05f0cf0cf0cf18e29f0cf0df18f29f0cf18f18f0cf0df0cf0cf0df18f21f56a486ec131b1970283
def Z71 := g4 W x6 8 0x538a714e29c538a724e49c9392781f21c539a714e29c539a714e69c53c8f14e69c9398730e61cc798790f21c8790fab21ba6364c5d806a64e64e24e64e64f5c12712712712f12712f127e9e22712747089c9c827227127127127327127327127127127227127127327327d16127127624f65c44e24e24e24e44f3fc24e64e30e8a8c38c38c3913b17093913a770938c393b559f21bb04c6c61c0c42675701bd1d06f06fea626766e006f26726747499cdc26726706f267267267267673a5ba3b6fb6db4381bee5ac5899d8379339339b9d0dcfc4cf3ec0deface9c4cedcc4ce4ce9bc52c4dd86ac86ec131b197028ecec19c19c19c19c19c1bc19c19c1bc19c19c19c1bc19c19c19c19c49c4d067127127e9e06712706760ce0ce0ce84fcec0ce18e18e0ce18e0ce0de0ce0ce0de24e4cd864466ec131b187024c93893c7049d9138127127363127644e44e44e4bd867c86ec131b17700dc89c44e22764270227113889c44e2e089c44fb4c227113b113889c9c113889c44e227213b6227113889c84e427213889c44e427c356437609929b18801dc89c89c8bc89d09c0bd09c89c89c89c89c89d09c89d89d89f67889c89c89c8bc89ccc427227227227627627ce113b13913917913917913d8721393844ec4e44ec4e44e84e60e60e60e84edbc44e84e9ac44ec4e84e44ec4e84e49d56437609929b1870310c3911c88ec88e088e447223911c88ed861db0c3911c90e447223861c88e447223911c5c223911c88e447c3564376098d991880194
def D83 := g4 W x6 3 0x2b7f67757737723717703767adfd9f7db7bb79b49ab7dcf59f537517767a1ea0e8ce7de75e6ee63eecea9c9fc53c51d564376098d8d300d7d9db00dfd4c0de0de0de0de8e8b38b78b38b38b78b38b38b38b78b7f630b38b7837837897897e8f0b3897897f5b0b38b7d9b0378378b38b38e3d030e38e38e3ae82ceecc38e0dec6c2ce0de9ec38e50d564466ec131b19702bbe71ce3bc738e71ce39c37c678cf19e33c6715e2be338af1ce2be17c671ceb1c738cfebe8ceb1d63c678deb1c9faad190dd31b18601a0
def X : List (List (List (F7 × Nat))) := [[n88, f64, M15, H87, e98, A78, W18, D55, u63, B24, l43, F97, y81, v98, e95, G48],
 [m80, e73, J32, K11, H70, Z30, S46, K24, S30, J92, i58, I14, k76, k42, M68, X27],
 [x83, R25, L60, r87, Y13, K40, g21, r42, u21, k49, z56, a17, C64, W77, q47, I59],
 [X65, W62, u37, q14, x31, W29, o44, d15, O69, N20, Z71, D83]]
def X0 : List (List (List F7)) := E3 X
def P : F7 × Nat → Bool := B3 T X0 b6
set_option maxHeartbeats 0 in
theorem s41 : n88.all P ∧ f64.all P ∧ M15.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem y4 : H87.all P ∧ e98.all P ∧ A78.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem F6 : W18.all P ∧ D55.all P ∧ u63.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem g5 : B24.all P ∧ l43.all P ∧ F97.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem J58 : y81.all P ∧ v98.all P ∧ e95.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem P29 : G48.all P ∧ m80.all P ∧ e73.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem k63 : J32.all P ∧ K11.all P ∧ H70.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem O35 : Z30.all P ∧ S46.all P ∧ K24.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem y45 : S30.all P ∧ J92.all P ∧ i58.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem T34 : I14.all P ∧ k76.all P ∧ k42.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33 : M68.all P ∧ X27.all P ∧ x83.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem n42 : R25.all P ∧ L60.all P ∧ r87.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem e85 : Y13.all P ∧ K40.all P ∧ g21.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem C92 : r42.all P ∧ u21.all P ∧ k49.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem x37 : z56.all P ∧ a17.all P ∧ C64.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem h20 : W77.all P ∧ q47.all P ∧ I59.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem C46 : X65.all P ∧ W62.all P ∧ u37.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem k60 : q14.all P ∧ x31.all P ∧ W29.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem k16 : o44.all P ∧ d15.all P ∧ O69.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem D33 : N20.all P ∧ Z71.all P ∧ D83.all P := by decide +kernel
theorem d2 : X.all (fun F6 => F6.all (fun y4 => y4.all P)) = true := by
 simp only [X, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, s41, y4, F6, g5, J58, P29, k63, O35, y45, T34, s33, n42, e85, C92, x37, h20, C46, k60, k16, D33]
def B1 : Nat := 0x1dac80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem o9 : r7 (mkD T) ((D8 X).map Prod.fst) ((R8 B).filter (fun k => Nat.ble k.2.2 G8)) B1 = true := by decide +kernel
theorem P41 (C : PEqualNP.CircuitLowerBounds.Circuit) (G7 : PEqualNP.MetaComplexity.FanInTwo C)
  (hs : C.size ≤ 11) (b1 : PEqualNP.NotBracket.notCount C ≤ 1)
  (Z8 : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (18408358065174651040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) : False :=
 t38 T B G8 (by decide +kernel) (by decide +kernel) (by decide +kernel) X X0 rfl b6 d2 B1 o9
  C G7 hs b1 Z8
end U
end PEqualNP.Outside.L_meta_139317_aux
theorem PEqualNP.Outside.L_meta_139317 :
  ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
    C.size = 11 ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧
    ∀ x : Fin 6 → Bool,
      C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (18408358065174651040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x) := by
  rintro ⟨C, G7, _, K8, hnot, Z8⟩
  exact PEqualNP.Outside.L_meta_139317_aux.U.P41 C G7 (Nat.le_of_eq K8) hnot Z8
