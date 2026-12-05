import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_139321_aux
namespace y4
def z5 (c u v : Bool) : Bool := cond c (u || v) (u && v)
def q8 : Bool → Nat
 | true => 1
 | false => 0
theorem X5 (c u v : Bool) : z5 c u v = z5 c v u := by
 cases c <;> cases u <;> cases v <;> rfl
theorem g66 {c u I9 v : Bool} (h : z5 c u v ≠ z5 c I9 v) :
  z5 c u v = u ∧ z5 c I9 v = I9 ∧ v = !c := by
 cases c <;> cases u <;> cases I9 <;> cases v <;> simp_all [z5]
theorem F98 {c u v I9 v5 : Bool} (h1 : z5 c u v = true) (h2 : z5 c I9 v5 = false) :
  (u = true ∧ I9 = false) ∨ (v = true ∧ v5 = false) := by
 cases c <;> cases u <;> cases v <;> cases I9 <;> cases v5 <;> simp_all [z5]
theorem K1 {u v : Bool} (h : u ≠ v) : (!u) ≠ (!v) := by
 cases u <;> cases v <;> simp_all
def M6 {W : Type} [DecidableEq W] (k : Bool) (w : W) (X : Finset W) : Finset W := cond k X (X.erase w)
theorem O8 {W : Type} [DecidableEq W] {k : Bool} {w v : W} {X : Finset W} :
  v ∈ M6 k w X ↔ v ∈ X ∧ (v = w → k = true) := by
 cases k
 ·simp only [M6, Bool.cond_false, Finset.mem_erase]
  constructor
  ·rintro ⟨h1, h2⟩
   exact ⟨h2, fun h => absurd h h1⟩
  ·rintro ⟨h1, h2⟩
   exact ⟨fun h => Bool.false_ne_true (h2 h), h1⟩
 ·simp [M6]
theorem z1 {W : Type} [DecidableEq W] (k : Bool) {w : W} {X : Finset W} (h : w ∈ X) :
  (M6 k w X).card + 1 = X.card + q8 k := by
 cases k
 ·simp only [M6, Bool.cond_false, q8, Finset.card_erase_add_one h, Nat.add_zero]
 ·simp only [M6, Bool.cond_true, q8]
theorem Q1 {W : Type} [DecidableEq W] (X : Finset W) (w : W) : X.card ≤ (X.erase w).card + 1 := by
 by_cases h : w ∈ X
 ·exact (Finset.card_erase_add_one h).ge
 ·rw [Finset.erase_eq_of_notMem h]
  omega
section b93
variable {W P : Type} [DecidableEq W] (ev : W → P → Bool) (c6 : P → Bool)
def d4 (S : Finset W) (w : W) (x q : P) : Prop :=
 c6 x ≠ c6 q ∧ ev w x ≠ ev w q ∧ ∀ v ∈ S, v ≠ w → ev v x = ev v q
def b7 (S : Finset W) (w : W) (x : P) : Prop := ∃ q, d4 ev c6 S w x q
def L4 (S : Finset W) (i j : W) : Prop :=
  i ≠ j ∧ ∃ x y, b7 ev c6 S i x ∧ b7 ev c6 S j x ∧ b7 ev c6 S i y ∧ b7 ev c6 S j y ∧
    (ev i x ≠ ev i y ∨ ev j x ≠ ev j y)
def j3 (S : Finset W) (w : W) : Prop :=
 ∃ x y, b7 ev c6 S w x ∧ b7 ev c6 S w y ∧ c6 x = c6 y ∧ ev w x ≠ ev w y
def e8 (S C : Finset W) (β : Bool) : Prop :=
 C ⊆ S ∧ (∀ i ∈ C, ∀ j ∈ C, i ≠ j → L4 ev c6 S i j) ∧ (β = true → ∀ i ∈ C, j3 ev c6 S i)
def Sep (S : Finset W) : Prop := ∀ x q, c6 x ≠ c6 q → ∃ w ∈ S, ev w x ≠ ev w q
def J5 (ok : W → Prop) (S S' : Finset W) : Prop :=
 ∃ a z k, a ∈ S ∧ z ∉ S ∧ ok z ∧ (∀ x, ev z x = !ev a x) ∧ S' = insert z (M6 k a S)
def r8 (ok : W → Prop) (S S' : Finset W) : Prop :=
  ∃ a d g c d9 b6, a ∈ S ∧ d ∈ S ∧ a ≠ d ∧ g ∉ S ∧ ok g ∧ (∀ x, ev g x = z5 c (ev a x) (ev d x)) ∧
    S' = insert g (M6 b6 d (M6 d9 a S))
def Closed (ok : W → Prop) (o8 : W) (Q : Finset W → Nat → Nat → Prop) : Prop :=
  (∀ b t, Q {o8} b t) ∧ (∀ S S' b t, J5 ev ok S S' → Q S' b t → Q S b (t + 1)) ∧
    (∀ S S' b t, r8 ev ok S S' → Q S' b t → Q S (b + 1) t)
def q9 (ok : W → Prop) (o8 : W) (S : Finset W) (b t : Nat) : Prop :=
 ∀ Q, Closed ev ok o8 Q → Q S b t
def A1 (S S' : Finset W) (w w' : W) : Prop :=
  (∀ x, b7 ev c6 S w x → b7 ev c6 S' w' x) ∧
    (∀ x y, b7 ev c6 S w x → b7 ev c6 S w y → ev w x ≠ ev w y → ev w' x ≠ ev w' y)
theorem I8 {S S' : Finset W} {i j i' O7 : W} (h : L4 ev c6 S i j) (hi : A1 ev c6 S S' i i')
  (hj : A1 ev c6 S S' j O7) (g5 : i' ≠ O7) : L4 ev c6 S' i' O7 := by
 obtain ⟨-, x, y, h1, h2, Y0, M5, h5⟩ := h
 refine ⟨g5, x, y, hi.1 x h1, hj.1 x h2, hi.1 y Y0, hj.1 y M5, ?_⟩
 rcases h5 with h5 | h5
 ·exact Or.inl (hi.2 x y h1 Y0 h5)
 ·exact Or.inr (hj.2 x y h2 M5 h5)
theorem G6 {S : Finset W} {i j : W} (h : L4 ev c6 S i j) : L4 ev c6 S j i := by
 obtain ⟨g5, x, y, h1, h2, Y0, M5, h5⟩ := h
 exact ⟨Ne.symm g5, x, y, h2, h1, M5, Y0, h5.symm⟩
theorem n0 {S S' : Finset W} {w w' : W} (h : j3 ev c6 S w) (hw : A1 ev c6 S S' w w') :
  j3 ev c6 S' w' := by
 obtain ⟨x, y, h1, h2, Y0, M5⟩ := h
 exact ⟨x, y, hw.1 x h1, hw.1 y h2, Y0, hw.2 x y h1 h2 M5⟩
theorem g9 {S S' C D : Finset W} {β : Bool} (h : e8 ev c6 S C β) (hD : D ⊆ C)
  (C8 : ∀ w ∈ D, w ∈ S' ∧ A1 ev c6 S S' w w) : e8 ev c6 S' D β := by
 refine ⟨fun w hw => (C8 w hw).1, fun i hi j hj hij => ?_, fun hb i hi => ?_⟩
 ·exact I8 ev c6 (h.2.1 i (hD hi) j (hD hj) hij) (C8 i hi).2 (C8 j hj).2 hij
 ·exact n0 ev c6 (h.2.2 hb i (hD hi)) (C8 i hi).2
theorem X7 {S S' C D : Finset W} {β : Bool} {e g : W} (h : e8 ev c6 S C β) (hD : D ⊆ C)
  (C8 : ∀ w ∈ D, w ∈ S' ∧ A1 ev c6 S S' w w) (he : e ∈ C) (M7 : e ∉ D) (hg : g ∈ S')
  (f7 : g ∉ D) (a9 : A1 ev c6 S S' e g) : e8 ev c6 S' (insert g D) β := by
 refine ⟨?_, ?_, ?_⟩
 ·intro w hw
  rcases Finset.mem_insert.1 hw with h1 | hw
  ·exact h1 ▸ hg
  ·exact (C8 w hw).1
 ·intro i b73 j s60 hij
  rcases Finset.mem_insert.1 b73 with h1 | hi <;> rcases Finset.mem_insert.1 s60 with h2 | hj
  ·exact absurd (h1.trans h2.symm) hij
  ·rw [h1] at hij ⊢
   exact I8 ev c6 (h.2.1 e he j (hD hj) (fun Y0 => M7 (Y0 ▸ hj))) a9 (C8 j hj).2 hij
  ·rw [h2] at hij ⊢
   exact I8 ev c6 (h.2.1 i (hD hi) e he (fun Y0 => M7 (Y0 ▸ hi))) (C8 i hi).2 a9 hij
  ·exact I8 ev c6 (h.2.1 i (hD hi) j (hD hj) hij) (C8 i hi).2 (C8 j hj).2 hij
 ·intro hb i hi
  rcases Finset.mem_insert.1 hi with h1 | hi
  ·subst h1
   exact n0 ev c6 (h.2.2 hb e he) a9
  ·exact n0 ev c6 (h.2.2 hb i (hD hi)) (C8 i hi).2
theorem M99 {S S' : Finset W} {a d g u : W} {c : Bool}
  (hg : ∀ x, ev g x = z5 c (ev a x) (ev d x)) (I7 : ∀ v ∈ S', v ≠ g → v ∈ S)
  (ha : a ∈ S) (hd : d ∈ S) (X9 : u ≠ a) (L65 : u ≠ d) : A1 ev c6 S S' u u := by
 refine ⟨fun x ⟨q, h1, h2, Y0⟩ => ⟨q, h1, h2, fun v hv P4 => ?_⟩, fun x y _ _ h => h⟩
 by_cases Z6 : v = g
 ·subst Z6
  rw [hg, hg, Y0 a ha (Ne.symm X9), Y0 d hd (Ne.symm L65)]
 ·exact Y0 v (I7 v hv Z6) P4
theorem M2 {S S' : Finset W} {a d g : W} {c : Bool}
  (hg : ∀ x, ev g x = z5 c (ev a x) (ev d x)) (hd : d ∈ S) (F8 : d ≠ a)
  (I7 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a) (W9 : Sep ev c6 S') :
  ∀ x q, d4 ev c6 S a x q → d4 ev c6 S' g x q ∧ ev g x = ev a x ∧ ev g q = ev a q ∧ ev d x = !c := by
 intro x q ⟨h1, h2, Y0⟩
 have o3 : ev d x = ev d q := Y0 d hd F8
 have Z0 : ev g x ≠ ev g q := by
  obtain ⟨w, hw, g5⟩ := W9 x q h1
  by_cases E1 : w = g
  ·exact E1 ▸ g5
  ·exact absurd (Y0 w (I7 w hw E1).1 (I7 w hw E1).2) g5
 rw [hg, hg, o3] at Z0
 obtain ⟨e1, e2, d8⟩ := g66 Z0
 refine ⟨⟨h1, ?_, fun v hv Z6 => Y0 v (I7 v hv Z6).1 (I7 v hv Z6).2⟩, ?_, ?_, ?_⟩
 ·rw [hg, hg, o3]; exact Z0
 ·rw [hg, o3]; exact e1
 ·rw [hg]; exact e2
 ·rw [o3]; exact d8
theorem y6 {S S' : Finset W} {a d g : W} {c : Bool}
  (hg : ∀ x, ev g x = z5 c (ev a x) (ev d x)) (hd : d ∈ S) (F8 : d ≠ a)
  (I7 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a) (W9 : Sep ev c6 S') : A1 ev c6 S S' a g := by
 have H := M2 ev c6 hg hd F8 I7 W9
 refine ⟨fun x ⟨q, hq⟩ => ⟨q, (H x q hq).1⟩, fun x y ⟨q, hq⟩ ⟨r, Z4⟩ g5 => ?_⟩
 rw [(H x q hq).2.1, (H y r Z4).2.1]
 exact g5
theorem p72 {S S' : Finset W} {a d g : W} {c : Bool}
  (hg : ∀ x, ev g x = z5 c (ev a x) (ev d x)) (ha : a ∈ S) (hd : d ∈ S) (S8 : a ≠ d)
  (I7 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a ∧ v ≠ d) (W9 : Sep ev c6 S') : ¬ L4 ev c6 S a d := by
 have W1 := M2 ev c6 hg hd (Ne.symm S8) (fun v hv Z6 => ⟨(I7 v hv Z6).1, (I7 v hv Z6).2.1⟩) W9
 have hg' : ∀ x, ev g x = z5 c (ev d x) (ev a x) := fun x => by rw [hg, X5]
 have y1 := M2 ev c6 hg' ha S8 (fun v hv Z6 => ⟨(I7 v hv Z6).1, (I7 v hv Z6).2.2⟩) W9
 rintro ⟨-, x, y, ⟨v9, s1⟩, ⟨A8, s2⟩, ⟨U6, y0⟩, ⟨B94, Q6⟩, h5⟩
 have e1 := (W1 x v9 s1).2.2.2
 have e2 := (y1 x A8 s2).2.2.2
 have d8 := (W1 y U6 y0).2.2.2
 have k9 := (y1 y B94 Q6).2.2.2
 rcases h5 with h5 | h5
 ·exact h5 (e2.trans k9.symm)
 ·exact h5 (e1.trans d8.symm)
theorem n33 {S S' : Finset W} {a z u : W} (Q8 : ∀ x, ev z x = !ev a x)
  (I7 : ∀ v ∈ S', v ≠ z → v ∈ S) (ha : a ∈ S) (X9 : u ≠ a) : A1 ev c6 S S' u u := by
 refine ⟨fun x ⟨q, h1, h2, Y0⟩ => ⟨q, h1, h2, fun v hv P4 => ?_⟩, fun x y _ _ h => h⟩
 by_cases v8 : v = z
 ·subst v8
  rw [Q8, Q8, Y0 a ha (Ne.symm X9)]
 ·exact Y0 v (I7 v hv v8) P4
theorem y45 {S S' : Finset W} {a z : W} (Q8 : ∀ x, ev z x = !ev a x)
  (I7 : ∀ v ∈ S', v ≠ z → v ∈ S ∧ v ≠ a) : A1 ev c6 S S' a z := by
 refine ⟨fun x ⟨q, h1, h2, Y0⟩ => ⟨q, h1, ?_, fun v hv v8 => Y0 v (I7 v hv v8).1 (I7 v hv v8).2⟩,
  fun x y _ _ h => ?_⟩
 ·rw [Q8, Q8]; exact K1 h2
 ·rw [Q8, Q8]; exact K1 h
theorem V84 {S S' C : Finset W} {a d g : W} {c d9 b6 β : Bool}
  (hg : ∀ x, ev g x = z5 c (ev a x) (ev d x)) (ha : a ∈ S) (hd : d ∈ S) (S8 : a ≠ d) (Q3 : g ∉ S)
  (Z2 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ (v = a → d9 = true) ∧ (v = d → b6 = true))
  (F7 : ∀ v ∈ S, v ≠ a → v ≠ d → v ∈ S') (N7 : g ∈ S')
  (W9 : Sep ev c6 S') (hC : e8 ev c6 S C β) :
  ∃ C', e8 ev c6 S' C' β ∧ C.card ≤ C'.card + q8 d9 + q8 b6 := by
 have r4 : (C.erase a).erase d ⊆ C := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
 have f7 : g ∉ (C.erase a).erase d := fun h => Q3 (hC.1 (r4 h))
 have tail : ∀ w ∈ (C.erase a).erase d, w ∈ S' ∧ A1 ev c6 S S' w w := by
  intro w hw
  obtain ⟨C7, hw⟩ := Finset.mem_erase.1 hw
  obtain ⟨w7, hw⟩ := Finset.mem_erase.1 hw
  exact ⟨F7 w (hC.1 hw) w7 C7, M99 ev c6 hg (fun v hv Z6 => (Z2 v hv Z6).1) ha hd w7 C7⟩
 have hg' : ∀ x, ev g x = z5 c (ev d x) (ev a x) := fun x => by rw [hg, X5]
 have J0 := Q1 (C.erase a) d
 have J36 := Q1 C a
 have y2 := Finset.card_insert_of_notMem f7
 have O98 : a ∉ (C.erase a).erase d := fun h => Finset.notMem_erase a C (Finset.mem_of_mem_erase h)
 have i76 : d ∉ (C.erase a).erase d := Finset.notMem_erase d _
 cases d9 <;> cases b6
 ·have k6 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a := fun v hv Z6 =>
   ⟨(Z2 v hv Z6).1, fun h => Bool.false_ne_true ((Z2 v hv Z6).2.1 h)⟩
  have O3 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ d := fun v hv Z6 =>
   ⟨(Z2 v hv Z6).1, fun h => Bool.false_ne_true ((Z2 v hv Z6).2.2 h)⟩
  have Q5 := y6 ev c6 hg hd (Ne.symm S8) k6 W9
  have TD := y6 ev c6 hg' ha S8 O3 W9
  by_cases L5 : a ∈ C
  ·have k5 : d ∉ C := fun k5 => p72 ev c6 hg ha hd S8
    (fun v hv Z6 => ⟨(k6 v hv Z6).1, (k6 v hv Z6).2, (O3 v hv Z6).2⟩) W9 (hC.2.1 a L5 d k5 S8)
   refine ⟨_, X7 ev c6 hC r4 tail L5 O98 N7 f7 Q5, ?_⟩
   rw [Finset.erase_eq_of_notMem (fun h => k5 (Finset.mem_of_mem_erase h))] at y2 ⊢
   simp only [q8]
   omega
  ·by_cases k5 : d ∈ C
   ·refine ⟨_, X7 ev c6 hC r4 tail k5 i76 N7 f7 TD, ?_⟩
    rw [Finset.erase_eq_of_notMem L5] at y2 J0 ⊢
    simp only [q8]
    omega
   ·refine ⟨_, g9 ev c6 hC r4 tail, ?_⟩
    rw [Finset.erase_eq_of_notMem L5, Finset.erase_eq_of_notMem k5]
    simp only [q8]
    omega
 ·have k6 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a := fun v hv Z6 =>
   ⟨(Z2 v hv Z6).1, fun h => Bool.false_ne_true ((Z2 v hv Z6).2.1 h)⟩
  have Q5 := y6 ev c6 hg hd (Ne.symm S8) k6 W9
  by_cases L5 : a ∈ C
  ·refine ⟨_, X7 ev c6 hC r4 tail L5 O98 N7 f7 Q5, ?_⟩
   simp only [q8]
   omega
  ·refine ⟨_, g9 ev c6 hC r4 tail, ?_⟩
   rw [Finset.erase_eq_of_notMem L5] at J0 ⊢
   simp only [q8]
   omega
 ·have O3 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ d := fun v hv Z6 =>
   ⟨(Z2 v hv Z6).1, fun h => Bool.false_ne_true ((Z2 v hv Z6).2.2 h)⟩
  have TD := y6 ev c6 hg' ha S8 O3 W9
  by_cases k5 : d ∈ C
  ·refine ⟨_, X7 ev c6 hC r4 tail k5 i76 N7 f7 TD, ?_⟩
   simp only [q8]
   omega
  ·refine ⟨_, g9 ev c6 hC r4 tail, ?_⟩
   rw [Finset.erase_eq_of_notMem (fun h => k5 (Finset.mem_of_mem_erase h))]
   simp only [q8]
   omega
 ·refine ⟨_, g9 ev c6 hC r4 tail, ?_⟩
  simp only [q8]
  omega
theorem L89 {S S' C : Finset W} {a z : W} {k β : Bool}
  (Q8 : ∀ x, ev z x = !ev a x) (ha : a ∈ S) (g2 : z ∉ S)
  (Z2 : ∀ v ∈ S', v ≠ z → v ∈ S ∧ (v = a → k = true))
  (F7 : ∀ v ∈ S, v ≠ a → v ∈ S') (y81 : z ∈ S') (hC : e8 ev c6 S C β) :
  ∃ C', e8 ev c6 S' C' β ∧ C.card ≤ C'.card + q8 k := by
 have r4 : C.erase a ⊆ C := Finset.erase_subset _ _
 have C48 : z ∉ C.erase a := fun h => g2 (hC.1 (r4 h))
 have tail : ∀ w ∈ C.erase a, w ∈ S' ∧ A1 ev c6 S S' w w := by
  intro w hw
  obtain ⟨w7, hw⟩ := Finset.mem_erase.1 hw
  exact ⟨F7 w (hC.1 hw) w7, n33 ev c6 Q8 (fun v hv v8 => (Z2 v hv v8).1) ha w7⟩
 have J36 := Q1 C a
 have y2 := Finset.card_insert_of_notMem C48
 cases k
 ·have k6 : ∀ v ∈ S', v ≠ z → v ∈ S ∧ v ≠ a := fun v hv v8 =>
   ⟨(Z2 v hv v8).1, fun h => Bool.false_ne_true ((Z2 v hv v8).2 h)⟩
  by_cases L5 : a ∈ C
  ·refine ⟨_, X7 ev c6 hC r4 tail L5 (Finset.notMem_erase a C) y81 C48
    (y45 ev c6 Q8 k6), ?_⟩
   simp only [q8]
   omega
  ·refine ⟨_, g9 ev c6 hC r4 tail, ?_⟩
   rw [Finset.erase_eq_of_notMem L5]
   simp only [q8]
   omega
 ·refine ⟨_, g9 ev c6 hC r4 tail, ?_⟩
  simp only [q8]
  omega
def Bound (S : Finset W) (b : Nat) : Prop :=
 Sep ev c6 S ∧ ∀ C β, e8 ev c6 S C β → S.card + C.card + q8 β ≤ b + 2
theorem r51 (o8 : W) (X6 : ∀ x, ev o8 x = c6 x) (b : Nat) : Bound ev c6 {o8} b := by
 refine ⟨fun x q s7 => ⟨o8, Finset.mem_singleton_self _, by rw [X6, X6]; exact s7⟩, fun C β hC => ?_⟩
 have h1 : C.card ≤ 1 := by
  have := Finset.card_le_card hC.1
  rwa [Finset.card_singleton] at this
 rw [Finset.card_singleton]
 cases β
 ·simp only [q8]
  omega
 ·have L3 : C = ∅ := by
   rw [Finset.eq_empty_iff_forall_notMem]
   intro i hi
   have p52 := Finset.mem_singleton.1 (hC.1 hi)
   obtain ⟨x, y, -, -, i4, g5⟩ := hC.2.2 rfl i hi
   rw [p52, X6, X6] at g5
   exact g5 i4
  subst L3
  simp only [q8, Finset.card_empty]
  omega
theorem d88 (ok : W → Prop) {S S' : Finset W} {b : Nat} (hs : J5 ev ok S S')
    (h : Bound ev c6 S' b) : Bound ev c6 S b := by
  obtain ⟨a, z, k, ha, g2, -, Q8, rfl⟩ := hs
  obtain ⟨W9, E4⟩ := h
  have s97 : z ∉ M6 k a S := fun h => g2 (O8.1 h).1
  have W5 := Finset.card_insert_of_notMem s97
  have x2 := z1 k ha
  refine ⟨fun x q s7 => ?_, fun C β hC => ?_⟩
  · obtain ⟨w, hw, g5⟩ := W9 x q s7
    rcases Finset.mem_insert.1 hw with h1 | hw
    · subst h1
      exact ⟨a, ha, fun h2 => g5 (by rw [Q8, Q8, h2])⟩
    · exact ⟨w, (O8.1 hw).1, g5⟩
  · obtain ⟨C', i8, hle⟩ := L89 ev c6 Q8 ha g2
      (fun v hv v8 => by
        rcases Finset.mem_insert.1 hv with h1 | hv
        · exact absurd h1 v8
        · exact O8.1 hv)
      (fun v hv U8 => Finset.mem_insert_of_mem (O8.2 ⟨hv, fun h => absurd h U8⟩))
      (Finset.mem_insert_self _ _) hC
    have := E4 C' β i8
    omega
theorem J81 (ok : W → Prop) {S S' : Finset W} {b : Nat} (hs : r8 ev ok S S')
    (h : Bound ev c6 S' b) : Bound ev c6 S (b + 1) := by
  obtain ⟨a, d, g, c, d9, b6, ha, hd, S8, Q3, -, hg, rfl⟩ := hs
  obtain ⟨W9, E4⟩ := h
  have hd' : d ∈ M6 d9 a S := O8.2 ⟨hd, fun h => absurd h (Ne.symm S8)⟩
  have V25 : g ∉ M6 b6 d (M6 d9 a S) := fun h => Q3 (O8.1 (O8.1 h).1).1
  have W5 := Finset.card_insert_of_notMem V25
  have x2 := z1 b6 hd'
  have B39 := z1 d9 ha
  refine ⟨fun x q s7 => ?_, fun C β hC => ?_⟩
  · obtain ⟨w, hw, g5⟩ := W9 x q s7
    rcases Finset.mem_insert.1 hw with h1 | hw
    · subst h1
      by_cases e1 : ev a x = ev a q
      · by_cases e2 : ev d x = ev d q
        · exact (g5 (by rw [hg, hg, e1, e2])).elim
        · exact ⟨d, hd, e2⟩
      · exact ⟨a, ha, e1⟩
    · exact ⟨w, (O8.1 (O8.1 hw).1).1, g5⟩
  · obtain ⟨C', i8, hle⟩ := V84 ev c6 hg ha hd S8 Q3
      (fun v hv Z6 => by
        rcases Finset.mem_insert.1 hv with h1 | hv
        · exact absurd h1 Z6
        · have h2 := O8.1 hv
          have Y0 := O8.1 h2.1
          exact ⟨Y0.1, Y0.2, h2.2⟩)
      (fun v hv U8 M98 => Finset.mem_insert_of_mem
        (O8.2 ⟨O8.2 ⟨hv, fun h => absurd h U8⟩, fun h => absurd h M98⟩))
      (Finset.mem_insert_self _ _) W9 hC
    have := E4 C' β i8
    omega
theorem u6 (ok : W → Prop) (o8 : W) (X6 : ∀ x, ev o8 x = c6 x) {S : Finset W} {b t : Nat}
    (h : q9 ev ok o8 S b t) : Bound ev c6 S b :=
  h (fun S b _ => Bound ev c6 S b)
    ⟨fun b _ => r51 ev c6 o8 X6 b, fun _ _ _ _ hs h => d88 ev c6 ok hs h,
      fun _ _ _ _ hs h => J81 ev c6 ok hs h⟩
def J35 (S : Finset W) : Prop := ∀ x q, c6 x = true → c6 q = false → ∃ w ∈ S, ev w x = true ∧ ev w q = false
theorem x81 (ok : W → Prop) (o8 : W) (X6 : ∀ x, ev o8 x = c6 x) {S : Finset W} {b : Nat}
  (h : q9 ev ok o8 S b 0) : J35 ev c6 S := by
 refine h (fun S _ t => t = 0 → J35 ev c6 S) ⟨?_, ?_, ?_⟩ rfl
 ·intro _ _ _ x q hx hq
  exact ⟨o8, Finset.mem_singleton_self _, by rw [X6]; exact hx, by rw [X6]; exact hq⟩
 ·intro _ _ _ t _ _ L3
  exact absurd L3 (Nat.succ_ne_zero t)
 ·intro S S' _ _ hs O1 L3 x q hx hq
  obtain ⟨a, d, g, c, d9, b6, ha, hd, -, -, -, hg, rfl⟩ := hs
  obtain ⟨w, hw, h1, h2⟩ := O1 L3 x q hx hq
  rcases Finset.mem_insert.1 hw with e | hw
  ·rw [e, hg] at h1 h2
   rcases F98 h1 h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
   ·exact ⟨a, ha, e1, e2⟩
   ·exact ⟨d, hd, e1, e2⟩
  ·exact ⟨w, (O8.1 (O8.1 hw).1).1, h1, h2⟩
end b93
end y4
namespace y4
def D5 : Nat := 18446744073709551615
theorem l1 : D5 = 2 ^ 64 - 1 := by decide
theorem J9 (i : Nat) : D5.testBit i = decide (i < 64) := by
 rw [l1]
 exact Nat.testBit_two_pow_sub_one 64 i
def T8 (v r : Nat) : Nat := if v.testBit r then v ^^^ D5 else v
theorem F2 {v r q : Nat} (hq : q < 64) : (T8 v r).testBit q = true ↔ v.testBit q ≠ v.testBit r := by
 unfold T8
 by_cases h : v.testBit r
 ·simp [h, Nat.testBit_xor, J9, hq]
 ·simp [h]
def notM (c : Nat) : Nat := D5 ^^^ (c &&& D5)
theorem v65 (c q : Nat) : (notM c).testBit q = true ↔ q < 64 ∧ c.testBit q = false := by
 unfold notM
 by_cases hq : q < 64
 ·simp [Nat.testBit_xor, Nat.testBit_and, J9, hq]
 ·simp [Nat.testBit_xor, Nat.testBit_and, J9, hq]
def cc (r : Nat) : List Nat → Nat → Nat → Nat
 | [], _, R8 => R8
 | v :: l, f9, R8 => cc r l (f9 ||| T8 v r) (R8 ||| (f9 &&& T8 v r))
theorem y34 (r q : Nat) : ∀ (l : List Nat) (f9 R8 : Nat), R8.testBit q = true → (cc r l f9 R8).testBit q = true
  | [], _, _, h => h
  | v :: l, f9, R8, h => by
    simp only [cc]
    exact y34 r q l _ _ (by simp [Nat.testBit_or, h])
theorem P2 (r q : Nat) : ∀ (l : List Nat) (f9 R8 u : Nat), f9.testBit q = true → u ∈ l →
    (T8 u r).testBit q = true → (cc r l f9 R8).testBit q = true
  | [], _, _, _, _, hu, _ => by simp at hu
  | v :: l, f9, R8, u, h1, hu, h2 => by
    simp only [cc]
    rcases List.mem_cons.1 hu with rfl | hu
    · exact y34 r q l _ _ (by simp [Nat.testBit_or, Nat.testBit_and, h1, h2])
    · exact P2 r q l _ _ u (by simp [Nat.testBit_or, h1]) hu h2
theorem d97 (r q : Nat) : ∀ (l : List Nat) (f9 R8 u v : Nat), u ∈ l → v ∈ l → u ≠ v →
    (T8 u r).testBit q = true → (T8 v r).testBit q = true → (cc r l f9 R8).testBit q = true
  | [], _, _, _, _, hu, _, _, _, _ => by simp at hu
  | w :: l, f9, R8, u, v, hu, hv, w3, h1, h2 => by
    simp only [cc]
    rcases List.mem_cons.1 hu with rfl | hu'
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact absurd rfl w3
      · exact P2 r q l _ _ v (by simp [Nat.testBit_or, h1]) hv' h2
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact P2 r q l _ _ u (by simp [Nat.testBit_or, h2]) hu' h1
      · exact d97 r q l _ _ u v hu' hv' w3 h1 h2
def w4 (S : List Nat) : Nat → Nat → List Nat
 | _, 0 => []
 | r, n + 1 => cc r S 0 0 :: w4 S (r + 1) n
def N3 (T k c r : Nat) : Bool := (T8 T r &&& T8 k r &&& notM c) != 0
def v7 (T k : Nat) : Nat → List Nat → Nat
 | _, [] => 0
 | r, c :: cs => (if N3 T k c r then 2 ^ r else 0) ||| v7 T k (r + 1) cs
theorem Z47 (T k : Nat) (S : List Nat) (p : Nat) : ∀ n r, (v7 T k r (w4 S r n)).testBit p = true →
    r ≤ p ∧ p < r + n ∧ N3 T k (cc p S 0 0) p = true := by
  intro n
  induction n with
  | zero => intro r h; simp [w4, v7] at h
  | succ n I0 =>
    intro r h
    simp only [w4, v7, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · rw [Nat.testBit_two_pow] at h
        have e := of_decide_eq_true h
        subst e
        exact ⟨Nat.le_refl _, by omega, by assumption⟩
      · simp at h
    · obtain ⟨h1, h2, Y0⟩ := I0 (r + 1) h
      exact ⟨by omega, by omega, Y0⟩
def z4 (w : Nat) (x : Fin 64) : Bool := w.testBit x.val
def C2 (T : Nat) (x : Fin 64) : Bool := T.testBit x.val
theorem j9 {T k p : Nat} {S : List Nat} (hk : k ∈ S) (hp : p < 64)
  (h : N3 T k (cc p S 0 0) p = true) : b7 z4 (C2 T) S.toFinset k ⟨p, hp⟩ := by
 unfold N3 at h
 obtain ⟨q, hq⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.1 h)
 simp only [Nat.testBit_and, Bool.and_eq_true] at hq
 obtain ⟨⟨h1, h2⟩, Y0⟩ := hq
 obtain ⟨z8, hc⟩ := (v65 _ _).1 Y0
 refine ⟨⟨q, z8⟩, ?_, ?_, ?_⟩
 ·show T.testBit p ≠ T.testBit q
  exact fun e => ((F2 z8).1 h1) e.symm
 ·show k.testBit p ≠ k.testBit q
  exact fun e => ((F2 z8).1 h2) e.symm
 ·intro v hv D42
  show v.testBit p = v.testBit q
  by_contra g5
  have M5 : (T8 v p).testBit q = true := (F2 z8).2 (fun e => g5 e.symm)
  have h5 := d97 p q S 0 0 k v hk (List.mem_toFinset.1 hv) (Ne.symm D42) h2 M5
  rw [hc] at h5
  exact Bool.false_ne_true h5
def R6 (s w : Nat) : Bool := (s &&& D5 &&& w) != 0 && (s &&& notM w) != 0
theorem y42 {s w : Nat} (h : R6 s w = true) : ∃ x y, x < 64 ∧ y < 64 ∧ s.testBit x = true ∧
  s.testBit y = true ∧ w.testBit x ≠ w.testBit y := by
 simp only [R6, Bool.and_eq_true] at h
 obtain ⟨h1, h2⟩ := h
 obtain ⟨x, hx⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.1 h1)
 obtain ⟨y, hy⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.1 h2)
 simp only [Nat.testBit_and, Bool.and_eq_true, J9, decide_eq_true_eq] at hx hy
 obtain ⟨⟨L66, p4⟩, k52⟩ := hx
 obtain ⟨F31, O30⟩ := hy
 obtain ⟨C92, Y76⟩ := (v65 _ _).1 O30
 exact ⟨x, y, p4, C92, L66, F31, by rw [k52, Y76]; decide⟩
def m9 (T : Nat) (S : List Nat) (k : Nat) : Nat := v7 T k 0 (w4 S 0 64)
theorem Z8 {T k p : Nat} {S : List Nat} (hk : k ∈ S) (h : (m9 T S k).testBit p = true) :
  ∃ hp : p < 64, b7 z4 (C2 T) S.toFinset k ⟨p, hp⟩ := by
 obtain ⟨-, h2, Y0⟩ := Z47 T k S p 64 0 h
 have hp : p < 64 := by omega
 exact ⟨hp, j9 hk hp Y0⟩
def w93 (w s w' s' : Nat) : Bool := R6 (s &&& s') w || R6 (s &&& s') w'
theorem x4 {T : Nat} {S : List Nat} {i j : Nat} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
  (h : w93 i (m9 T S i) j (m9 T S j) = true) : L4 z4 (C2 T) S.toFinset i j := by
 have key : ∀ w, R6 (m9 T S i &&& m9 T S j) w = true → ∃ x y : Fin 64,
   b7 z4 (C2 T) S.toFinset i x ∧ b7 z4 (C2 T) S.toFinset j x ∧
   b7 z4 (C2 T) S.toFinset i y ∧ b7 z4 (C2 T) S.toFinset j y ∧
   w.testBit x.val ≠ w.testBit y.val := by
  intro w hw
  obtain ⟨x, y, hx, hy, y7, I3, g5⟩ := y42 hw
  simp only [Nat.testBit_and, Bool.and_eq_true] at y7 I3
  obtain ⟨_, s1⟩ := Z8 hi y7.1
  obtain ⟨_, s2⟩ := Z8 hj y7.2
  obtain ⟨_, y0⟩ := Z8 hi I3.1
  obtain ⟨_, Q6⟩ := Z8 hj I3.2
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩, s1, s2, y0, Q6, g5⟩
 simp only [w93, Bool.or_eq_true] at h
 rcases h with h | h
 ·obtain ⟨x, y, s1, s2, y0, Q6, g5⟩ := key i h
  exact ⟨hij, x, y, s1, s2, y0, Q6, Or.inl g5⟩
 ·obtain ⟨x, y, s1, s2, y0, Q6, g5⟩ := key j h
  exact ⟨hij, x, y, s1, s2, y0, Q6, Or.inr g5⟩
def H4 : List Nat → Bool
 | [] => true
 | x :: l => l.all (fun y => x != y) && H4 l
theorem t61 : ∀ l : List Nat, H4 l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    simp only [H4, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
    exact List.nodup_cons.2 ⟨fun hx => h.1 x hx rfl, t61 l h.2⟩
end y4
namespace K6
open y4
section O90
variable {W P : Type} [DecidableEq W] (ev : W → P → Bool) (c6 : P → Bool)
def Le (S : Finset W) (p q : P) : Prop := ∀ w ∈ S, ev w p = true → ev w q = true
def S4 (S : Finset W) : Nat → P → Prop
 | 0, _ => True
 | n + 1, r => ∃ p q, S4 S n p ∧ c6 p = true ∧ Le ev S p q ∧ c6 q = false ∧ Le ev S q r
theorem W98 {S : Finset W} {p q r : P} (h1 : Le ev S p q) (h2 : Le ev S q r) : Le ev S p r :=
 fun w hw h => h2 w hw (h1 w hw h)
theorem N94 {S : Finset W} (n : Nat) : ∀ {p r : P}, S4 ev c6 S n p → Le ev S p r → S4 ev c6 S n r := by
  cases n with
  | zero => intro _ _ _ _; exact trivial
  | succ n =>
    intro p r h z71
    obtain ⟨X1, q, h1, h2, Y0, M5, h5⟩ := h
    exact ⟨X1, q, h1, h2, Y0, M5, W98 ev h5 z71⟩
theorem K4 {S : Finset W} : ∀ (n m : Nat) {r : P}, m ≤ n → S4 ev c6 S n r → S4 ev c6 S m r
  | 0, m, r, hm, _ => by
    have : m = 0 := by omega
    subst this; exact trivial
  | n + 1, m, r, hm, h => by
    by_cases e : m = n + 1
    · subst e; exact h
    · obtain ⟨p, q, h1, h2, Y0, M5, h5⟩ := h
      exact K4 n m (by omega) (N94 ev c6 n h1 (W98 ev Y0 h5))
theorem z73 {S S' : Finset W} (i5 : ∀ p q, Le ev S p q → Le ev S' p q) :
    ∀ (n : Nat) {r : P}, S4 ev c6 S n r → S4 ev c6 S' n r
  | 0, _, _ => trivial
  | n + 1, _, h => by
    obtain ⟨p, q, h1, h2, Y0, M5, h5⟩ := h
    exact ⟨p, q, z73 i5 n h1, h2, i5 _ _ Y0, M5, i5 _ _ h5⟩
theorem K2 {S : Finset W} {a z : W} {k : Bool} (Q8 : ∀ x, ev z x = !ev a x) {p q : P}
  (h : Le ev S p q) (e : ev a p = ev a q) : Le ev (insert z (M6 k a S)) p q := by
 intro w hw hp
 rcases Finset.mem_insert.1 hw with h1 | hw
 ·subst h1
  rw [Q8] at hp ⊢
  rw [← e]; exact hp
 ·exact h w (O8.1 hw).1 hp
theorem K7 {S : Finset W} {a z : W} {k : Bool} (Q8 : ∀ x, ev z x = !ev a x) (ha : a ∈ S) :
    ∀ (n : Nat) {r : P}, S4 ev c6 S n r → ev a r = false → S4 ev c6 (insert z (M6 k a S)) n r
  | 0, _, _, _ => trivial
  | n + 1, r, h, Z4 => by
    obtain ⟨p, q, h1, h2, Y0, M5, h5⟩ := h
    have hq : ev a q = false := by
      cases e : ev a q
      · rfl
      · rw [h5 a ha e] at Z4; exact absurd Z4 Bool.noConfusion
    have hp : ev a p = false := by
      cases e : ev a p
      · rfl
      · rw [Y0 a ha e] at hq; exact absurd hq Bool.noConfusion
    exact ⟨p, q, K7 Q8 ha n h1 hp, h2, K2 ev Q8 Y0 (hp.trans hq.symm),
      M5, K2 ev Q8 h5 (hq.trans Z4.symm)⟩
theorem Q21 {S : Finset W} {a z : W} {k : Bool} (Q8 : ∀ x, ev z x = !ev a x) (ha : a ∈ S) :
    ∀ (n : Nat) {r : P}, S4 ev c6 S n r → ev a r = true →
      ∃ i j, n ≤ i + j + 1 ∧ (∃ s, S4 ev c6 (insert z (M6 k a S)) i s) ∧ S4 ev c6 (insert z (M6 k a S)) j r
  | 0, r, _, _ => ⟨0, 0, by omega, ⟨r, trivial⟩, trivial⟩
  | n + 1, r, h, Z4 => by
    obtain ⟨p, q, h1, h2, Y0, M5, h5⟩ := h
    cases e : ev a p
    · exact ⟨n, 0, by omega, ⟨p, K7 ev c6 Q8 ha n h1 e⟩, trivial⟩
    · have eq : ev a q = true := Y0 a ha e
      obtain ⟨i, j, hij, hs, hj⟩ := Q21 Q8 ha n h1 e
      exact ⟨i, j + 1, by omega, hs, ⟨p, q, hj, h2, K2 ev Q8 Y0 (e.trans eq.symm), M5,
        K2 ev Q8 h5 (eq.trans Z4.symm)⟩⟩
theorem v40 {c u v I9 v5 : Bool} (h1 : u = true → I9 = true) (h2 : v = true → v5 = true)
  (h : z5 c u v = true) : z5 c I9 v5 = true := by
 cases c <;> cases u <;> cases v <;> cases I9 <;> cases v5 <;> simp_all [z5]
theorem P93 (ok : W → Prop) (o8 : W) (X6 : ∀ x, ev o8 x = c6 x) {S : Finset W} {b t : Nat}
  (h : q9 ev ok o8 S b t) : ∀ r, ¬ S4 ev c6 S (2 ^ t) r := by
 refine h (fun S _ t => ∀ r, ¬ S4 ev c6 S (2 ^ t) r) ⟨?_, ?_, ?_⟩
 ·intro _ t r hd
  have h1 := K4 ev c6 (2 ^ t) 1 (Nat.one_le_two_pow) hd
  obtain ⟨p, q, -, h2, Y0, M5, -⟩ := h1
  have := Y0 o8 (Finset.mem_singleton_self _) (by rw [X6]; exact h2)
  rw [X6, M5] at this
  exact Bool.noConfusion this
 ·intro S S' _ t hs O1 r hd
  obtain ⟨a, z, k, ha, -, -, Q8, rfl⟩ := hs
  cases e : ev a r
  ·exact O1 r (K4 ev c6 _ _ (by rw [Nat.pow_succ]; omega) (K7 ev c6 Q8 ha _ hd e))
  ·obtain ⟨i, j, hij, ⟨s, hs⟩, hj⟩ := Q21 ev c6 Q8 ha _ hd e
   rw [Nat.pow_succ] at hij
   by_cases hi : 2 ^ t ≤ i
   ·exact O1 s (K4 ev c6 _ _ hi hs)
   ·exact O1 r (K4 ev c6 _ _ (by omega) hj)
 ·intro S S' _ t hs O1 r hd
  obtain ⟨a, d, g, c, d9, b6, ha, hd', -, -, -, hg, rfl⟩ := hs
  refine O1 r (z73 ev c6 ?_ _ hd)
  intro p q hpq w hw hp
  rcases Finset.mem_insert.1 hw with e | hw
  ·subst e
   rw [hg] at hp ⊢
   exact v40 (hpq a ha) (hpq d hd') hp
  ·exact hpq w (O8.1 (O8.1 hw).1).1 hp
end O90
abbrev o1 := Nat × Nat × Nat × Nat × Nat
theorem O4 (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or a b i
theorem i9 (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and a b i
theorem N6 (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor a b i
theorem T7 (a m i : Nat) : (Nat.shiftLeft a m).testBit i = (decide (i ≥ m) && a.testBit (i - m)) :=
 Nat.testBit_shiftLeft a
theorem P12 (a m i : Nat) : (Nat.shiftRight a m).testBit i = a.testBit (m + i) := Nat.testBit_shiftRight a
def N4 (Y m : Nat) : Nat := Nat.lor Y (Nat.shiftLeft Y m)
def r9 (Y m : Nat) : Nat := Nat.lor Y (Nat.shiftRight Y m)
def x5 (s : Nat) : Nat → Nat → Nat
 | 0, X => X
 | k + 1, X => N4 (x5 s k X) (s * 2 ^ k)
def h9 (s : Nat) : Nat → Nat → Nat
 | 0, X => X
 | k + 1, X => r9 (h9 s k X) (s * 2 ^ k)
def a4 (X : Nat) : Nat := N4 (N4 (N4 (N4 (N4 (N4 X 1) 2) 4) 8) 16) 32
def V7 (X : Nat) : Nat := N4 (N4 (N4 (N4 (N4 (N4 X 64) 128) 256) 512) 1024) 2048
def x9 (X : Nat) : Nat := r9 (r9 (r9 (r9 (r9 (r9 X 1) 2) 4) 8) 16) 32
def W84 (X : Nat) : Nat := r9 (r9 (r9 (r9 (r9 (r9 X 64) 128) 256) 512) 1024) 2048
theorem A87 (s X : Nat) (k : Nat) : ∀ i, (x5 s k X).testBit i = true ↔
    ∃ j, j < 2 ^ k ∧ s * j ≤ i ∧ X.testBit (i - s * j) = true := by
  induction k with
  | zero =>
    intro i
    simp only [x5, Nat.pow_zero]
    constructor
    · intro h; exact ⟨0, by omega, by simp, by simpa using h⟩
    · rintro ⟨j, hj, -, h⟩
      have : j = 0 := by omega
      subst this; simpa using h
  | succ k I0 =>
    intro i
    simp only [x5, N4, O4, T7, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, I0]
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    constructor
    · rintro (⟨j, hj, h1, h2⟩ | ⟨L3, j, hj, h1, h2⟩)
      · exact ⟨j, by omega, h1, h2⟩
      · refine ⟨j + 2 ^ k, by omega, ?_, ?_⟩
        · rw [Nat.mul_add]; omega
        · rw [Nat.mul_add, show i - (s * j + s * 2 ^ k) = i - s * 2 ^ k - s * j by omega]; exact h2
    · rintro ⟨j, hj, h1, h2⟩
      by_cases Z5 : j < 2 ^ k
      · exact Or.inl ⟨j, Z5, h1, h2⟩
      · obtain ⟨O7, rfl⟩ : ∃ O7, j = O7 + 2 ^ k := ⟨j - 2 ^ k, by omega⟩
        rw [Nat.mul_add] at h1 h2
        refine Or.inr ⟨by omega, O7, by omega, by omega, ?_⟩
        rw [show i - s * 2 ^ k - s * O7 = i - (s * O7 + s * 2 ^ k) by omega]; exact h2
theorem n34 (s X : Nat) (k : Nat) : ∀ i, (h9 s k X).testBit i = true ↔
    ∃ j, j < 2 ^ k ∧ X.testBit (i + s * j) = true := by
  induction k with
  | zero =>
    intro i
    simp only [h9, Nat.pow_zero]
    constructor
    · intro h; exact ⟨0, by omega, by simpa using h⟩
    · rintro ⟨j, hj, h⟩
      have : j = 0 := by omega
      subst this; simpa using h
  | succ k I0 =>
    intro i
    simp only [h9, r9, O4, P12, Bool.or_eq_true, I0]
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    constructor
    · rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩)
      · exact ⟨j, by omega, h⟩
      · refine ⟨j + 2 ^ k, by omega, ?_⟩
        rw [Nat.mul_add, show i + (s * j + s * 2 ^ k) = s * 2 ^ k + i + s * j by omega]; exact h
    · rintro ⟨j, hj, h⟩
      by_cases Z5 : j < 2 ^ k
      · exact Or.inl ⟨j, Z5, h⟩
      · obtain ⟨O7, rfl⟩ : ∃ O7, j = O7 + 2 ^ k := ⟨j - 2 ^ k, by omega⟩
        refine Or.inr ⟨O7, by omega, ?_⟩
        rw [Nat.mul_add, show i + (s * O7 + s * 2 ^ k) = s * 2 ^ k + i + s * O7 by omega] at h; exact h
theorem u86 (X i : Nat) : (a4 X).testBit i = true ↔ ∃ j, j < 64 ∧ j ≤ i ∧ X.testBit (i - j) = true := by
 have h := A87 1 X 6 i
 simp only [Nat.one_mul] at h
 exact h
theorem j55 (X i : Nat) : (V7 X).testBit i = true ↔
  ∃ j, j < 64 ∧ 64 * j ≤ i ∧ X.testBit (i - 64 * j) = true := A87 64 X 6 i
theorem Z3 (X i : Nat) : (x9 X).testBit i = true ↔ ∃ j, j < 64 ∧ X.testBit (i + j) = true := by
 have h := n34 1 X 6 i
 simp only [Nat.one_mul] at h
 exact h
theorem Z78 (X i : Nat) : (W84 X).testBit i = true ↔ ∃ j, j < 64 ∧ X.testBit (i + 64 * j) = true :=
 n34 64 X 6 i
def m3 (w : Nat) : Nat → Nat → Nat
 | _, 0 => 0
 | x, n + 1 => Nat.lor (cond (w.testBit x) (2 ^ (64 * x)) 0) (m3 w (x + 1) n)
def D6 (w : Nat) : Nat := m3 w 0 64
theorem N29 (w : Nat) : ∀ (n x i : Nat), (m3 w x n).testBit i = true ↔
    ∃ y, x ≤ y ∧ y < x + n ∧ i = 64 * y ∧ w.testBit y = true
  | 0, x, i => by
    constructor
    · intro h; simp [m3] at h
    · rintro ⟨y, h1, h2, -, -⟩; exact absurd h2 (by omega)
  | n + 1, x, i => by
    simp only [m3, O4, Bool.or_eq_true, N29 w n (x + 1) i]
    constructor
    · rintro (h | ⟨y, h1, h2, Y0, M5⟩)
      · cases hw : w.testBit x
        · rw [hw] at h; simp at h
        · rw [hw] at h
          simp only [Bool.cond_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
          exact ⟨x, by omega, by omega, h.symm, hw⟩
      · exact ⟨y, by omega, by omega, Y0, M5⟩
    · rintro ⟨y, h1, h2, Y0, M5⟩
      by_cases e : y = x
      · subst e
        left
        rw [M5]
        simp only [Bool.cond_true, Nat.testBit_two_pow, decide_eq_true_eq]
        exact Y0.symm
      · exact Or.inr ⟨y, by omega, by omega, Y0, M5⟩
theorem p7 (w i : Nat) : (D6 w).testBit i = (decide (i < 4096) && decide (i % 64 = 0) && w.testBit (i / 64)) := by
 apply Bool.eq_iff_iff.2
 rw [D6, N29]
 simp only [Bool.and_eq_true, decide_eq_true_eq]
 constructor
 ·rintro ⟨y, -, h2, rfl, M5⟩
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rwa [show 64 * y / 64 = y by omega]
 ·rintro ⟨⟨h1, h2⟩, Y0⟩
  exact ⟨i / 64, by omega, by omega, by omega, Y0⟩
def f24 (n : Nat) : Nat := Nat.pow 2 n - 1
theorem j88 (n i : Nat) : (f24 n).testBit i = decide (i < n) := Nat.testBit_two_pow_sub_one n i
def P5 : Nat := f24 4096
theorem B5 (i : Nat) : P5.testBit i = decide (i < 4096) := j88 4096 i
def k3 : Nat := P5 / D5
theorem G99 : k3 = D6 D5 := by decide +kernel
theorem R1 (i : Nat) : k3.testBit i = (decide (i < 4096) && decide (i % 64 = 0)) := by
 rw [G99, p7, J9]
 by_cases h : i < 4096
 ·have : i / 64 < 64 := by omega
  simp [h, this]
 ·simp [h]
def Good (e : o1) : Prop :=
  ∀ i, e.2.1.testBit i = (decide (i < 4096) && e.1.testBit (i / 64)) ∧
    e.2.2.1.testBit i = (decide (i < 4096) && e.1.testBit (i % 64)) ∧
    e.2.2.2.1.testBit i = (decide (i < 4096) && decide (i % 64 = 0) && e.1.testBit (i / 64)) ∧
    e.2.2.2.2.testBit i = (decide (i < 4096) && (e.1.testBit (i / 64) != e.1.testBit (i % 64)))
def G5 (w r c s : Nat) : o1 := (w, r, c, s, Nat.xor r c)
def c7 (w s : Nat) : o1 := G5 w (a4 s) (V7 w) s
def mkD (w : Nat) : o1 := c7 w (D6 w)
theorem B3 {w r c s : Nat}
  (Z4 : ∀ i, r.testBit i = (decide (i < 4096) && w.testBit (i / 64)))
  (hc : ∀ i, c.testBit i = (decide (i < 4096) && w.testBit (i % 64)))
  (hs : ∀ i, s.testBit i = (decide (i < 4096) && decide (i % 64 = 0) && w.testBit (i / 64))) :
  Good (G5 w r c s) := by
 intro i
 refine ⟨Z4 i, hc i, hs i, ?_⟩
 show (Nat.xor r c).testBit i = (decide (i < 4096) && (w.testBit (i / 64) != w.testBit (i % 64)))
 rw [N6, Z4, hc]
 cases decide (i < 4096) <;> cases w.testBit (i / 64) <;> cases w.testBit (i % 64) <;> rfl
theorem Z10 {w k : Nat} (hw : w < 2 ^ 64) (hk : 64 ≤ k) : w.testBit k = false :=
 Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) hk))
theorem f0 {w : Nat} (hw : w < 2 ^ 64) : Good (mkD w) := by
 apply B3
 ·intro i
  apply Bool.eq_iff_iff.2
  rw [u86]
  simp only [p7, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  ·rintro ⟨j, hj, n81, ⟨h1, h2⟩, Y0⟩
   have e : (i - j) / 64 = i / 64 := by omega
   rw [e] at Y0
   exact ⟨by omega, Y0⟩
  ·rintro ⟨h1, h2⟩
   refine ⟨i % 64, by omega, by omega, ⟨by omega, by omega⟩, ?_⟩
   rwa [show (i - i % 64) / 64 = i / 64 by omega]
 ·intro i
  apply Bool.eq_iff_iff.2
  rw [j55]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  ·rintro ⟨j, hj, n81, h⟩
   have i5 : i - 64 * j < 64 := by
    by_contra hc
    rw [Z10 hw (by omega)] at h
    exact Bool.noConfusion h
   rw [show i - 64 * j = i % 64 by omega] at h
   exact ⟨by omega, h⟩
  ·rintro ⟨h1, h2⟩
   refine ⟨i / 64, by omega, by omega, ?_⟩
   rwa [show i - 64 * (i / 64) = i % 64 by omega]
 ·exact p7 w
def r3 (a : o1) : o1 := G5 (Nat.xor a.1 D5) (Nat.xor a.2.1 P5) (Nat.xor a.2.2.1 P5) (Nat.xor a.2.2.2.1 k3)
def M4 (c : Bool) (a d : o1) : o1 :=
 cond c (G5 (Nat.lor a.1 d.1) (Nat.lor a.2.1 d.2.1) (Nat.lor a.2.2.1 d.2.2.1) (Nat.lor a.2.2.2.1 d.2.2.2.1))
  (G5 (Nat.land a.1 d.1) (Nat.land a.2.1 d.2.1) (Nat.land a.2.2.1 d.2.2.1) (Nat.land a.2.2.2.1 d.2.2.2.1))
theorem z65 {a : o1} (h : Good a) : Good (r3 a) := by
 apply B3
 ·intro i
  simp only [N6, (h i).1, B5, J9]
  by_cases hi : i < 4096
  ·have : i / 64 < 64 := by omega
   simp [hi, this]
  ·simp [hi]
 ·intro i
  simp only [N6, (h i).2.1, B5, J9]
  by_cases hi : i < 4096
  ·have : i % 64 < 64 := by omega
   simp [hi, this]
  ·simp [hi]
 ·intro i
  simp only [N6, (h i).2.2.1, R1, J9]
  by_cases hi : i < 4096
  ·have : i / 64 < 64 := by omega
   by_cases h2 : i % 64 = 0 <;> simp [hi, this, h2]
  ·simp [hi]
theorem J26 (c : Bool) {a d : o1} (ha : Good a) (hd : Good d) : Good (M4 c a d) := by
 cases c
 ·apply B3
  ·intro i; simp only [i9, (ha i).1, (hd i).1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [i9, (ha i).2.1, (hd i).2.1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [i9, (ha i).2.2.1, (hd i).2.2.1]
   cases decide (i < 4096) <;> cases decide (i % 64 = 0) <;> simp
 ·apply B3
  ·intro i; simp only [O4, (ha i).1, (hd i).1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [O4, (ha i).2.1, (hd i).2.1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [O4, (ha i).2.2.1, (hd i).2.2.1]
   cases decide (i < 4096) <;> cases decide (i % 64 = 0) <;> simp
theorem A4 {e : o1} (h : Good e) (i : Nat) : e.2.2.2.2.testBit i = true ↔
  i < 4096 ∧ e.1.testBit (i / 64) ≠ e.1.testBit (i % 64) := by
 rw [(h i).2.2.2]; simp [bne_iff_ne]
theorem D9 {e : o1} (h : Good e) (i : Nat) : (Nat.land e.2.1 e.2.2.2.2).testBit i = true ↔
  i < 4096 ∧ e.1.testBit (i / 64) = true ∧ e.1.testBit (i % 64) = false := by
 rw [i9, (h i).1, (h i).2.2.2]
 by_cases hi : i < 4096
 ·simp only [hi, decide_true, Bool.true_and, true_and]
  cases e.1.testBit (i / 64) <;> cases e.1.testBit (i % 64) <;> simp
 ·simp [hi]
theorem G18 {e : o1} (h : Good e) (i : Nat) : (Nat.land e.2.2.1 e.2.2.2.2).testBit i = true ↔
  i < 4096 ∧ e.1.testBit (i % 64) = true ∧ e.1.testBit (i / 64) = false := by
 rw [i9, (h i).2.1, (h i).2.2.2]
 by_cases hi : i < 4096
 ·simp only [hi, decide_true, Bool.true_and, true_and]
  cases e.1.testBit (i / 64) <;> cases e.1.testBit (i % 64) <;> simp
 ·simp [hi]
def acc : List o1 → Nat → Nat → Nat × Nat
 | [], f9, R8 => (f9, R8)
 | e :: l, f9, R8 => acc l (Nat.lor f9 e.2.2.2.2) (Nat.lor R8 (Nat.land f9 e.2.2.2.2))
theorem a58 (i : Nat) : ∀ (l : List o1) (f9 R8 : Nat), R8.testBit i = true → (acc l f9 R8).2.testBit i = true
 | [], _, _, h => h
 | _ :: l, _, _, h => a58 i l _ _ (by rw [O4, h]; rfl)
theorem Y6 (i : Nat) : ∀ (l : List o1) (f9 R8 : Nat) (u : o1), f9.testBit i = true → u ∈ l →
    u.2.2.2.2.testBit i = true → (acc l f9 R8).2.testBit i = true
  | [], _, _, _, _, hu, _ => by simp at hu
  | v :: l, f9, R8, u, h1, hu, h2 => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact a58 i l _ _ (by rw [O4, i9, h1, h2]; simp)
    · exact Y6 i l _ _ u (by rw [O4, h1]; rfl) hu h2
theorem K8 (i : Nat) : ∀ (l : List o1) (f9 R8 : Nat) (u v : o1), u ∈ l → v ∈ l → u ≠ v →
    u.2.2.2.2.testBit i = true → v.2.2.2.2.testBit i = true → (acc l f9 R8).2.testBit i = true
  | [], _, _, _, _, hu, _, _, _, _ => by simp at hu
  | w :: l, f9, R8, u, v, hu, hv, w3, h1, h2 => by
    rcases List.mem_cons.1 hu with rfl | hu'
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact absurd rfl w3
      · exact Y6 i l _ _ v (by rw [O4, h1, Bool.or_true]) hv' h2
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact Y6 i l _ _ u (by rw [O4, h2, Bool.or_true]) hu' h1
      · exact K8 i l _ _ u v hu' hv' w3 h1 h2
def nl : List o1 → Nat → Nat
 | [], a => a
 | e :: l, a => nl l (Nat.lor a (Nat.land e.2.1 e.2.2.2.2))
def u7 : List o1 → Nat → Nat
 | [], a => a
 | e :: l, a => u7 l (Nat.lor a (Nat.land e.2.2.1 e.2.2.2.2))
theorem r87 (i : Nat) : ∀ (l : List o1) (a : Nat), a.testBit i = true → (nl l a).testBit i = true
 | [], _, h => h
 | _ :: l, _, h => r87 i l _ (by rw [O4, h]; rfl)
theorem S5 (i : Nat) : ∀ (l : List o1) (a : Nat) (u : o1), u ∈ l →
    (Nat.land u.2.1 u.2.2.2.2).testBit i = true → (nl l a).testBit i = true
  | [], _, _, hu, _ => by simp at hu
  | v :: l, a, u, hu, h => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact r87 i l _ (by rw [O4, h, Bool.or_true])
    · exact S5 i l _ u hu h
theorem C47 (i : Nat) : ∀ (l : List o1) (a : Nat), a.testBit i = true → (u7 l a).testBit i = true
 | [], _, h => h
 | _ :: l, _, h => C47 i l _ (by rw [O4, h]; rfl)
theorem Q28 (i : Nat) : ∀ (l : List o1) (a : Nat) (u : o1), u ∈ l →
    (Nat.land u.2.2.1 u.2.2.2.2).testBit i = true → (u7 l a).testBit i = true
  | [], _, _, hu, _ => by simp at hu
  | v :: l, a, u, hu, h => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact C47 i l _ (by rw [O4, h, Bool.or_true])
    · exact Q28 i l _ u hu h
theorem F45 (i : Nat) (l : List o1) (h : (nl l 0).testBit i = false) (u : o1) (hu : u ∈ l) :
  (Nat.land u.2.1 u.2.2.2.2).testBit i = false := by
 cases e : (Nat.land u.2.1 u.2.2.2.2).testBit i
 ·rfl
 ·rw [S5 i l 0 u hu e] at h; exact absurd h Bool.noConfusion
theorem V47 (i : Nat) (l : List o1) (h : (u7 l 0).testBit i = false) (u : o1) (hu : u ∈ l) :
  (Nat.land u.2.2.1 u.2.2.2.2).testBit i = false := by
 cases e : (Nat.land u.2.2.1 u.2.2.2.2).testBit i
 ·rfl
 ·rw [Q28 i l 0 u hu e] at h; exact absurd h Bool.noConfusion
theorem f1 {a b : Nat} (h : Nat.beq (Nat.land a b) a = false) : ∃ i, a.testBit i = true ∧ b.testBit i = false := by
 obtain ⟨i, hi⟩ := Nat.exists_testBit_ne_of_ne (Nat.ne_of_beq_eq_false h)
 refine ⟨i, ?_⟩
 rw [i9] at hi
 revert hi
 cases a.testBit i <;> cases b.testBit i <;> simp
def d72 (sh y : Nat) : Bool := !(Nat.beq y 0) && !(Nat.beq y sh)
def n5 (sh a : Nat) : Bool := d72 sh (Nat.land sh a)
theorem y5 {sh a : Nat} (h : n5 sh a = true) : ∃ p X1, sh.testBit p = true ∧ sh.testBit X1 = true ∧
  a.testBit p = true ∧ a.testBit X1 = false := by
 simp only [n5, d72, Bool.and_eq_true, Bool.not_eq_true'] at h
 obtain ⟨p, hp⟩ := Nat.exists_testBit_of_ne_zero (Nat.ne_of_beq_eq_false h.1)
 obtain ⟨X1, n7⟩ := Nat.exists_testBit_ne_of_ne (Nat.ne_of_beq_eq_false h.2)
 rw [i9] at hp n7
 refine ⟨p, X1, ?_⟩
 revert hp n7
 cases sh.testBit p <;> cases a.testBit p <;> cases sh.testBit X1 <;> cases a.testBit X1 <;> simp
def l0 (u R8 : Nat) : Nat := Nat.land (x9 (Nat.xor u (Nat.land u R8))) k3
def N9 (TD e : o1) (R8 : Nat) : Nat := l0 (Nat.land TD.2.2.2.2 e.2.2.2.2) R8
def Q4 (sh a b : Nat) : Bool := n5 sh a || n5 sh b
def pr (p X1 : o1 × Nat) : Bool := Q4 (Nat.land p.2 X1.2) p.1.2.2.2.1 X1.1.2.2.2.1
def e5 (TD : o1) (p : o1 × Nat) : Bool :=
 n5 (Nat.land p.2 TD.2.2.2.1) p.1.2.2.2.1 || n5 (Nat.land p.2 (Nat.xor TD.2.2.2.1 k3)) p.1.2.2.2.1
def H7 {α : Type} : List α → Nat → List α
 | [], _ => []
 | w :: l, m => cond (Nat.beq (Nat.land m 1) 1) (w :: H7 l (Nat.shiftRight m 1)) (H7 l (Nat.shiftRight m 1))
theorem M1 {α : Type} : ∀ (l : List α) (m : Nat), (H7 l m).Sublist l
  | [], _ => List.Sublist.slnil
  | w :: l, m => by
    simp only [H7]
    cases Nat.beq (Nat.land m 1) 1
    · exact (M1 l _).cons w
    · exact (M1 l _).cons_cons w
def I2 {α : Type} (f : α → α → Bool) : List α → Bool
 | [] => true
 | p :: l => l.all (f p) && I2 f l
theorem w5 {α : Type} (f : α → α → Bool) : ∀ (L : List α), I2 f L = true → ∀ p ∈ L, ∀ X1 ∈ L, p ≠ X1 →
    f p X1 = true ∨ f X1 p = true
  | [], _, p, hp, _, _, _ => by simp at hp
  | p0 :: l, h, p, hp, X1, n7, g5 => by
    simp only [I2, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases List.mem_cons.1 hp with e1 | hp1 <;> rcases List.mem_cons.1 n7 with e2 | hp2
    · exact (g5 (by rw [e1, e2])).elim
    · rw [e1]; exact Or.inl (h1 X1 hp2)
    · rw [e2]; exact Or.inr (h1 p hp1)
    · exact w5 f l h2 p hp1 X1 hp2 g5
def W28 (TD : o1) (L : List o1) (b : Nat) (β : Bool) (C : List (o1 × Nat)) : Bool :=
 Nat.blt (b + 2) (L.length + C.length + q8 β) && I2 pr C && (!β || C.all (e5 TD))
def H9 (TD : o1) (L : List o1) (b : Nat) (β : Bool) (m : Nat) : Bool :=
 W28 TD L b β ((H7 L m).map (fun e => (e, N9 TD e (acc L 0 0).2)))
def G8 (TD : o1) (f9 : Nat) : Bool := !(Nat.beq (Nat.land TD.2.2.2.2 f9) TD.2.2.2.2)
def R9 (b4 t86 : Nat) : Bool := !(Nat.beq (Nat.land b4 t86) b4)
def L9 (TD : o1) (L : List o1) (t : Nat) : Bool :=
 Nat.beq t 0 && R9 (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0)
def x82 (GE X : Nat) : Nat := Nat.land (x9 (Nat.land GE (V7 X))) k3
def g8 (LE Y : Nat) : Nat := Nat.land (W84 (Nat.land LE (a4 Y))) D5
def S9 (LE GE J2 NT E : Nat) : Nat := g8 LE (Nat.land (x82 GE (Nat.land E J2)) NT)
def x6 (LE GE J2 NT : Nat) : Nat → Nat → Nat
 | 0, E => E
 | n + 1, E => x6 LE GE J2 NT n (S9 LE GE J2 NT E)
def s14 (LE GE J2 NT t : Nat) : Bool := !(Nat.beq (x6 LE GE J2 NT (2 ^ t) D5) 0)
def n4 (TD : o1) (L : List o1) (t : Nat) : Bool :=
 s14 (Nat.xor P5 (nl L 0)) (Nat.xor P5 (u7 L 0)) TD.1 (Nat.xor TD.2.2.2.1 k3) t
def E9 (L : List o1) (b : Nat) : Bool := Nat.blt (b + 1) L.length
section v37
variable {T : Nat} {TD : o1} {L : List o1}
theorem S6 {v : Nat} (h : v ∈ (L.map Prod.fst).toFinset) : ∃ e ∈ L, e.1 = v := by
 rw [List.mem_toFinset, List.mem_map] at h; exact h
theorem j9 (C8 : TD.1 = T) (U0 : Good TD) (hL : ∀ e ∈ L, Good e) {e : o1} (he : e ∈ L) {p : Nat}
  (h : (N9 TD e (acc L 0 0).2).testBit p = true) :
  p < 4096 ∧ p % 64 = 0 ∧ ∀ hp : p / 64 < 64, b7 z4 (C2 T) (L.map Prod.fst).toFinset e.1 ⟨p / 64, hp⟩ := by
 unfold N9 l0 at h
 simp only [i9, R1, Bool.and_eq_true, decide_eq_true_eq] at h
 obtain ⟨h1, hp1, hp2⟩ := h
 refine ⟨hp1, hp2, fun hp => ?_⟩
 obtain ⟨j, hj, L6⟩ := (Z3 _ _).1 h1
 simp only [N6, i9] at L6
 have e1 : (p + j) / 64 = p / 64 := by omega
 have e2 : (p + j) % 64 = j := by omega
 have hu : TD.2.2.2.2.testBit (p + j) = true ∧ e.2.2.2.2.testBit (p + j) = true ∧
   (acc L 0 0).2.testBit (p + j) = false := by
  revert L6
  cases TD.2.2.2.2.testBit (p + j) <;> cases e.2.2.2.2.testBit (p + j) <;>
   cases (acc L 0 0).2.testBit (p + j) <;> simp
 obtain ⟨Q7, z0, N2⟩ := hu
 rw [A4 U0, e1, e2, C8] at Q7
 have D8 := (A4 (hL e he) _).1 z0
 rw [e1, e2] at D8
 refine ⟨⟨j, hj⟩, Q7.2, D8.2, fun v hv b8 => ?_⟩
 obtain ⟨e', V5, rfl⟩ := S6 hv
 show e'.1.testBit (p / 64) = e'.1.testBit j
 by_contra g5
 have Y0 : e'.2.2.2.2.testBit (p + j) = true := by
  rw [A4 (hL e' V5), e1, e2]; exact ⟨Q7.1, g5⟩
 have b1 : e' ≠ e := fun L3 => b8 (by rw [L3])
 rw [K8 (p + j) L 0 0 e' e V5 he b1 Y0 z0] at N2
 exact Bool.noConfusion N2
theorem x4 (C8 : TD.1 = T) (U0 : Good TD) (hL : ∀ e ∈ L, Good e) {e e' : o1} (he : e ∈ L) (V5 : e' ∈ L)
    (g5 : e.1 ≠ e'.1) (h : pr (e, N9 TD e (acc L 0 0).2) (e', N9 TD e' (acc L 0 0).2) = true) :
    L4 z4 (C2 T) (L.map Prod.fst).toFinset e.1 e'.1 := by
  have key : ∀ f : o1, Good f → n5 (Nat.land (N9 TD e (acc L 0 0).2) (N9 TD e' (acc L 0 0).2)) f.2.2.2.1 = true →
      ∃ x y : Fin 64, b7 z4 (C2 T) (L.map Prod.fst).toFinset e.1 x ∧
        b7 z4 (C2 T) (L.map Prod.fst).toFinset e'.1 x ∧
        b7 z4 (C2 T) (L.map Prod.fst).toFinset e.1 y ∧
        b7 z4 (C2 T) (L.map Prod.fst).toFinset e'.1 y ∧ f.1.testBit x.val ≠ f.1.testBit y.val := by
    intro f hf hv
    obtain ⟨p, X1, h1, h2, Y0, M5⟩ := y5 hv
    rw [i9, Bool.and_eq_true] at h1 h2
    obtain ⟨s9, w1, m8⟩ := j9 C8 U0 hL he h1.1
    obtain ⟨-, -, z3⟩ := j9 C8 U0 hL V5 h1.2
    obtain ⟨f9, R8, Z9⟩ := j9 C8 U0 hL he h2.1
    obtain ⟨-, -, x8⟩ := j9 C8 U0 hL V5 h2.2
    have v9 : p / 64 < 64 := by omega
    have A8 : X1 / 64 < 64 := by omega
    rw [(hf p).2.2.1] at Y0
    rw [(hf X1).2.2.1] at M5
    simp only [s9, w1, f9, R8, decide_true, Bool.true_and] at Y0 M5
    refine ⟨⟨p / 64, v9⟩, ⟨X1 / 64, A8⟩, m8 v9, z3 v9, Z9 A8, x8 A8, ?_⟩
    show f.1.testBit (p / 64) ≠ f.1.testBit (X1 / 64)
    rw [Y0, M5]; exact Bool.noConfusion
  unfold pr Q4 at h
  dsimp only at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨x, y, s1, s2, y0, Q6, hd⟩ := key e (hL e he) h
    exact ⟨g5, x, y, s1, s2, y0, Q6, Or.inl hd⟩
  · obtain ⟨x, y, s1, s2, y0, Q6, hd⟩ := key e' (hL e' V5) h
    exact ⟨g5, x, y, s1, s2, y0, Q6, Or.inr hd⟩
theorem G42 (C8 : TD.1 = T) (U0 : Good TD) (hL : ∀ e ∈ L, Good e) {e : o1} (he : e ∈ L)
  (h : e5 TD (e, N9 TD e (acc L 0 0).2) = true) : j3 z4 (C2 T) (L.map Prod.fst).toFinset e.1 := by
 unfold e5 at h
 dsimp only at h
 rw [Bool.or_eq_true] at h
 rcases h with h | h
 ·obtain ⟨p, X1, h1, h2, Y0, M5⟩ := y5 h
  rw [i9, Bool.and_eq_true] at h1 h2
  obtain ⟨s9, w1, m8⟩ := j9 C8 U0 hL he h1.1
  obtain ⟨f9, R8, Z9⟩ := j9 C8 U0 hL he h2.1
  have v9 : p / 64 < 64 := by omega
  have A8 : X1 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [(U0 p).2.2.1] at t1
  rw [(U0 X1).2.2.1] at t2
  rw [(hL e he p).2.2.1] at Y0
  rw [(hL e he X1).2.2.1] at M5
  simp only [s9, w1, f9, R8, decide_true, Bool.true_and, C8] at Y0 M5 t1 t2
  refine ⟨⟨p / 64, v9⟩, ⟨X1 / 64, A8⟩, m8 v9, Z9 A8, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (X1 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (X1 / 64)
   rw [Y0, M5]; exact Bool.noConfusion
 ·obtain ⟨p, X1, h1, h2, Y0, M5⟩ := y5 h
  rw [i9, Bool.and_eq_true] at h1 h2
  obtain ⟨s9, w1, m8⟩ := j9 C8 U0 hL he h1.1
  obtain ⟨f9, R8, Z9⟩ := j9 C8 U0 hL he h2.1
  have v9 : p / 64 < 64 := by omega
  have A8 : X1 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [N6, (U0 p).2.2.1, R1] at t1
  rw [N6, (U0 X1).2.2.1, R1] at t2
  rw [(hL e he p).2.2.1] at Y0
  rw [(hL e he X1).2.2.1] at M5
  simp only [s9, w1, f9, R8, decide_true, Bool.true_and, C8, Bool.xor_true, Bool.not_eq_true'] at Y0 M5 t1 t2
  refine ⟨⟨p / 64, v9⟩, ⟨X1 / 64, A8⟩, m8 v9, Z9 A8, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (X1 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (X1 / 64)
   rw [Y0, M5]; exact Bool.noConfusion
theorem Z7 (ok : Nat → Prop) (t : Nat) (C8 : TD.1 = T) (U0 : Good TD) (hL : ∀ e ∈ L, Good e)
  (J3 : (L.map Prod.fst).Nodup) {b : Nat} {β : Bool} {m : Nat} (h : H9 TD L b β m = true) :
  ¬ q9 z4 ok T (L.map Prod.fst).toFinset b t := by
 intro Z4
 have j7 := u6 z4 (C2 T) ok T (fun _ => rfl) Z4
 unfold H9 W28 at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨⟨l2, c8⟩, s8⟩ := h
 have a6 := M1 L m
 have y9 : ((H7 L m).map Prod.fst).Nodup := J3.sublist (a6.map Prod.fst)
 have V8 : ∀ i ∈ ((H7 L m).map Prod.fst).toFinset, ∃ e ∈ H7 L m, e.1 = i := by
  intro i hi; rw [List.mem_toFinset, List.mem_map] at hi; exact hi
 have E4 : e8 z4 (C2 T) (L.map Prod.fst).toFinset ((H7 L m).map Prod.fst).toFinset β := by
  refine ⟨fun w hw => ?_, ?_, ?_⟩
  ·obtain ⟨e, he, rfl⟩ := V8 w hw
   exact List.mem_toFinset.2 (List.mem_map_of_mem (a6.subset he))
  ·intro i hi j hj hij
   obtain ⟨L0, i3, rfl⟩ := V8 i hi
   obtain ⟨S0, A2, rfl⟩ := V8 j hj
   have g5 : (L0, N9 TD L0 (acc L 0 0).2) ≠ (S0, N9 TD S0 (acc L 0 0).2) :=
    fun L3 => hij (by rw [(Prod.mk.inj L3).1])
   rcases w5 pr _ c8 _ (List.mem_map_of_mem (f := fun e => (e, N9 TD e (acc L 0 0).2)) i3)
    _ (List.mem_map_of_mem (f := fun e => (e, N9 TD e (acc L 0 0).2)) A2) g5 with h1 | h1
   ·exact x4 C8 U0 hL (a6.subset i3) (a6.subset A2) hij h1
   ·exact G6 z4 (C2 T) (x4 C8 U0 hL (a6.subset A2) (a6.subset i3) (Ne.symm hij) h1)
  ·intro hb i hi
   obtain ⟨L0, i3, rfl⟩ := V8 i hi
   rw [hb] at s8
   simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at s8
   exact G42 C8 U0 hL (a6.subset i3)
    (s8 _ (List.mem_map_of_mem (f := fun e => (e, N9 TD e (acc L 0 0).2)) i3))
 have h1 := j7.2 _ β E4
 rw [List.toFinset_card_of_nodup J3, List.toFinset_card_of_nodup y9, List.length_map, List.length_map] at h1
 have h2 : b + 2 < L.length + ((H7 L m).map (fun e => (e, N9 TD e (acc L 0 0).2))).length + q8 β := by
  rw [← Nat.blt_eq]; exact l2
 rw [List.length_map] at h2
 omega
theorem p9 (ok : Nat → Prop) (b t : Nat) (C8 : TD.1 = T) (U0 : Good TD) (hL : ∀ e ∈ L, Good e)
  (h : L9 TD L t = true) : ¬ q9 z4 ok T (L.map Prod.fst).toFinset b t := by
 intro Z4
 unfold L9 R9 at h
 rw [Bool.and_eq_true, Bool.not_eq_true'] at h
 obtain ⟨t5, h⟩ := h
 have v42 : t = 0 := Nat.eq_of_beq_eq_true t5
 subst v42
 have hm := x81 z4 (C2 T) ok T (fun _ => rfl) Z4
 obtain ⟨i, h1, h2⟩ := f1 h
 obtain ⟨g3, J8, A60⟩ := (D9 U0 i).1 h1
 rw [C8] at J8 A60
 obtain ⟨w, hw, l6, y57⟩ := hm ⟨i / 64, by omega⟩ ⟨i % 64, by omega⟩ J8 A60
 obtain ⟨e, he, rfl⟩ := S6 hw
 have Y0 := (D9 (hL e he) i).2 ⟨g3, l6, y57⟩
 rw [S5 i L 0 e he Y0] at h2
 exact Bool.noConfusion h2
theorem x39 (hL : ∀ e ∈ L, Good e) {i x y : Nat} (hi : i < 4096) (hx : i / 64 = x) (hy : i % 64 = y)
  (P9 : x < 64) (l8 : y < 64) (h : (Nat.xor P5 (nl L 0)).testBit i = true) :
  Le z4 (L.map Prod.fst).toFinset ⟨x, P9⟩ ⟨y, l8⟩ := by
 subst hx hy
 rw [N6, B5] at h
 simp only [hi, decide_true, Bool.true_xor, Bool.not_eq_true'] at h
 intro w hw h1
 obtain ⟨e, he, rfl⟩ := S6 hw
 have L3 := F45 i L h e he
 show e.1.testBit (i % 64) = true
 cases e2 : e.1.testBit (i % 64)
 ·rw [(D9 (hL e he) i).2 ⟨hi, h1, e2⟩] at L3; exact absurd L3 Bool.noConfusion
 ·rfl
theorem I96 (hL : ∀ e ∈ L, Good e) {i x y : Nat} (hi : i < 4096) (hx : i / 64 = x) (hy : i % 64 = y)
  (P9 : x < 64) (l8 : y < 64) (h : (Nat.xor P5 (u7 L 0)).testBit i = true) :
  Le z4 (L.map Prod.fst).toFinset ⟨y, l8⟩ ⟨x, P9⟩ := by
 subst hx hy
 rw [N6, B5] at h
 simp only [hi, decide_true, Bool.true_xor, Bool.not_eq_true'] at h
 intro w hw h1
 obtain ⟨e, he, rfl⟩ := S6 hw
 have L3 := V47 i L h e he
 show e.1.testBit (i / 64) = true
 cases e2 : e.1.testBit (i / 64)
 ·rw [(G18 (hL e he) i).2 ⟨hi, h1, e2⟩] at L3; exact absurd L3 Bool.noConfusion
 ·rfl
def Inv (L : List o1) (T E j : Nat) : Prop :=
  (∀ i, 64 ≤ i → E.testBit i = false) ∧
    ∀ r (Z4 : r < 64), E.testBit r = true → S4 z4 (C2 T) (L.map Prod.fst).toFinset j ⟨r, Z4⟩
theorem M18 (C8 : TD.1 = T) (U0 : Good TD) (hL : ∀ e ∈ L, Good e) {E j : Nat} (Z31 : Inv L T E j) :
  Inv L T (S9 (Nat.xor P5 (nl L 0)) (Nat.xor P5 (u7 L 0)) TD.1 (Nat.xor TD.2.2.2.1 k3) E) (j + 1) := by
 refine ⟨fun i hi => ?_, fun r Z4 h => ?_⟩
 ·unfold S9 g8
  rw [i9, J9]
  simp only [show ¬ i < 64 by omega, decide_false, Bool.and_false]
 unfold S9 g8 at h
 rw [i9, Bool.and_eq_true] at h
 obtain ⟨u0, c4, f57⟩ := (Z78 _ _).1 h.1
 rw [i9, Bool.and_eq_true] at f57
 obtain ⟨Z60, Q77⟩ := f57
 have Y88 : r + 64 * u0 < 4096 := by omega
 have e89 := x39 hL Y88 (show (r + 64 * u0) / 64 = u0 by omega) (show (r + 64 * u0) % 64 = r by omega) c4 Z4 Z60
 obtain ⟨O7, K87, g69, N37⟩ := (u86 _ _).1 Q77
 rw [i9, Bool.and_eq_true] at N37
 obtain ⟨A3, m98⟩ := N37
 rw [N6, (U0 _).2.2.1, R1] at m98
 have w51 : decide (r + 64 * u0 - O7 < 4096) = true ∧ decide ((r + 64 * u0 - O7) % 64 = 0) = true ∧
   TD.1.testBit ((r + 64 * u0 - O7) / 64) = false := by
  revert m98
  cases decide (r + 64 * u0 - O7 < 4096) <;> cases decide ((r + 64 * u0 - O7) % 64 = 0) <;>
   cases TD.1.testBit ((r + 64 * u0 - O7) / 64) <;> simp
 obtain ⟨r60, o11, t9⟩ := w51
 have o48 := of_decide_eq_true r60
 have i62 := of_decide_eq_true o11
 have L0 : r + 64 * u0 - O7 = 64 * u0 := by omega
 rw [L0] at A3 t9
 rw [show 64 * u0 / 64 = u0 by omega, C8] at t9
 unfold x82 at A3
 rw [i9, Bool.and_eq_true] at A3
 obtain ⟨Q74, -⟩ := A3
 obtain ⟨p, hp, hP⟩ := (Z3 _ _).1 Q74
 rw [i9, Bool.and_eq_true] at hP
 obtain ⟨I61, L6⟩ := hP
 have D51 : 64 * u0 + p < 4096 := by omega
 have t96 := I96 hL D51 (show (64 * u0 + p) / 64 = u0 by omega) (show (64 * u0 + p) % 64 = p by omega) c4 hp I61
 obtain ⟨k, hk, Y85, u50⟩ := (j55 _ _).1 L6
 rw [i9, Bool.and_eq_true] at u50
 obtain ⟨R0, u9⟩ := u50
 have l2 : 64 * u0 + p - 64 * k < 64 := by
  by_contra hc
  rw [Z31.1 _ (by omega)] at R0
  exact Bool.noConfusion R0
 rw [show 64 * u0 + p - 64 * k = p by omega] at R0 u9
 rw [C8] at u9
 exact ⟨⟨p, hp⟩, ⟨u0, c4⟩, Z31.2 p hp R0, u9, t96, t9, e89⟩
theorem T67 (C8 : TD.1 = T) (U0 : Good TD) (hL : ∀ e ∈ L, Good e) :
    ∀ (n : Nat) {E j : Nat}, Inv L T E j →
      Inv L T (x6 (Nat.xor P5 (nl L 0)) (Nat.xor P5 (u7 L 0)) TD.1 (Nat.xor TD.2.2.2.1 k3) n E) (j + n)
  | 0, _, _, h => h
  | n + 1, E, j, h => by
    have := T67 C8 U0 hL n (M18 C8 U0 hL h)
    rw [show j + 1 + n = j + (n + 1) by omega] at this
    exact this
theorem m73 (ok : Nat → Prop) (b t : Nat) (C8 : TD.1 = T) (U0 : Good TD) (hL : ∀ e ∈ L, Good e)
  (h : n4 TD L t = true) : ¬ q9 z4 ok T (L.map Prod.fst).toFinset b t := by
 intro R5
 have hI : Inv L T D5 0 := ⟨fun i hi => by rw [J9]; exact decide_eq_false (by omega), fun _ _ _ => trivial⟩
 have l9 := T67 C8 U0 hL (2 ^ t) hI
 rw [Nat.zero_add] at l9
 unfold n4 s14 at h
 rw [Bool.not_eq_true'] at h
 obtain ⟨r, J4⟩ := Nat.exists_testBit_of_ne_zero (Nat.ne_of_beq_eq_false h)
 have Z4 : r < 64 := by
  by_contra hc
  rw [l9.1 r (by omega)] at J4
  exact Bool.noConfusion J4
 exact P93 z4 (C2 T) ok T (fun _ => rfl) R5 ⟨r, Z4⟩ (l9.2 r Z4 J4)
theorem U3 (ok : Nat → Prop) (b t : Nat) (J3 : (L.map Prod.fst).Nodup)
    (h : E9 L b = true) : ¬ q9 z4 ok T (L.map Prod.fst).toFinset b t := by
  intro Z4
  have j7 := u6 z4 (C2 T) ok T (fun _ => rfl) Z4
  have E4 : e8 z4 (C2 T) (L.map Prod.fst).toFinset ∅ true :=
    ⟨Finset.empty_subset _, fun i hi => absurd hi (Finset.notMem_empty i),
      fun _ i hi => absurd hi (Finset.notMem_empty i)⟩
  have h1 := j7.2 ∅ true E4
  rw [List.toFinset_card_of_nodup J3, List.length_map, Finset.card_empty] at h1
  unfold E9 at h
  rw [Nat.blt_eq] at h
  simp only [q8] at h1
  omega
end v37
end K6
namespace H5
def m4 : Nat := 2 ^ 64 - 1
theorem W4 (p : Nat) : m4.testBit p = decide (p < 64) := Nat.testBit_two_pow_sub_one 64 p
theorem V3 : m4 < 2 ^ 64 := by unfold m4; omega
theorem O12 (a : Nat) (ha : a < 2 ^ 64) : m4 ^^^ a < 2 ^ 64 := Nat.xor_lt_two_pow V3 ha
theorem r5 (y : Nat) (hy : y < 2 ^ 64) : y &&& m4 = y := by
 unfold m4; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hy]
def bitsOf : List Bool → Nat
 | [] => 0
 | b :: l => cond b 1 0 + 2 * bitsOf l
theorem o82 : ∀ (l : List Bool) (n : Nat), (bitsOf l).testBit n = l.getD n false
  | [], n => by simp [bitsOf]
  | b :: l, 0 => by
      have h : (cond b 1 0 + 2 * bitsOf l) % 2 = cond b 1 0 := by cases b <;> simp only [cond] <;> omega
      simp only [bitsOf, Nat.testBit_zero, h, List.getD_cons_zero]
      cases b <;> rfl
  | b :: l, n + 1 => by
      have h : (cond b 1 0 + 2 * bitsOf l) / 2 = bitsOf l := by cases b <;> simp only [cond] <;> omega
      rw [bitsOf, Nat.testBit_succ, h, List.getD_cons_succ, o82 l n]
theorem O70 : ∀ (l : List Bool), bitsOf l < 2 ^ l.length
  | [] => by simp [bitsOf]
  | b :: l => by
      have := O70 l
      rw [bitsOf, List.length_cons, Nat.pow_succ]
      generalize 2 ^ l.length = m at *
      cases b <;> simp only [cond] <;> omega
theorem getD_eq (l : List Bool) (n : Nat) : l.getD n false = (l[n]?).getD false := by
 rw [List.getD_eq_getElem?_getD]
def b5 (i : Nat) : Nat := ((List.range 64).filter (fun p => p.testBit i)).foldr (fun p acc => acc ||| (1 <<< p)) 0
def p5 : List Nat := (List.range 6).map b5
theorem C44 : ∀ i < 6, b5 i = bitsOf ((List.range 64).map (fun p => p.testBit i)) := by
 decide +kernel
theorem n99 (i : Nat) (hi : i < 6) : b5 i < 2 ^ 64 := by
 rw [C44 i hi]
 have := O70 ((List.range 64).map (fun p => p.testBit i))
 simpa using this
theorem I69 (i : Nat) (hi : i < 6) (p : Nat) (hp : p < 64) : (b5 i).testBit p = p.testBit i := by
 rw [C44 i hi, o82, getD_eq, List.getElem?_map, List.getElem?_range hp]; rfl
theorem o5 : ∀ v ∈ p5, v < 2 ^ 64 := by
 intro v hv
 simp only [p5, List.mem_map, List.mem_range] at hv
 obtain ⟨i, hi, rfl⟩ := hv
 exact n99 i hi
open PEqualNP.CircuitLowerBounds in
def j6 : GateOp → List Nat → Nat
 | GateOp.and, xs => xs.foldr (fun x y => x &&& y) m4
 | GateOp.or, xs => xs.foldr (fun x y => x ||| y) 0
 | GateOp.not, xs => m4 ^^^ xs.headD 0
 | _, _ => 0
open PEqualNP.CircuitLowerBounds in
def C3 (w : List Nat) (g : Gate) : List Nat := w ++ [j6 g.op (g.inputs.map fun i => w.getD i 0)]
open PEqualNP.CircuitLowerBounds in
def w8 (e7 : List Gate) : List Nat := e7.foldl C3 p5
open PEqualNP.CircuitLowerBounds in
def V6 (op : GateOp) : Prop := op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not
def M3 (p : Nat) : List Bool := List.ofFn (fun i : Fin 6 => p.testBit i)
theorem m65 : ∀ p < 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => p.testBit i) = p := by
 simp only [PEqualNP.MetaComplexity.tableIndex, Fin.sum_univ_six]
 decide +kernel
theorem H74 (p : Nat) (hp : p < 64) : ∀ xs : List Nat,
    (xs.foldr (fun x y => x &&& y) m4).testBit p = (xs.map fun v => v.testBit p).all id
  | [] => by simp [W4, hp]
  | x :: xs => by
      rw [List.foldr_cons, Nat.testBit_and, H74 p hp xs]; simp
theorem h75 (p : Nat) : ∀ xs : List Nat,
    (xs.foldr (fun x y => x ||| y) 0).testBit p = (xs.map fun v => v.testBit p).any id
  | [] => by simp
  | x :: xs => by
      rw [List.foldr_cons, Nat.testBit_or, h75 p xs]; simp
open PEqualNP.CircuitLowerBounds in
theorem m99 (op : GateOp) (K0 : V6 op) (xs : List Nat) (p : Nat) (hp : p < 64) :
  (j6 op xs).testBit p = op.eval (xs.map fun v => v.testBit p) := by
 rcases K0 with rfl | rfl | rfl
 ·exact H74 p hp xs
 ·exact h75 p xs
 ·show (m4 ^^^ xs.headD 0).testBit p = !((xs.map fun v => v.testBit p).headD false)
  rw [Nat.testBit_xor, W4, decide_eq_true hp]
  cases xs <;> simp
theorem y12 : ∀ xs : List Nat, xs.foldr (fun x y => x &&& y) m4 < 2 ^ 64
 | [] => V3
 | x :: xs => Nat.and_lt_two_pow x (y12 xs)
theorem Y78 : ∀ xs : List Nat, (∀ v ∈ xs, v < 2 ^ 64) → xs.foldr (fun x y => x ||| y) 0 < 2 ^ 64
 | [], _ => by decide
 | x :: xs, h => Nat.or_lt_two_pow (h x (by simp)) (Y78 xs (fun v hv => h v (by simp [hv])))
open PEqualNP.CircuitLowerBounds in
theorem K5 (op : GateOp) (xs : List Nat) (h : ∀ v ∈ xs, v < 2 ^ 64) : j6 op xs < 2 ^ 64 := by
  cases op with
  | and => exact y12 xs
  | or => exact Y78 xs h
  | not =>
    apply O12
    cases xs with
    | nil => show 0 < 2 ^ 64; decide
    | cons x xs => exact h x (by simp)
  | mod m => show 0 < 2 ^ 64; decide
  | maj => show 0 < 2 ^ 64; decide
theorem w2 (w : List Nat) (p i : Nat) : (w.getD i 0).testBit p = (w.map fun v => v.testBit p).getD i false := by
 rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
 cases w[i]? <;> simp
theorem F4 (w : List Nat) (hw : ∀ v ∈ w, v < 2 ^ 64) (i : Nat) : w.getD i 0 < 2 ^ 64 := by
 rw [List.getD_eq_getElem?_getD]
 cases h : w[i]? with
 | none => show 0 < 2 ^ 64; decide
 | some v => exact hw v (List.mem_of_getElem? h)
open PEqualNP.CircuitLowerBounds in
theorem B0 (p : Nat) (hp : p < 64) : ∀ (e7 : List Gate) (w : List Nat) (w' : List Bool),
    (∀ g ∈ e7, V6 g.op) → w.map (fun v => v.testBit p) = w' → (∀ v ∈ w, v < 2 ^ 64) →
    (e7.foldl C3 w).map (fun v => v.testBit p) =
      e7.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w' ∧
    ∀ v ∈ e7.foldl C3 w, v < 2 ^ 64
  | [], w, w', _, h, i5 => ⟨h, i5⟩
  | g :: e7, w, w', K0, h, i5 => by
      rw [List.foldl_cons, List.foldl_cons]
      apply B0 p hp e7
      · exact fun g' hg' => K0 g' (by simp [hg'])
      · rw [C3, List.map_append, h, List.map_cons, List.map_nil,
          m99 g.op (K0 g (by simp)) _ p hp, List.map_map]
        congr 3
        apply List.map_congr_left
        intro i _
        simp only [Function.comp, w2, h]
      · intro v hv
        rw [C3, List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact i5 v hv
        · apply K5
          intro x hx
          simp only [List.mem_map] at hx
          obtain ⟨i, _, rfl⟩ := hx
          exact F4 w i5 i
theorem N66 (p : Nat) (hp : p < 64) : p5.map (fun v => v.testBit p) = M3 p := by
 simp only [p5, List.map_map, M3]
 have : ∀ i ∈ List.range 6, ((fun v : Nat => v.testBit p) ∘ b5) i = p.testBit i := by
  intro i hi; exact I69 i (List.mem_range.mp hi) p hp
 rw [List.map_congr_left this]
 rfl
theorem L7 (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : ∀ p < 64, x.testBit p = y.testBit p) :
  x = y := by
 apply Nat.eq_of_testBit_eq
 intro p
 rcases Nat.lt_or_ge p 64 with hp | hp
 ·exact h p hp
 ·rw [Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hp)),
   Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hp))]
open PEqualNP.CircuitLowerBounds in
theorem l83 (T s : Nat) (C8 : T < 2 ^ 64)
    (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x => T.testBit (PEqualNP.MetaComplexity.tableIndex x)) s) :
    ∃ (e7 : List Gate) (o : Nat), (∀ g ∈ e7, V6 g.op ∧ g.inputs.length ≤ 2) ∧ e7.length ≤ s ∧
      (w8 e7).getD o 0 = T ∧ ∀ v ∈ w8 e7, v < 2 ^ 64 := by
  obtain ⟨C, P8, i1, Y5⟩ := h
  have K0 : ∀ g ∈ C.gates, V6 g.op := by
    intro g hg
    have := (P8 g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact this
  have l2 := (B0 0 (by decide) C.gates p5 _ K0 rfl o5).2
  refine ⟨C.gates, C.output, fun g hg => ⟨K0 g hg, (P8 g hg).2⟩, i1, ?_, l2⟩
  apply L7 _ _ (F4 _ l2 _) C8
  intro p hp
  have hw := (B0 p hp C.gates p5 (M3 p) K0 (N66 p hp) o5).1
  have he : C.eval (M3 p) = T.testBit (PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => p.testBit i)) :=
    Y5 (fun i : Fin 6 => p.testBit i)
  rw [m65 p hp] at he
  rw [← he, w2]
  show _ = (C.wires (M3 p)).getD C.output false
  unfold Circuit.wires
  rw [← hw]
abbrev D0 := PEqualNP.CircuitLowerBounds.GateOp × List Nat
def k8 (g : D0) : Nat := j6 g.1 g.2
def W7 (L : List D0) : List Nat := L.map k8
def g4 : List Nat → List D0 → Prop
 | _, [] => True
 | A, g :: L => (∀ x ∈ g.2, x ∈ A ∨ x = 0 ∨ x = m4) ∧ g4 (A ++ [k8 g]) L
open PEqualNP.CircuitLowerBounds in
def G9 : List Nat → List Gate → List D0
 | _, [] => []
 | w, g :: e7 => (g.op, g.inputs.map fun i => w.getD i 0) :: G9 (C3 w g) e7
open PEqualNP.CircuitLowerBounds in
theorem U5 : ∀ (e7 : List Gate) (w : List Nat),
    g4 w (G9 w e7) ∧ w ++ W7 (G9 w e7) = e7.foldl C3 w ∧ (G9 w e7).length = e7.length ∧
    ∀ g ∈ G9 w e7, ∃ G7 ∈ e7, g.1 = G7.op ∧ g.2.length = G7.inputs.length
  | [], w => ⟨trivial, by simp [W7, G9], rfl, by simp [G9]⟩
  | g :: e7, w => by
      obtain ⟨h1, h2, Y0, M5⟩ := U5 e7 (C3 w g)
      refine ⟨⟨?_, h1⟩, ?_, by simp [G9, Y0], ?_⟩
      · intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨i, _, rfl⟩ := hx
        rw [List.getD_eq_getElem?_getD]
        cases h : w[i]? with
        | none => exact Or.inr (Or.inl rfl)
        | some v => exact Or.inl (List.mem_of_getElem? h)
      · rw [List.foldl_cons, ← h2, G9, W7, List.map_cons, C3]
        simp [W7, k8]
      · intro g' hg'
        simp only [G9, List.mem_cons] at hg'
        rcases hg' with rfl | hg'
        · exact ⟨g, by simp, rfl, by simp⟩
        · obtain ⟨G7, W2, e1, e2⟩ := M5 g' hg'
          exact ⟨G7, by simp [W2], e1, e2⟩
theorem Z77 (T : Nat) (h8 : T ≠ 0)
    (e7 : List PEqualNP.CircuitLowerBounds.Gate) (o : Nat)
    (hg : ∀ g ∈ e7, V6 g.op ∧ g.inputs.length ≤ 2) (o2 : (w8 e7).getD o 0 = T) :
    ∃ L : List D0, g4 p5 L ∧ L.length = e7.length ∧ (∀ g ∈ L, V6 g.1 ∧ g.2.length ≤ 2) ∧
      T ∈ p5 ++ W7 L := by
  obtain ⟨h1, h2, Y0, M5⟩ := U5 e7 p5
  refine ⟨G9 p5 e7, h1, Y0, ?_, ?_⟩
  · intro g hg'
    obtain ⟨G7, W2, e1, e2⟩ := M5 g hg'
    rw [e1, e2]; exact hg G7 W2
  · rw [h2]
    rw [w8, List.getD_eq_getElem?_getD] at o2
    cases h : (e7.foldl C3 p5)[o]? with
    | none => rw [h] at o2; exact absurd o2.symm h8
    | some v => rw [h] at o2; subst o2; exact List.mem_of_getElem? h
open PEqualNP.CircuitLowerBounds in
def P7 : List Nat → List D0 → Prop
  | _, [] => True
  | A, g :: L => k8 g ∉ A ∧ (k8 g ≠ 0 ∧ k8 g ≠ m4) ∧
      ((∃ x y, (g.1 = GateOp.and ∨ g.1 = GateOp.or) ∧ g.2 = [x, y] ∧ x ∈ A ∧ y ∈ A ∧ x ≠ y ∧ x ≠ m4 ^^^ y) ∨
       (∃ x, g.1 = GateOp.not ∧ g.2 = [x] ∧ x ∈ A)) ∧
      (L = [] ∨ ∃ g' ∈ L, k8 g ∈ g'.2) ∧ P7 (A ++ [k8 g]) L
def E0 (C : List Nat) (u : Nat) : Prop := u ∈ C ∨ u = 0 ∨ u = m4
open PEqualNP.CircuitLowerBounds in
def X4 : D0 → D0
 | (GateOp.not, xs) => (GateOp.not, [xs.headD 0])
 | g => g
def l4 (C : List Nat) (u : Nat) : Bool := decide (u ∈ C) || u == 0 || u == m4
def t3 (T u : Nat) (R : List D0) : Bool := (R.isEmpty && u == T) || R.any (fun g' => decide (u ∈ g'.2))
def t7 (T : Nat) : List Nat → List D0 → List D0
  | _, [] => []
  | C, g :: L =>
    if l4 C (k8 g) then t7 T C L
    else if t3 T (k8 g) (t7 T (C ++ [k8 g]) L) then X4 g :: t7 T (C ++ [k8 g]) L
    else t7 T (C ++ [k8 g]) L
theorem k1 (T : Nat) (C : List Nat) (g : D0) (L : List D0) : t7 T C (g :: L) =
  if l4 C (k8 g) then t7 T C L
  else if t3 T (k8 g) (t7 T (C ++ [k8 g]) L) then X4 g :: t7 T (C ++ [k8 g]) L
  else t7 T (C ++ [k8 g]) L := rfl
theorem V0 (C : List Nat) (u : Nat) : l4 C u = true ↔ E0 C u := by
 simp [l4, E0, or_assoc]
theorem p3 (T u : Nat) (R : List D0) : t3 T u R = true ↔ (R = [] ∧ u = T) ∨ ∃ g' ∈ R, u ∈ g'.2 := by
 simp [t3, List.any_eq_true]
open PEqualNP.CircuitLowerBounds in
theorem R2 (g : D0) : k8 (X4 g) = k8 g := by
 obtain ⟨o, l⟩ := g
 cases o <;> rfl
theorem l7 (T : Nat) : ∀ (L : List D0) (C : List Nat), (t7 T C L).length ≤ L.length
  | [], _ => by simp [t7]
  | g :: L, C => by
      rw [k1]
      have h1 := l7 T L C
      have h2 := l7 T L (C ++ [k8 g])
      split
      · simp; omega
      · split
        · simp; omega
        · simp; omega
theorem O6 (T : Nat) : ∀ (L : List D0) (C : List Nat), t7 T C L ≠ [] →
    (W7 (t7 T C L)).getLast? = some T
  | [], _, h => absurd rfl h
  | g :: L, C, h => by
      rw [k1] at h ⊢
      split
      · rw [if_pos (by assumption)] at h; exact O6 T L C h
      · rw [if_neg (by assumption)] at h
        split
        · rename_i hk
          rw [p3] at hk
          cases R5 : t7 T (C ++ [k8 g]) L with
          | nil =>
            rw [R5] at hk
            rcases hk with ⟨_, hu⟩ | ⟨g', hg', _⟩
            · simp [W7, R2, hu]
            · simp at hg'
          | cons t28 R =>
            have := O6 T L (C ++ [k8 g]) (by rw [R5]; simp)
            rw [R5] at this
            simpa [W7, List.getLast?_cons_cons] using this
        · rw [if_neg (by assumption)] at h; exact O6 T L _ h
theorem L78 {C : List Nat} {x : Nat} (u : Nat) (h : E0 C x) : E0 (C ++ [u]) x := by
 rcases h with h | h | h
 ·exact Or.inl (List.mem_append_left _ h)
 ·exact Or.inr (Or.inl h)
 ·exact Or.inr (Or.inr h)
theorem c5 {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) {x : Nat} (h : E0 C x) : x < 2 ^ 64 := by
 rcases h with h | rfl | rfl
 ·exact hC x h
 ·exact Nat.two_pow_pos 64
 ·exact V3
theorem U9 (T : Nat) (Y7 : T ≠ 0) (C9 : T ≠ m4) : ∀ (L : List D0) (C D : List Nat), g4 D L →
    (∀ x ∈ D, E0 C x) → T ∈ D ++ W7 L → t7 T C L = [] → T ∈ C
  | [], C, D, _, hD, C8, _ => by
      simp [W7] at C8
      rcases hD T C8 with h | h | h
      · exact h
      · exact absurd h Y7
      · exact absurd h C9
  | g :: L, C, D, ⟨_, hw⟩, hD, C8, h => by
      have q85 : T ∈ (D ++ [k8 g]) ++ W7 L := by simpa [W7] using C8
      rw [k1] at h
      split at h
      · rename_i hd
        rw [V0] at hd
        apply U9 T Y7 C9 L C _ hw _ q85 h
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hD x hx
        · rw [List.mem_singleton] at hx; subst hx; exact hd
      · split at h
        · cases h
        · rename_i hk
          have hC := U9 T Y7 C9 L (C ++ [k8 g]) _ hw (fun x hx => by
            rcases List.mem_append.mp hx with hx | hx
            · exact L78 _ (hD x hx)
            · rw [List.mem_singleton] at hx; subst hx; exact Or.inl (List.mem_append_right _ (by simp))) q85 h
          rcases List.mem_append.mp hC with hC | hC
          · exact hC
          · rw [List.mem_singleton] at hC
            exact absurd ((p3 _ _ _).mpr (Or.inl ⟨h, hC.symm⟩)) hk
theorem w0 (y : Nat) (hy : y < 2 ^ 64) (p : Nat) (hp : 64 ≤ p) : y.testBit p = false :=
 Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hp))
theorem t44 (y : Nat) (hy : y < 2 ^ 64) : m4 &&& y = y := by
 rw [Nat.and_comm]; exact r5 y hy
theorem S40 (y : Nat) (hy : y < 2 ^ 64) : m4 ||| y = m4 := by
 apply Nat.eq_of_testBit_eq; intro p
 rw [Nat.testBit_or, W4]
 rcases Nat.lt_or_ge p 64 with h | h
 ·simp [h]
 ·simp [Nat.not_lt.mpr h, w0 y hy p h]
theorem K33 (y : Nat) (hy : y < 2 ^ 64) : (m4 ^^^ y) &&& y = 0 := by
 apply Nat.eq_of_testBit_eq; intro p
 rw [Nat.testBit_and, Nat.testBit_xor, W4, Nat.zero_testBit]
 rcases Nat.lt_or_ge p 64 with h | h
 ·cases y.testBit p <;> simp [h]
 ·simp [Nat.not_lt.mpr h, w0 y hy p h]
theorem T26 (y : Nat) (hy : y < 2 ^ 64) : (m4 ^^^ y) ||| y = m4 := by
 apply Nat.eq_of_testBit_eq; intro p
 rw [Nat.testBit_or, Nat.testBit_xor, W4]
 rcases Nat.lt_or_ge p 64 with h | h
 ·cases y.testBit p <;> simp [h]
 ·simp [Nat.not_lt.mpr h, w0 y hy p h]
theorem R36 {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) (x y : Nat) (hx : E0 C x) (hy : E0 C y)
  (hu : ¬ E0 C (x &&& y)) : x ∈ C ∧ y ∈ C ∧ x ≠ y ∧ x ≠ m4 ^^^ y := by
 have G3 := c5 hC hx
 have H8 := c5 hC hy
 refine ⟨?_, ?_, ?_, ?_⟩
 ·rcases hx with h | rfl | rfl
  ·exact h
  ·exact absurd (Or.inr (Or.inl (Nat.zero_and y))) hu
  ·exact absurd (by rw [t44 y H8]; exact hy) hu
 ·rcases hy with h | rfl | rfl
  ·exact h
  ·exact absurd (Or.inr (Or.inl (Nat.and_zero x))) hu
  ·exact absurd (by rw [r5 x G3]; exact hx) hu
 ·rintro rfl; exact hu (by rw [Nat.and_self]; exact hx)
 ·intro e; subst e; exact hu (Or.inr (Or.inl (K33 y H8)))
theorem q63 {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) (x y : Nat) (hx : E0 C x) (hy : E0 C y)
  (hu : ¬ E0 C (x ||| y)) : x ∈ C ∧ y ∈ C ∧ x ≠ y ∧ x ≠ m4 ^^^ y := by
 have G3 := c5 hC hx
 have H8 := c5 hC hy
 refine ⟨?_, ?_, ?_, ?_⟩
 ·rcases hx with h | rfl | rfl
  ·exact h
  ·exact absurd (by rw [Nat.zero_or]; exact hy) hu
  ·exact absurd (Or.inr (Or.inr (S40 y H8))) hu
 ·rcases hy with h | rfl | rfl
  ·exact h
  ·exact absurd (by rw [Nat.or_zero]; exact hx) hu
  ·exact absurd (Or.inr (Or.inr (by rw [Nat.or_comm]; exact S40 x G3))) hu
 ·rintro rfl; exact hu (by rw [Nat.or_self]; exact hx)
 ·intro e; subst e; exact hu (Or.inr (Or.inr (T26 y H8)))
theorem G89 {C : List Nat} (x : Nat) (hx : E0 C x) (hu : ¬ E0 C (m4 ^^^ x)) : x ∈ C := by
 rcases hx with h | rfl | rfl
 ·exact h
 ·exact absurd (Or.inr (Or.inr (Nat.xor_zero m4))) hu
 ·exact absurd (Or.inr (Or.inl (Nat.xor_self m4))) hu
open PEqualNP.CircuitLowerBounds in
theorem shape {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) (g : D0) (K0 : V6 g.1) (i5 : g.2.length ≤ 2)
    (F7 : ∀ x ∈ g.2, E0 C x) (hu : ¬ E0 C (k8 g)) :
    (∃ x y, ((X4 g).1 = GateOp.and ∨ (X4 g).1 = GateOp.or) ∧ (X4 g).2 = [x, y] ∧ x ∈ C ∧ y ∈ C ∧
      x ≠ y ∧ x ≠ m4 ^^^ y) ∨ (∃ x, (X4 g).1 = GateOp.not ∧ (X4 g).2 = [x] ∧ x ∈ C) := by
  obtain ⟨o, l⟩ := g
  simp only at K0 i5 F7
  rcases K0 with rfl | rfl | rfl
  · rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
    · exact absurd (Or.inr (Or.inr rfl)) hu
    · exfalso; apply hu
      show E0 C (x &&& m4)
      rw [r5 x (c5 hC (F7 x (by simp)))]; exact F7 x (by simp)
    · left
      have e : k8 (GateOp.and, [x, y]) = x &&& y := by
        show x &&& (y &&& m4) = x &&& y
        rw [r5 y (c5 hC (F7 y (by simp)))]
      rw [e] at hu
      exact ⟨x, y, Or.inl rfl, rfl, R36 hC x y (F7 x (by simp)) (F7 y (by simp)) hu⟩
    · simp at i5
  · rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
    · exact absurd (Or.inr (Or.inl rfl)) hu
    · exfalso; apply hu
      show E0 C (x ||| 0)
      rw [Nat.or_zero]; exact F7 x (by simp)
    · left
      have e : k8 (GateOp.or, [x, y]) = x ||| y := by
        show x ||| (y ||| 0) = x ||| y
        rw [Nat.or_zero]
      rw [e] at hu
      exact ⟨x, y, Or.inr rfl, rfl, q63 hC x y (F7 x (by simp)) (F7 y (by simp)) hu⟩
    · simp at i5
  · right
    refine ⟨l.headD 0, rfl, rfl, G89 _ ?_ hu⟩
    cases l with
    | nil => exact Or.inr (Or.inl rfl)
    | cons x l => exact F7 x (by simp)
theorem y8 (T : Nat) : ∀ (L : List D0) (C D B : List Nat), g4 D L → (∀ x ∈ D, E0 C x) →
    (∀ g ∈ L, V6 g.1 ∧ g.2.length ≤ 2) → (∀ v ∈ C, v < 2 ^ 64) → (∀ x ∈ B, x ∈ C) →
    (∀ x ∈ C, (∃ g ∈ t7 T C L, x ∈ g.2) → x ∈ B) → P7 B (t7 T C L)
  | [], _, _, _, _, _, _, _, _, _ => trivial
  | g :: L, C, D, B, ⟨l6, hw⟩, hD, hg, hC, j4, j7 => by
      have F7 : ∀ x ∈ g.2, E0 C x := by
        intro x hx
        rcases l6 x hx with h | h | h
        · exact hD x h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have I4 : ∀ g' ∈ L, V6 g'.1 ∧ g'.2.length ≤ 2 := fun g' hg' => hg g' (by simp [hg'])
      rw [k1] at j7 ⊢
      split
      · rename_i hd
        rw [if_pos hd] at j7
        rw [V0] at hd
        apply y8 T L C _ B hw _ I4 hC j4 j7
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hD x hx
        · rw [List.mem_singleton] at hx; subst hx; exact hd
      · rename_i hd
        rw [if_neg hd] at j7
        have e6 : ¬ E0 C (k8 g) := fun h => hd ((V0 _ _).mpr h)
        have T77 : ∀ x ∈ D ++ [k8 g], E0 (C ++ [k8 g]) x := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact L78 _ (hD x hx)
          · rw [List.mem_singleton] at hx; subst hx; exact Or.inl (List.mem_append_right _ (by simp))
        have i8 : ∀ v ∈ C ++ [k8 g], v < 2 ^ 64 := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact hC v hv
          · rw [List.mem_singleton] at hv; subst hv
            exact K5 _ _ (fun x hx => c5 hC (F7 x hx))
        split
        · rename_i hk
          rw [if_pos hk] at j7
          rw [p3] at hk
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [R2]; exact fun h => e6 (Or.inl (j4 _ h))
          · rw [R2]; exact ⟨fun h => e6 (Or.inr (Or.inl h)), fun h => e6 (Or.inr (Or.inr h))⟩
          · have U7 : ∀ x ∈ (X4 g).2, x ∈ C → x ∈ B := fun x hx v14 =>
              j7 x v14 ⟨X4 g, List.mem_cons_self .., hx⟩
            rcases shape hC g (hg g (by simp)).1 (hg g (by simp)).2 F7 e6 with
              ⟨x, y, K0, h2, hx, hy, i4, hc⟩ | ⟨x, K0, h2, hx⟩
            · exact Or.inl ⟨x, y, K0, h2, U7 x (by simp [h2]) hx, U7 y (by simp [h2]) hy, i4, hc⟩
            · exact Or.inr ⟨x, K0, h2, U7 x (by simp [h2]) hx⟩
          · rw [R2]
            rcases hk with ⟨h, _⟩ | h
            · exact Or.inl h
            · exact Or.inr h
          · rw [R2]
            apply y8 T L (C ++ [k8 g]) _ (B ++ [k8 g]) hw T77 I4 i8
            · intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact List.mem_append_left _ (j4 x hx)
              · exact List.mem_append_right _ hx
            · intro x hx Z4
              rcases List.mem_append.mp hx with hx | hx
              · obtain ⟨g', hg', D78⟩ := Z4
                exact List.mem_append_left _ (j7 x hx ⟨g', List.mem_cons_of_mem _ hg', D78⟩)
              · exact List.mem_append_right _ hx
        · rename_i hk
          rw [if_neg hk] at j7
          apply y8 T L (C ++ [k8 g]) _ B hw T77 I4 i8
          · intro x hx; exact List.mem_append_left _ (j4 x hx)
          · intro x hx Z4
            rcases List.mem_append.mp hx with hx | hx
            · exact j7 x hx Z4
            · rw [List.mem_singleton] at hx; subst hx
              exact absurd ((p3 _ _ _).mpr (Or.inr Z4)) hk
theorem normalize (T : Nat) (h8 : T ≠ 0 ∧ T ≠ 2 ^ 64 - 1) (L : List D0) (f8 : g4 p5 L)
    (hg : ∀ g ∈ L, V6 g.1 ∧ g.2.length ≤ 2) (C8 : T ∈ p5 ++ W7 L) :
    ∃ d1 : List D0, P7 p5 d1 ∧ d1.length ≤ L.length ∧
      ((d1 = [] ∧ T ∈ p5) ∨ (W7 d1).getLast? = some T) := by
  have q5 : ∀ x ∈ p5, E0 p5 x := fun x hx => Or.inl hx
  refine ⟨t7 T p5 L, y8 T L p5 p5 p5 f8 q5 hg o5 (fun x hx => hx) (fun x hx _ => hx),
    l7 T L p5, ?_⟩
  by_cases he : t7 T p5 L = []
  · exact Or.inl ⟨he, U9 T h8.1 h8.2 L p5 p5 f8 q5 C8 he⟩
  · exact Or.inr (O6 T L p5 he)
end H5
namespace H5
open y4
def B9 (w : Nat) : Prop := w < 2 ^ 64 ∧ w ≠ 0 ∧ w ≠ D5
abbrev t4 (T : Nat) (S : List Nat) (b t : Nat) : Prop := q9 z4 B9 T S.toFinset b t
section w10
variable {W P : Type} [DecidableEq W] (ev : W → P → Bool) (ok : W → Prop) (o8 : W)
theorem y3 (b t : Nat) : q9 ev ok o8 {o8} b t := fun _ O1 => O1.1 b t
theorem Y4 {S S' : Finset W} {b t : Nat} (hs : J5 ev ok S S') (h : q9 ev ok o8 S' b t) :
  q9 ev ok o8 S b (t + 1) := fun Q O1 => O1.2.1 S S' b t hs (h Q O1)
theorem a8 {S S' : Finset W} {b t : Nat} (hs : r8 ev ok S S') (h : q9 ev ok o8 S' b t) :
  q9 ev ok o8 S (b + 1) t := fun Q O1 => O1.2.2 S S' b t hs (h Q O1)
theorem b76 {S : Finset W} {b t : Nat} (h : q9 ev ok o8 S b t) :
  ∀ b', b ≤ b' → q9 ev ok o8 S b' t := by
 refine h (fun S b t => ∀ b', b ≤ b' → q9 ev ok o8 S b' t) ⟨?_, ?_, ?_⟩
 ·intro b t b' _
  exact y3 ev ok o8 b' t
 ·intro S S' b t hs O1 b' hb
  exact Y4 ev ok o8 hs (O1 b' hb)
 ·intro S S' b t hs O1 b' hb
  obtain ⟨i0, rfl⟩ : ∃ i0, b' = i0 + 1 := ⟨b' - 1, by omega⟩
  exact a8 ev ok o8 hs (O1 i0 (by omega))
theorem T91 {S : Finset W} {b t : Nat} (h : q9 ev ok o8 S b t) :
    S = {o8} ∨ (∃ t' S', t = t' + 1 ∧ J5 ev ok S S' ∧ q9 ev ok o8 S' b t') ∨
      (∃ b' S', b = b' + 1 ∧ r8 ev ok S S' ∧ q9 ev ok o8 S' b' t) := by
  refine (h (fun S b t => (S = {o8} ∨ (∃ t' S', t = t' + 1 ∧ J5 ev ok S S' ∧ q9 ev ok o8 S' b t') ∨
      (∃ b' S', b = b' + 1 ∧ r8 ev ok S S' ∧ q9 ev ok o8 S' b' t)) ∧ q9 ev ok o8 S b t)
    ⟨?_, ?_, ?_⟩).1
  · intro b t
    exact ⟨Or.inl rfl, y3 ev ok o8 b t⟩
  · intro S S' b t hs O1
    exact ⟨Or.inr (Or.inl ⟨t, S', rfl, hs, O1.2⟩), Y4 ev ok o8 hs O1.2⟩
  · intro S S' b t hs O1
    exact ⟨Or.inr (Or.inr ⟨b, S', rfl, hs, O1.2⟩), a8 ev ok o8 hs O1.2⟩
end w10
def F0 (T : Nat) (L : List D0) (v : Nat) : Bool := L.any (fun g => decide (v ∈ g.2)) || v == T
open PEqualNP.CircuitLowerBounds in
def m0 (g : D0) : Bool :=
 match g.1 with
 | GateOp.not => true
 | _ => false
def U2 : List D0 → Nat
 | [] => 0
 | g :: L => cond (m0 g) 1 0 + U2 L
def P6 : List D0 → Nat
 | [] => 0
 | g :: L => cond (m0 g) 0 1 + P6 L
theorem E3 : ∀ L : List D0, P6 L + U2 L = L.length
  | [] => rfl
  | g :: L => by
      have := E3 L
      simp only [P6, U2, List.length_cons]
      cases m0 g <;> simp only [cond] <;> omega
theorem A6 (T : Nat) (g : D0) (L : List D0) (v : Nat) :
  F0 T (g :: L) v = (decide (v ∈ g.2) || F0 T L v) := by
 simp only [F0, List.any_cons, Bool.or_assoc]
theorem T79 : D5 = m4 := by rw [l1]; rfl
theorem N96 (T : Nat) (L : List D0) (A : List Nat) (x y u : Nat) (o : PEqualNP.CircuitLowerBounds.GateOp)
    (hu : F0 T L u = true) :
    ((A ++ [u]).filter (F0 T L)).toFinset =
      insert u (M6 (F0 T L y) y (M6 (F0 T L x) x (A.filter (F0 T ((o, [x, y]) :: L))).toFinset)) := by
  ext v
  simp only [Finset.mem_insert, O8, List.mem_toFinset, List.mem_filter, List.mem_append,
    List.mem_singleton]
  rw [A6]
  constructor
  · rintro ⟨hv | rfl, h⟩
    · exact Or.inr ⟨⟨⟨hv, by rw [h, Bool.or_true]⟩, fun e => e ▸ h⟩, fun e => e ▸ h⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨⟨⟨hv, h1⟩, h2⟩, Y0⟩)
    · exact ⟨Or.inr rfl, hu⟩
    · refine ⟨Or.inl hv, ?_⟩
      by_cases ex : v = x
      · subst ex; exact h2 rfl
      · by_cases P96 : v = y
        · subst P96; exact Y0 rfl
        · have e : decide (v ∈ [x, y]) = false := by simp [ex, P96]
          rw [e, Bool.false_or] at h1
          exact h1
theorem E89 (T : Nat) (L : List D0) (A : List Nat) (x u : Nat) (o : PEqualNP.CircuitLowerBounds.GateOp)
    (hu : F0 T L u = true) :
    ((A ++ [u]).filter (F0 T L)).toFinset =
      insert u (M6 (F0 T L x) x (A.filter (F0 T ((o, [x]) :: L))).toFinset) := by
  ext v
  simp only [Finset.mem_insert, O8, List.mem_toFinset, List.mem_filter, List.mem_append,
    List.mem_singleton]
  rw [A6]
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
theorem b0 (T : Nat) (L : List D0) (A : List Nat) (o : PEqualNP.CircuitLowerBounds.GateOp) (l : List Nat)
  (x : Nat) (hx : x ∈ A) (G3 : x ∈ l) : x ∈ (A.filter (F0 T ((o, l) :: L))).toFinset := by
 rw [List.mem_toFinset, List.mem_filter, A6]
 exact ⟨hx, by simp [G3]⟩
theorem last_cons (T : Nat) (g : D0) (L : List D0) (h : (W7 (g :: L)).getLast? = some T) :
  (L = [] ∧ k8 g = T) ∨ (W7 L).getLast? = some T := by
 cases L with
 | nil => left; simpa [W7] using h
 | cons g' L => right; simpa [W7, List.getLast?_cons_cons] using h
theorem j8 (T : Nat) : ∀ (L : List D0) (A : List Nat), P7 A L → (∀ v ∈ A, v < 2 ^ 64) →
    ((L = [] ∧ T ∈ A) ∨ (W7 L).getLast? = some T) →
    q9 z4 B9 T (A.filter (F0 T L)).toFinset (P6 L) (U2 L)
  | [], A, _, _, i5 => by
      have C8 : T ∈ A := by
        rcases i5 with ⟨_, h⟩ | h
        · exact h
        · simp [W7] at h
      have e : (A.filter (F0 T [])).toFinset = {T} := by
        ext v
        simp only [List.mem_toFinset, List.mem_filter, Finset.mem_singleton, F0, List.any_nil, Bool.false_or,
          beq_iff_eq]
        constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨C8, rfl⟩
      rw [e]
      exact y3 z4 B9 T _ _
  | g :: L, A, ⟨P88, ⟨L3, hm⟩, T18, z58, b25⟩, q5, i5 => by
      have G92 : (L = [] ∧ k8 g = T) ∨ (W7 L).getLast? = some T := by
        rcases i5 with ⟨h, _⟩ | h
        · exact absurd h (List.cons_ne_nil _ _)
        · exact last_cons T g L h
      have hu : F0 T L (k8 g) = true := by
        rcases z58 with h | ⟨g', hg', hv⟩
        · rcases G92 with ⟨_, e⟩ | h'
          · simp [F0, e]
          · subst h; simp [W7] at h'
        · simp only [F0, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
          exact Or.inl ⟨g', hg', hv⟩
      have hlast : (L = [] ∧ T ∈ A ++ [k8 g]) ∨ (W7 L).getLast? = some T := by
        rcases G92 with ⟨h, e⟩ | h
        · exact Or.inl ⟨h, by rw [e]; simp⟩
        · exact Or.inr h
      obtain ⟨o, l⟩ := g
      have T4 : ∀ (l2 : k8 (o, l) < 2 ^ 64), B9 (k8 (o, l)) := fun l2 =>
        ⟨l2, L3, by rw [T79]; exact hm⟩
      rcases T18 with ⟨x, y, L8, x86, hx, hy, i4, _⟩ | ⟨x, L8, N90, hx⟩
      · simp only at L8 x86
        subst x86
        have l2 : k8 (o, [x, y]) < 2 ^ 64 := K5 _ _ (by
          intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl
          · exact q5 _ hx
          · exact q5 _ hy)
        have Q9 : ∀ v ∈ A ++ [k8 (o, [x, y])], v < 2 ^ 64 := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact q5 v hv
          · rw [List.mem_singleton] at hv; rw [hv]; exact l2
        have A7 := j8 T L (A ++ [k8 (o, [x, y])]) b25 Q9 hlast
        rw [N96 T L A x y _ o hu] at A7
        have r6 : P6 ((o, [x, y]) :: L) = P6 L + 1 := by
          rcases L8 with rfl | rfl <;> simp only [P6, m0, cond] <;> omega
        have U4 : U2 ((o, [x, y]) :: L) = U2 L := by
          rcases L8 with rfl | rfl <;> simp only [U2, m0, cond] <;> omega
        rw [r6, U4]
        have Q3 : k8 (o, [x, y]) ∉ (A.filter (F0 T ((o, [x, y]) :: L))).toFinset := by
          rw [List.mem_toFinset, List.mem_filter]
          exact fun h => P88 h.1
        rcases L8 with rfl | rfl
        · refine a8 z4 B9 T ⟨x, y, _, false, _, _, b0 T L A _ _ x hx (by simp),
            b0 T L A _ _ y hy (by simp), i4, Q3, T4 l2, ?_, rfl⟩ A7
          intro i
          show (x &&& (y &&& m4)).testBit i.val = (x.testBit i.val && y.testBit i.val)
          rw [Nat.testBit_and, Nat.testBit_and, W4, decide_eq_true i.isLt, Bool.and_true]
        · refine a8 z4 B9 T ⟨x, y, _, true, _, _, b0 T L A _ _ x hx (by simp),
            b0 T L A _ _ y hy (by simp), i4, Q3, T4 l2, ?_, rfl⟩ A7
          intro i
          show (x ||| (y ||| 0)).testBit i.val = (x.testBit i.val || y.testBit i.val)
          rw [Nat.or_zero, Nat.testBit_or]
      · simp only at L8 N90
        subst N90
        subst L8
        have l2 : k8 (PEqualNP.CircuitLowerBounds.GateOp.not, [x]) < 2 ^ 64 := O12 x (q5 x hx)
        have Q9 : ∀ v ∈ A ++ [k8 (PEqualNP.CircuitLowerBounds.GateOp.not, [x])], v < 2 ^ 64 := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact q5 v hv
          · rw [List.mem_singleton] at hv; rw [hv]; exact l2
        have A7 := j8 T L _ b25 Q9 hlast
        rw [E89 T L A x _ _ hu] at A7
        have r6 : P6 ((PEqualNP.CircuitLowerBounds.GateOp.not, [x]) :: L) = P6 L := by
          simp only [P6, m0, cond]; omega
        have U4 : U2 ((PEqualNP.CircuitLowerBounds.GateOp.not, [x]) :: L) = U2 L + 1 := by
          simp only [U2, m0, cond]; omega
        rw [r6, U4]
        have Q3 : k8 (PEqualNP.CircuitLowerBounds.GateOp.not, [x]) ∉
            (A.filter (F0 T ((PEqualNP.CircuitLowerBounds.GateOp.not, [x]) :: L))).toFinset := by
          rw [List.mem_toFinset, List.mem_filter]
          exact fun h => P88 h.1
        refine Y4 z4 B9 T ⟨x, _, _, b0 T L A _ _ x hx (by simp), Q3, T4 l2, ?_, rfl⟩ A7
        intro i
        show (m4 ^^^ x).testBit i.val = !x.testBit i.val
        rw [Nat.testBit_xor, W4, decide_eq_true i.isLt]
        cases x.testBit i.val <;> rfl
end H5
namespace H5
open y4
def q0 (S : List Nat) (g : Nat) : Bool := S.any (fun v => v == g) || g == 0 || g == D5
def o6 (k : Bool) (w : Nat) (S : List Nat) : List Nat := cond k S (S.filter (fun v => v != w))
def i2 (c : Bool) (a d : Nat) : Nat := cond c (a ||| d) (a &&& d)
def W3 (S : List Nat) (a : Nat) : List (List Nat) :=
 cond (q0 S (a ^^^ D5)) [] [o6 false a S ++ [a ^^^ D5], S ++ [a ^^^ D5]]
def K3 (S : List Nat) : List (List Nat) := S.flatMap (W3 S)
def pairs : List Nat → List (Nat × Nat)
 | [] => []
 | a :: l => l.map (fun d => (a, d)) ++ pairs l
def T2 (S : List Nat) (a d g : Nat) : List (List Nat) :=
 [false, true].flatMap (fun b6 => [false, true].map (fun d9 => o6 b6 d (o6 d9 a S) ++ [g]))
def F3 (S : List Nat) (a d : Nat) (c : Bool) : List (List Nat) :=
 cond (q0 S (i2 c a d)) [] (T2 S a d (i2 c a d))
def t6 (S : List Nat) : List (List Nat) :=
 (pairs S).flatMap (fun p => F3 S p.1 p.2 false ++ F3 S p.1 p.2 true)
def N5 (S : List Nat) (b t : Nat) : List (List Nat × Nat × Nat) :=
  (match t with
    | 0 => []
    | t' + 1 => (K3 S).map (fun c => (c, b, t'))) ++
  (match b with
    | 0 => []
    | b' + 1 => (t6 S).map (fun c => (c, b', t)))
theorem d44 {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : ∀ i : Fin 64, x.testBit i.val = y.testBit i.val) :
  x = y := L7 x y hx hy (fun p hp => h ⟨p, hp⟩)
theorem L13 : D5 < 2 ^ 64 := by rw [T79]; exact V3
theorem V18 {S : List Nat} {g : Nat} (hg : g ∉ S) (L3 : g ≠ 0) (hm : g ≠ D5) : q0 S g = false := by
 cases hb : q0 S g
 ·rfl
 ·exfalso
  simp only [q0, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hb
  rcases hb with (⟨v, hv, rfl⟩ | h) | h
  ·exact hg hv
  ·exact L3 h
  ·exact hm h
theorem X3 (k : Bool) (w : Nat) (S : List Nat) : (o6 k w S).toFinset = M6 k w S.toFinset := by
 cases k
 ·ext v
  simp only [o6, M6, cond, List.mem_toFinset, List.mem_filter, Finset.mem_erase, bne_iff_ne, ne_eq]
  exact and_comm
 ·rfl
theorem A5 (l : List Nat) (z : Nat) : (l ++ [z]).toFinset = insert z l.toFinset := by
 ext v
 simp [or_comm]
theorem m24 (d9 b6 : Bool) (a d : Nat) (X : Finset Nat) : M6 d9 a (M6 b6 d X) = M6 b6 d (M6 d9 a X) := by
 ext v
 simp only [O8]
 constructor <;> rintro ⟨⟨h1, h2⟩, Y0⟩ <;> exact ⟨⟨h1, Y0⟩, h2⟩
theorem l65 : ∀ (S : List Nat) (a d : Nat), a ∈ S → d ∈ S → a ≠ d → (a, d) ∈ pairs S ∨ (d, a) ∈ pairs S
  | [], _, _, ha, _, _ => by simp at ha
  | x :: l, a, d, ha, hd, S8 => by
      simp only [pairs, List.mem_append, List.mem_map, Prod.mk.injEq]
      rcases List.mem_cons.1 ha with rfl | ha'
      · rcases List.mem_cons.1 hd with rfl | hd'
        · exact absurd rfl S8
        · exact Or.inl (Or.inl ⟨d, hd', rfl, rfl⟩)
      · rcases List.mem_cons.1 hd with rfl | hd'
        · exact Or.inr (Or.inl ⟨a, ha', rfl, rfl⟩)
        · rcases l65 l a d ha' hd' S8 with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h)
theorem T64 (c : Bool) (a d i : Nat) : (i2 c a d).testBit i = z5 c (a.testBit i) (d.testBit i) := by
 cases c
 ·simp only [i2, z5, cond, Nat.testBit_and]
 ·simp only [i2, z5, cond, Nat.testBit_or]
theorem P75 (c : Bool) {a d : Nat} (ha : a < 2 ^ 64) (hd : d < 2 ^ 64) : i2 c a d < 2 ^ 64 := by
 cases c
 ·exact Nat.and_lt_two_pow a hd
 ·exact Nat.or_lt_two_pow ha hd
theorem I74 (c : Bool) (a d : Nat) : i2 c a d = i2 c d a := by
 cases c
 ·exact Nat.and_comm a d
 ·exact Nat.or_comm a d
theorem G11 (S : List Nat) (a d g : Nat) (d9 b6 : Bool) : o6 b6 d (o6 d9 a S) ++ [g] ∈ T2 S a d g := by
 cases d9 <;> cases b6 <;> simp [T2]
theorem p11 {S : List Nat} (S2 : ∀ w ∈ S, w < 2 ^ 64) {S' : Finset Nat}
  (h : J5 z4 B9 S.toFinset S') : ∃ c ∈ K3 S, c.toFinset = S' := by
 obtain ⟨a, z, k, ha, Q8, T4, Y5, rfl⟩ := h
 have ha' := List.mem_toFinset.1 ha
 have E67 := S2 a ha'
 have S34 : z = a ^^^ D5 := by
  apply d44 T4.1 (Nat.xor_lt_two_pow E67 L13)
  intro i
  have := Y5 i
  simp only [z4] at this
  rw [this, Nat.testBit_xor, J9, decide_eq_true i.isLt]
  cases a.testBit i.val <;> rfl
 subst S34
 have hb := V18 (S := S) (fun h => Q8 (List.mem_toFinset.2 h)) T4.2.1 T4.2.2
 refine ⟨o6 k a S ++ [a ^^^ D5], List.mem_flatMap.2 ⟨a, ha', ?_⟩, ?_⟩
 ·unfold W3
  rw [hb]
  cases k <;> simp [o6]
 ·rw [A5, X3]
theorem J17 {S : List Nat} (S2 : ∀ w ∈ S, w < 2 ^ 64) {S' : Finset Nat}
  (h : r8 z4 B9 S.toFinset S') : ∃ c ∈ t6 S, c.toFinset = S' := by
 obtain ⟨a, d, g, c, d9, b6, ha, hd, S8, hg, T4, Y5, rfl⟩ := h
 have ha' := List.mem_toFinset.1 ha
 have hd' := List.mem_toFinset.1 hd
 have V27 : g = i2 c a d := by
  apply d44 T4.1 (P75 c (S2 a ha') (S2 d hd'))
  intro i
  have := Y5 i
  simp only [z4] at this
  rw [this, T64]
 subst V27
 have hb := V18 (S := S) (fun h => hg (List.mem_toFinset.2 h)) T4.2.1 T4.2.2
 have hc : ∀ (x y : Nat), i2 c x y = i2 c a d → q0 S (i2 c x y) = false →
   ∀ d9 b6, o6 b6 y (o6 d9 x S) ++ [i2 c a d] ∈ F3 S x y false ++ F3 S x y true := by
  intro x y e z72 d9 b6
  cases c
  ·apply List.mem_append_left
   unfold F3
   rw [z72, ← e]
   exact G11 S x y _ d9 b6
  ·apply List.mem_append_right
   unfold F3
   rw [z72, ← e]
   exact G11 S x y _ d9 b6
 rcases l65 S a d ha' hd' S8 with hp | hp
 ·refine ⟨o6 b6 d (o6 d9 a S) ++ [i2 c a d], List.mem_flatMap.2 ⟨(a, d), hp, hc a d rfl hb d9 b6⟩, ?_⟩
  rw [A5, X3, X3]
 ·have e := I74 c d a
  refine ⟨o6 d9 a (o6 b6 d S) ++ [i2 c a d], List.mem_flatMap.2 ⟨(d, a), hp, hc d a e (by rw [e]; exact hb) b6 d9⟩, ?_⟩
  rw [A5, X3, X3, m24]
def s5 (x : Nat) : List Nat → List Nat
 | [] => [x]
 | y :: l => cond (Nat.ble x y) (x :: y :: l) (y :: s5 x l)
def g6 : List Nat → List Nat
 | [] => []
 | x :: l => s5 x (g6 l)
theorem y49 (x v : Nat) : ∀ l : List Nat, v ∈ s5 x l ↔ v = x ∨ v ∈ l
  | [] => by simp [s5]
  | y :: l => by
      unfold s5
      cases Nat.ble x y
      · simp only [cond, List.mem_cons, y49 x v l]
        tauto
      · simp only [cond, List.mem_cons]
theorem A34 (v : Nat) : ∀ l : List Nat, v ∈ g6 l ↔ v ∈ l
  | [] => Iff.rfl
  | x :: l => by
      simp only [g6, y49, A34 v l, List.mem_cons]
theorem J24 (l : List Nat) : (g6 l).toFinset = l.toFinset := by
 ext v
 simp only [List.mem_toFinset, A34]
abbrev I6 := List Nat × Nat × Nat
def nth : List I6 → Nat → Option I6
 | [], _ => none
 | e :: _, 0 => some e
 | _ :: l, n + 1 => nth l n
theorem nth_mem : ∀ (l : List I6) (n : Nat) (e : I6), nth l n = some e → e ∈ l
  | [], _, _, h => by simp [nth] at h
  | x :: l, 0, e, h => by
      simp only [nth, Option.some.injEq] at h
      subst h; exact List.mem_cons_self ..
  | x :: l, n + 1, e, h => List.mem_cons_of_mem _ (nth_mem l n e h)
def P3 (D : List I6) (i : Nat) (k : I6) : Bool :=
 match nth D i with
 | some e => decide (e = (g6 k.1, k.2.1, k.2.2))
 | none => false
def d2 : List Nat → List (List Nat)
 | [] => [[]]
 | a :: l => d2 l ++ (d2 l).map (fun s => a :: s)
theorem F9 (p : Nat → Bool) : ∀ l : List Nat, l.filter p ∈ d2 l
  | [] => by simp [d2]
  | a :: l => by
      rw [List.filter_cons]
      cases p a
      · exact List.mem_append_left _ (F9 p l)
      · exact List.mem_append_right _ (List.mem_map.2 ⟨_, F9 p l, rfl⟩)
def z2 (B : Nat) : List I6 := (d2 p5).flatMap (fun R => (List.range (B + 1)).map (fun t => (R, B - t, t)))
end H5
namespace B7
open y4 K6 H5
def Q2 (k : Bool) (w : Nat) (L : List o1) : List o1 := cond k L (L.filter (fun e => !(Nat.beq e.1 w)))
theorem Y9 (a w : Nat) : (!(Nat.beq a w)) = (a != w) := by
 cases h : Nat.beq a w
 ·have h' := Nat.ne_of_beq_eq_false h
  simp [h']
 ·have h' := Nat.eq_of_beq_eq_true h
  subst h'
  simp
theorem W6 (k : Bool) (w : Nat) (L : List o1) : (Q2 k w L).map Prod.fst = o6 k w (L.map Prod.fst) := by
 cases k
 ·show (L.filter _).map Prod.fst = (L.map Prod.fst).filter _
  rw [List.filter_map]
  exact congrArg (List.map Prod.fst) (List.filter_congr (fun e _ => Y9 e.1 w))
 ·rfl
def e9 (S : List Nat) (g : Nat) : Bool := S.any (fun v => Nat.beq v g) || Nat.beq g 0 || Nat.beq g D5
theorem O99 (a b : Nat) : Nat.beq a b = (a == b) := by
 cases h : Nat.beq a b
 ·have h' := Nat.ne_of_beq_eq_false h
  simp [h']
 ·have h' := Nat.eq_of_beq_eq_true h
  subst h'
  simp
theorem V2 (S : List Nat) (g : Nat) : e9 S g = q0 S g := by
 simp only [e9, q0, O99]
theorem V1 {k : Bool} {w : Nat} {L : List o1} {e : o1} (h : e ∈ Q2 k w L) : e ∈ L := by
 cases k
 ·exact (List.mem_filter.1 h).1
 ·exact h
theorem N0 {α β γ δ : Type} (F : α → List β) (G : β → γ) (f : α → δ) (F' : δ → List γ)
    (h : ∀ a, (F a).map G = F' (f a)) : ∀ l : List α, (l.flatMap F).map G = (l.map f).flatMap F'
  | [] => rfl
  | a :: l => by
    simp only [List.flatMap_cons, List.map_append, List.map_cons, h, N0 F G f F' h l]
def O5 (L : List o1) (a : o1) : List (List o1) :=
 cond (e9 (L.map Prod.fst) (a.1 ^^^ D5)) [] [Q2 false a.1 L ++ [r3 a], L ++ [r3 a]]
def F5 (L : List o1) : List (List o1) := L.flatMap (O5 L)
theorem S77 (L : List o1) (a : o1) : (O5 L a).map (List.map Prod.fst) = W3 (L.map Prod.fst) a.1 := by
 unfold O5 W3
 rw [V2]
 cases q0 (L.map Prod.fst) (a.1 ^^^ D5)
 ·simp only [Bool.cond_false, List.map_cons, List.map_nil, List.map_append, W6]
  rfl
 ·rfl
theorem S42 (L : List o1) : (F5 L).map (List.map Prod.fst) = K3 (L.map Prod.fst) :=
 N0 _ _ _ _ (S77 L) L
def a5 : List o1 → List (o1 × o1)
 | [] => []
 | a :: l => l.map (fun d => (a, d)) ++ a5 l
theorem t30 : ∀ L : List o1, (a5 L).map (fun p => (p.1.1, p.2.1)) = pairs (L.map Prod.fst)
  | [] => rfl
  | a :: l => by
    simp only [a5, pairs, List.map_append, List.map_map, List.map_cons, t30 l]
    rfl
theorem d7 : ∀ (L : List o1) (p : o1 × o1), p ∈ a5 L → p.1 ∈ L ∧ p.2 ∈ L
  | [], _, h => by simp [a5] at h
  | a :: l, p, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
      exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hd⟩
    · have := d7 l p h
      exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩
def X2 (L : List o1) (a d g : o1) : List (List o1) :=
 [false, true].flatMap (fun b6 => [false, true].map (fun d9 => Q2 b6 d.1 (Q2 d9 a.1 L) ++ [g]))
def r7 (L : List o1) (a d : o1) (c : Bool) : List (List o1) :=
 cond (e9 (L.map Prod.fst) (i2 c a.1 d.1)) [] (X2 L a d (M4 c a d))
def S3 (L : List o1) : List (List o1) :=
 (a5 L).flatMap (fun p => r7 L p.1 p.2 false ++ r7 L p.1 p.2 true)
theorem O0 (c : Bool) (a d : o1) : (M4 c a d).1 = i2 c a.1 d.1 := by
 cases c <;> rfl
theorem y32 (L : List o1) (a d g : o1) : (X2 L a d g).map (List.map Prod.fst) = T2 (L.map Prod.fst) a.1 d.1 g.1 := by
 simp only [X2, T2, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.map_append,
  List.append_nil, W6]
theorem V50 (L : List o1) (a d : o1) (c : Bool) :
  (r7 L a d c).map (List.map Prod.fst) = F3 (L.map Prod.fst) a.1 d.1 c := by
 unfold r7 F3
 rw [V2]
 cases q0 (L.map Prod.fst) (i2 c a.1 d.1)
 ·simp only [Bool.cond_false]
  rw [y32, O0]
 ·rfl
theorem W75 (L : List o1) : (S3 L).map (List.map Prod.fst) = t6 (L.map Prod.fst) := by
 unfold S3 t6
 rw [← t30]
 exact N0 (fun p : o1 × o1 => r7 L p.1 p.2 false ++ r7 L p.1 p.2 true) (List.map Prod.fst)
  (fun p : o1 × o1 => (p.1.1, p.2.1))
  (fun p : Nat × Nat => F3 (L.map Prod.fst) p.1 p.2 false ++ F3 (L.map Prod.fst) p.1 p.2 true)
  (fun p => by rw [List.map_append, V50, V50]) _
def o0 (L : List o1) (b t : Nat) : List (List o1 × Nat × Nat) :=
  (match t with
    | 0 => []
    | t' + 1 => (F5 L).map (fun c => (c, b, t'))) ++
  (match b with
    | 0 => []
    | b' + 1 => (S3 L).map (fun c => (c, b', t)))
theorem r58 (L : List o1) (b t : Nat) :
    (o0 L b t).map (fun k => (k.1.map Prod.fst, k.2)) = N5 (L.map Prod.fst) b t := by
  unfold o0 N5
  rw [List.map_append]
  congr 1
  · cases t with
    | zero => rfl
    | succ t' =>
      show List.map _ (List.map (fun c => (c, b, t')) (F5 L)) =
        List.map (fun c => (c, b, t')) (K3 (L.map Prod.fst))
      rw [← S42, List.map_map, List.map_map]
      rfl
  · cases b with
    | zero => rfl
    | succ b' =>
      show List.map _ (List.map (fun c => (c, b', t)) (S3 L)) =
        List.map (fun c => (c, b', t)) (t6 (L.map Prod.fst))
      rw [← W75, List.map_map, List.map_map]
      rfl
theorem z81 {L : List o1} (hL : ∀ e ∈ L, Good e) {c : List o1} (hc : c ∈ F5 L) :
  ∀ e ∈ c, Good e := by
 obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
 unfold O5 at hc
 rw [V2] at hc
 cases hb : q0 (L.map Prod.fst) (a.1 ^^^ D5)
 ·rw [hb] at hc
  simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hc
  intro e he
  rcases hc with rfl | rfl <;> rcases List.mem_append.1 he with he | he
  ·exact hL e (V1 he)
  ·rw [List.mem_singleton.1 he]; exact z65 (hL a ha)
  ·exact hL e he
  ·rw [List.mem_singleton.1 he]; exact z65 (hL a ha)
 ·rw [hb] at hc
  simp at hc
theorem a61 {L : List o1} (hL : ∀ e ∈ L, Good e) {a d g : o1} (hg : Good g) {c : List o1}
  (hc : c ∈ X2 L a d g) : ∀ e ∈ c, Good e := by
 obtain ⟨b6, -, hc⟩ := List.mem_flatMap.1 hc
 obtain ⟨d9, -, rfl⟩ := List.mem_map.1 hc
 intro e he
 rcases List.mem_append.1 he with he | he
 ·exact hL e (V1 (V1 he))
 ·rw [List.mem_singleton.1 he]; exact hg
theorem c78 {L : List o1} (hL : ∀ e ∈ L, Good e) {a d : o1} (ha : a ∈ L) (hd : d ∈ L) (cc : Bool)
  {c : List o1} (hc : c ∈ r7 L a d cc) : ∀ e ∈ c, Good e := by
 unfold r7 at hc
 rw [V2] at hc
 cases hb : q0 (L.map Prod.fst) (i2 cc a.1 d.1)
 ·rw [hb] at hc
  exact a61 hL (J26 cc (hL a ha) (hL d hd)) hc
 ·rw [hb] at hc
  simp at hc
theorem p56 {L : List o1} (hL : ∀ e ∈ L, Good e) {c : List o1} (hc : c ∈ S3 L) :
  ∀ e ∈ c, Good e := by
 obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
 have h2 := d7 L p hp
 rcases List.mem_append.1 hc with hc | hc
 ·exact c78 hL h2.1 h2.2 false hc
 ·exact c78 hL h2.1 h2.2 true hc
theorem e95 {L : List o1} (hL : ∀ e ∈ L, Good e) {b t : Nat} {k : List o1 × Nat × Nat}
    (hk : k ∈ o0 L b t) : ∀ e ∈ k.1, Good e := by
  unfold o0 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      exact z81 hL hc
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      exact p56 hL hc
theorem K85 {S : List Nat} {g : Nat} (h : q0 S g = false) : g ∉ S := by
 intro hg
 have : S.any (fun v => v == g) = true := List.any_eq_true.2 ⟨g, hg, beq_self_eq_true g⟩
 simp only [q0, this, Bool.true_or] at h
 exact Bool.noConfusion h
theorem Y1 : ∀ (l : List Nat) (g : Nat), l.Nodup → g ∉ l → (l ++ [g]).Nodup
  | [], g, _, _ => List.nodup_singleton g
  | x :: l, g, h, hg => by
    rw [List.cons_append]
    have h' := List.nodup_cons.1 h
    refine List.nodup_cons.2 ⟨?_, Y1 l g h'.2 (fun hm => hg (List.mem_cons_of_mem _ hm))⟩
    intro hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h'.1 hx
    · exact hg (by rw [← List.mem_singleton.1 hx]; exact List.mem_cons_self ..)
theorem m2 (k : Bool) (w : Nat) (S : List Nat) : (o6 k w S).Sublist S := by
 cases k
 ·exact List.filter_sublist ..
 ·exact List.Sublist.refl _
theorem d98 {L : List o1} (hL : (L.map Prod.fst).Nodup) {b t : Nat} {k : List o1 × Nat × Nat}
    (hk : k ∈ o0 L b t) : (k.1.map Prod.fst).Nodup := by
  unfold o0 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
      unfold O5 at hc
      rw [V2] at hc
      cases hb : q0 (L.map Prod.fst) (a.1 ^^^ D5)
      · rw [hb] at hc
        simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hc
        have hg := K85 hb
        rcases hc with rfl | rfl
        · show ((Q2 false a.1 L ++ [r3 a]).map Prod.fst).Nodup
          rw [List.map_append, W6]
          exact Y1 _ _ (hL.sublist (m2 _ _ _)) (fun h => hg ((m2 _ _ _).subset h))
        · show ((L ++ [r3 a]).map Prod.fst).Nodup
          rw [List.map_append]
          exact Y1 _ _ hL hg
      · rw [hb] at hc
        simp at hc
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      obtain ⟨p, -, hc⟩ := List.mem_flatMap.1 hc
      have key : ∀ cc, c ∈ r7 L p.1 p.2 cc → (c.map Prod.fst).Nodup := by
        intro cc hc
        unfold r7 at hc
        rw [V2] at hc
        cases hb : q0 (L.map Prod.fst) (i2 cc p.1.1 p.2.1)
        · rw [hb] at hc
          have hg := K85 hb
          obtain ⟨b6, -, hc⟩ := List.mem_flatMap.1 hc
          obtain ⟨d9, -, rfl⟩ := List.mem_map.1 hc
          rw [List.map_append, W6, W6]
          have hs := (m2 b6 p.2.1 _).trans (m2 d9 p.1.1 (L.map Prod.fst))
          refine Y1 _ (M4 cc p.1 p.2).1 (hL.sublist hs) ?_
          rw [O0]
          exact fun h => hg (hs.subset h)
        · rw [hb] at hc
          simp at hc
      rcases List.mem_append.1 hc with hc | hc
      · exact key false hc
      · exact key true hc
def b9 : List o1 → Nat
 | [] => 0
 | e :: l => Nat.lor e.2.2.2.2 (b9 l)
theorem s10 (i : Nat) : ∀ (l : List o1) (u : o1), u ∈ l → u.2.2.2.2.testBit i = true → (b9 l).testBit i = true
  | [], _, hu, _ => by simp at hu
  | v :: l, u, hu, h => by
    rw [b9, O4]
    rcases List.mem_cons.1 hu with rfl | hu
    · rw [h, Bool.true_or]
    · rw [s10 i l u hu h, Bool.or_true]
theorem W0 {T : Nat} {TD : o1} {L : List o1} (ok : Nat → Prop) (b t : Nat) (C8 : TD.1 = T) (U0 : Good TD)
  (hL : ∀ e ∈ L, Good e) (h : G8 TD (b9 L) = true) : ¬ q9 z4 ok T (L.map Prod.fst).toFinset b t := by
 intro Z4
 have W9 := (u6 z4 (C2 T) ok T (fun _ => rfl) Z4).1
 unfold G8 at h
 rw [Bool.not_eq_true'] at h
 obtain ⟨i, h1, h2⟩ := f1 h
 obtain ⟨g3, J8⟩ := (A4 U0 i).1 h1
 rw [C8] at J8
 obtain ⟨w, hw, g5⟩ := W9 ⟨i / 64, by omega⟩ ⟨i % 64, by omega⟩ J8
 obtain ⟨e, he, rfl⟩ := S6 hw
 have Y0 : e.2.2.2.2.testBit i = true := (A4 (hL e he) i).2 ⟨g3, g5⟩
 rw [s10 i L e he Y0] at h2
 exact Bool.noConfusion h2
def h43 (TD : o1) (D : List I6) (L : List o1) (b t c x : Nat) : Bool :=
 match c with
 | 0 => G8 TD (b9 L)
 | 1 => E9 L b
 | 2 => L9 TD L t
 | 3 => n4 TD L t
 | 4 => H9 TD L b false x
 | 5 => H9 TD L b true x
 | _ => P3 D x (L.map Prod.fst, b, t)
def j5 (TD : o1) (D : List I6) (L : List o1) (b t H : Nat) : Bool := h43 TD D L b t (H % 8) (H / 8 % 65536)
theorem W16 {T : Nat} {TD : o1} {D : List I6} {L : List o1} {b t H : Nat} (C8 : TD.1 = T)
    (U0 : Good TD) (hL : ∀ e ∈ L, Good e) (J3 : (L.map Prod.fst).Nodup)
    (hD : ∀ e ∈ D, e = (g6 (L.map Prod.fst), b, t) → ¬ t4 T e.1 e.2.1 e.2.2)
    (h : j5 TD D L b t H = true) : ¬ t4 T (L.map Prod.fst) b t := by
  unfold j5 at h
  generalize H % 8 = c at h
  generalize H / 8 % 65536 = x at h
  match c, h with
  | 0, h => exact W0 B9 b t C8 U0 hL h
  | 1, h => exact U3 B9 b t J3 h
  | 2, h => exact p9 B9 b t C8 U0 hL h
  | 3, h => exact m73 B9 b t C8 U0 hL h
  | 4, h => exact Z7 B9 t C8 U0 hL J3 h
  | 5, h => exact Z7 B9 t C8 U0 hL J3 h
  | n + 6, h =>
    change P3 D x (L.map Prod.fst, b, t) = true at h
    intro Z4
    unfold P3 at h
    cases he : nth D x with
    | none => rw [he] at h; cases h
    | some e =>
      rw [he] at h
      have e1 := of_decide_eq_true h
      apply hD e (nth_mem D _ e he) e1
      rw [e1]
      show q9 z4 B9 T (g6 (L.map Prod.fst)).toFinset b t
      rw [J24]
      exact Z4
def e43 (H : Nat) : Nat := cond (Nat.blt (H % 8) 4) (H / 8) (H / 524288)
def E5 (TD : o1) (D : List I6) : List (List o1 × Nat × Nat) → Nat → Bool
 | [], _ => true
 | k :: x3, H => j5 TD D k.1 k.2.1 k.2.2 H && E5 TD D x3 (e43 H)
theorem O9 (TD : o1) (D : List I6) : ∀ (x3 : List (List o1 × Nat × Nat)) (H : Nat), E5 TD D x3 H = true →
    ∀ k ∈ x3, ∃ H', j5 TD D k.1 k.2.1 k.2.2 H' = true
  | [], _, _, k, hk => by simp at hk
  | k0 :: x3, H, h, k, hk => by
    simp only [E5, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hk with rfl | hk
    · exact ⟨_, h.1⟩
    · exact O9 TD D x3 _ h.2 k hk
theorem R7 : ∀ S : List Nat, (S.map mkD).map Prod.fst = S
 | [] => rfl
 | a :: l => congrArg (List.cons a) (R7 l)
def R3 : List o1 → List (List o1)
 | [] => [[]]
 | a :: l => R3 l ++ (R3 l).map (fun s => a :: s)
theorem N12 : ∀ L : List o1, (R3 L).map (List.map Prod.fst) = d2 (L.map Prod.fst)
  | [] => rfl
  | a :: l => by
    rw [List.map_cons]
    unfold R3 d2
    rw [← N12 l, List.map_append, List.map_map, List.map_map]
    rfl
theorem N1 : ∀ (L R : List o1), R ∈ R3 L → ∀ e ∈ R, e ∈ L
  | [], R, h, e, he => by
    simp only [R3, List.mem_singleton] at h
    subst h; simp at he
  | a :: l, R, h, e, he => by
    rcases List.mem_append.1 h with h | h
    · exact List.mem_cons_of_mem _ (N1 l R h e he)
    · obtain ⟨Y3, D4, rfl⟩ := List.mem_map.1 h
      rcases List.mem_cons.1 he with rfl | he
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (N1 l Y3 D4 e he)
def u8 : List o1 := p5.map mkD
def D7 (B : Nat) : List (List o1 × Nat × Nat) :=
 (R3 u8).flatMap (fun R => (List.range (B + 1)).map (fun t => (R, B - t, t)))
theorem U90 (B : Nat) : (D7 B).map (fun k => (k.1.map Prod.fst, k.2)) = z2 B := by
 unfold D7 z2
 rw [N0 _ _ (List.map Prod.fst) (fun R => (List.range (B + 1)).map (fun t => (R, B - t, t)))
  (fun R => by rw [List.map_map]; rfl), N12, u8, R7]
theorem r64 {B : Nat} {k : List o1 × Nat × Nat} (hk : k ∈ D7 B) : ∀ e ∈ k.1, Good e := by
 obtain ⟨R, R5, hk⟩ := List.mem_flatMap.1 hk
 obtain ⟨t, -, rfl⟩ := List.mem_map.1 hk
 intro e he
 obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (N1 _ R R5 e he)
 exact f0 (o5 w hw)
theorem o7 : ∀ (L R : List o1), R ∈ R3 L → R.Sublist L
  | [], R, h => by
    simp only [R3, List.mem_singleton] at h
    subst h; exact List.Sublist.slnil
  | a :: l, R, h => by
    rcases List.mem_append.1 h with h | h
    · exact (o7 l R h).cons a
    · obtain ⟨Y3, D4, rfl⟩ := List.mem_map.1 h
      exact (o7 l Y3 D4).cons_cons a
theorem z10 : p5.Nodup := by decide +kernel
theorem A45 {B : Nat} {k : List o1 × Nat × Nat} (hk : k ∈ D7 B) : (k.1.map Prod.fst).Nodup := by
 obtain ⟨R, R5, hk⟩ := List.mem_flatMap.1 hk
 obtain ⟨t, -, rfl⟩ := List.mem_map.1 hk
 have := (o7 _ R R5).map Prod.fst
 rw [u8, R7] at this
 exact z10.sublist this
end B7
namespace I1
open y4 K6 H5 B7
def S7 (x1 R8 : Nat) (e : o1) : Nat := Nat.land x1 (Nat.xor e.2.2.2.2 (Nat.land e.2.2.2.2 R8))
def Q0 (n b' B69 O39 X27 : Nat) : Bool := Nat.blt (b' + 1) (n + 1 - B69) || !(Nat.beq (Nat.land O39 X27) O39)
def l5 (L : List o1) (n b' l3 sd : Nat) (a d g : o1) : List (List o1 × Bool) :=
  [false, true].flatMap (fun b6 => [false, true].map (fun d9 =>
    (Q2 b6 d.1 (Q2 d9 a.1 L) ++ [g],
      Q0 n b' (q8 (!d9) + q8 (!b6)) (Nat.lor (cond d9 0 l3) (cond b6 0 sd)) g.2.2.2.2)))
def a7 (L : List o1) (n b' l3 sd : Nat) (a d : o1) (c : Bool) : List (List o1 × Bool) :=
 cond (e9 (L.map Prod.fst) (i2 c a.1 d.1)) [] (l5 L n b' l3 sd a d (M4 c a d))
def g7 (L : List o1) (n b' l3 sd : Nat) (a d : o1) : List (List o1 × Bool) :=
 a7 L n b' l3 sd a d false ++ a7 L n b' l3 sd a d true
def f6 (L : List o1) (n b' x1 R8 : Nat) : List (List o1 × Bool) :=
 (a5 L).flatMap (fun p => g7 L n b' (S7 x1 R8 p.1) (S7 x1 R8 p.2) p.1 p.2)
def X0 (t' b4 H6 : Nat) (z : o1) : Bool :=
 Nat.beq t' 0 && !(Nat.beq (Nat.land b4 (Nat.lor H6 (Nat.land z.2.1 z.2.2.2.2))) b4)
def z7 (L : List o1) (n b t' b4 H6 : Nat) (a : o1) : List (List o1 × Bool) :=
  cond (e9 (L.map Prod.fst) (a.1 ^^^ D5)) []
    [(Q2 false a.1 L ++ [r3 a], Nat.blt (b + 1) n || X0 t' b4 H6 (r3 a)),
     (L ++ [r3 a], Nat.blt (b + 1) (n + 1) || X0 t' b4 H6 (r3 a))]
def f4 (L : List o1) (n b t' b4 H6 : Nat) : List (List o1 × Bool) := L.flatMap (z7 L n b t' b4 H6)
def m5 (L : List o1) (n b t x1 R8 b4 H6 : Nat) : List (List o1 × Nat × Nat × Bool) :=
  (match t with
    | 0 => []
    | t' + 1 => (f4 L n b t' b4 H6).map (fun c => (c.1, b, t', c.2))) ++
  (match b with
    | 0 => []
    | b' + 1 => (f6 L n b' x1 R8).map (fun c => (c.1, b', t, c.2)))
theorem G0 {α β γ : Type} (F : α → List β) (G : β → γ) (F' : α → List γ)
    (h : ∀ a, (F a).map G = F' a) : ∀ l : List α, (l.flatMap F).map G = l.flatMap F'
  | [] => rfl
  | a :: l => by
    simp only [List.flatMap_cons, List.map_append, h, G0 F G F' h l]
theorem d89 (L : List o1) (n b' l3 sd : Nat) (a d g : o1) :
  (l5 L n b' l3 sd a d g).map Prod.fst = X2 L a d g := rfl
theorem d52 (L : List o1) (n b' l3 sd : Nat) (a d : o1) (c : Bool) :
  (a7 L n b' l3 sd a d c).map Prod.fst = r7 L a d c := by
 unfold a7 r7
 cases e9 (L.map Prod.fst) (i2 c a.1 d.1)
 ·exact d89 L n b' l3 sd a d _
 ·rfl
theorem b27 (L : List o1) (n b' x1 R8 : Nat) : (f6 L n b' x1 R8).map Prod.fst = S3 L := by
 unfold f6 S3
 exact G0 _ _ _ (fun p => by rw [g7, List.map_append, d52, d52]) _
theorem l43 (L : List o1) (n b t' b4 H6 : Nat) (a : o1) :
  (z7 L n b t' b4 H6 a).map Prod.fst = O5 L a := by
 unfold z7 O5
 cases e9 (L.map Prod.fst) (a.1 ^^^ D5) <;> rfl
theorem m25 (L : List o1) (n b t' b4 H6 : Nat) : (f4 L n b t' b4 H6).map Prod.fst = F5 L :=
 G0 _ _ _ (l43 L n b t' b4 H6) L
theorem a27 (L : List o1) (n b t x1 R8 b4 H6 : Nat) :
    (m5 L n b t x1 R8 b4 H6).map (fun k => (k.1, k.2.1, k.2.2.1)) = o0 L b t := by
  unfold m5 o0
  rw [List.map_append]
  congr 1
  · cases t with
    | zero => rfl
    | succ t' =>
      show List.map _ (List.map (fun c => (c.1, b, t', c.2)) (f4 L n b t' b4 H6)) =
        List.map (fun c => (c, b, t')) (F5 L)
      rw [← m25 L n b t' b4 H6, List.map_map, List.map_map]
      rfl
  · cases b with
    | zero => rfl
    | succ b' =>
      show List.map _ (List.map (fun c => (c.1, b', t, c.2)) (f6 L n b' x1 R8)) =
        List.map (fun c => (c, b', t)) (S3 L)
      rw [← b27 L n b' x1 R8, List.map_map, List.map_map]
      rfl
theorem O40 (w : Nat) : ∀ L : List o1, (L.map Prod.fst).Nodup →
    L.length ≤ (L.filter (fun e => !(Nat.beq e.1 w))).length + 1
  | [], _ => by simp
  | e :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    have I0 := O40 w l h.2
    rw [List.filter_cons]
    by_cases hw : e.1 = w
    · have n9 : ∀ x ∈ l, (!(Nat.beq x.1 w)) = true := by
        intro x hx
        rw [Y9]
        simp only [bne_iff_ne, ne_eq]
        intro p4
        exact h.1 (by rw [hw, ← p4]; exact List.mem_map.2 ⟨x, hx, rfl⟩)
      have hb : ¬ ((!(Nat.beq e.1 w)) = true) := by rw [Y9, hw]; simp
      rw [if_neg hb, List.filter_eq_self.2 n9, List.length_cons]
    · have hb : (!(Nat.beq e.1 w)) = true := by rw [Y9]; simpa using hw
      rw [if_pos hb, List.length_cons, List.length_cons]
      omega
theorem T3 (k : Bool) (w : Nat) (L : List o1) (h : (L.map Prod.fst).Nodup) :
  L.length ≤ (Q2 k w L).length + q8 (!k) := by
 cases k
 ·exact O40 w L h
 ·simp [Q2, q8]
theorem Q95 (k : Bool) (w : Nat) (L : List o1) (h : (L.map Prod.fst).Nodup) : ((Q2 k w L).map Prod.fst).Nodup := by
 rw [W6]
 exact h.sublist (m2 _ _ _)
theorem a85 {w : Nat} {L : List o1} {e : o1} (h : e ∈ Q2 false w L) : e ∈ L ∧ e.1 ≠ w := by
 have h' := List.mem_filter.1 h
 refine ⟨h'.1, ?_⟩
 have h2 := h'.2
 rw [Y9] at h2
 simpa using h2
theorem g80 (i : Nat) : ∀ l : List o1, (b9 l).testBit i = true → ∃ u ∈ l, u.2.2.2.2.testBit i = true
  | [], h => by simp [b9] at h
  | v :: l, h => by
    rw [b9, O4] at h
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact ⟨v, List.mem_cons_self .., h⟩
    · obtain ⟨u, hu, h2⟩ := g80 i l h
      exact ⟨u, List.mem_cons_of_mem _ hu, h2⟩
theorem u87 {TD : o1} {L d1 : List o1} {a g : o1} {i : Nat} (J3 : (L.map Prod.fst).Nodup) (ha : a ∈ L)
  (hs : (S7 TD.2.2.2.2 (acc L 0 0).2 a).testBit i = true) (hg : g.2.2.2.2.testBit i = false)
  (i6 : ∀ e ∈ d1, e = g ∨ (e ∈ L ∧ e.1 ≠ a.1)) : G8 TD (b9 d1) = true := by
 unfold S7 at hs
 rw [i9, N6, i9] at hs
 have C8 : TD.2.2.2.2.testBit i = true := by
  revert hs; cases TD.2.2.2.2.testBit i <;> simp
 have q5 : a.2.2.2.2.testBit i = true := by
  revert hs; cases a.2.2.2.2.testBit i <;> simp
 have hC : (acc L 0 0).2.testBit i = false := by
  revert hs; rw [q5]; cases (acc L 0 0).2.testBit i <;> simp
 have p8 : (b9 d1).testBit i = false := by
  cases L8 : (b9 d1).testBit i
  ·rfl
  ·obtain ⟨u, hu, f5⟩ := g80 i d1 L8
   rcases i6 u hu with rfl | ⟨K9, g5⟩
   ·rw [hg] at f5; exact absurd f5 Bool.noConfusion
   ·have F13 : u ≠ a := fun h => g5 (by rw [h])
    rw [K8 i L 0 0 u a K9 ha F13 f5 q5] at hC
    exact absurd hC Bool.noConfusion
 unfold G8
 cases hb : Nat.beq (Nat.land TD.2.2.2.2 (b9 d1)) TD.2.2.2.2
 ·rfl
 ·have he := Nat.eq_of_beq_eq_true hb
  have Y0 : (Nat.land TD.2.2.2.2 (b9 d1)).testBit i = TD.2.2.2.2.testBit i := by rw [he]
  rw [i9, C8, p8] at Y0
  exact absurd Y0 (by decide)
theorem n95 {TD : o1} {L : List o1} {a d g : o1} {b' : Nat} (J3 : (L.map Prod.fst).Nodup)
  (ha : a ∈ L) (hd : d ∈ L) {c : List o1 × Bool}
  (hc : c ∈ l5 L L.length b' (S7 TD.2.2.2.2 (acc L 0 0).2 a) (S7 TD.2.2.2.2 (acc L 0 0).2 d) a d g)
  (hf : c.2 = true) : E9 c.1 b' = true ∨ G8 TD (b9 c.1) = true := by
 obtain ⟨b6, -, hc⟩ := List.mem_flatMap.1 hc
 obtain ⟨d9, -, rfl⟩ := List.mem_map.1 hc
 simp only [Q0, Bool.or_eq_true] at hf
 rcases hf with hf | hf
 ·left
  show Nat.blt (b' + 1) (Q2 b6 d.1 (Q2 d9 a.1 L) ++ [g]).length = true
  rw [Nat.blt_eq] at hf ⊢
  have h1 := T3 d9 a.1 L J3
  have h2 := T3 b6 d.1 (Q2 d9 a.1 L) (Q95 d9 a.1 L J3)
  rw [List.length_append, List.length_singleton]
  omega
 ·right
  rw [Bool.not_eq_true'] at hf
  obtain ⟨i, h1, h2⟩ := f1 hf
  rw [O4] at h1
  rcases Bool.or_eq_true_iff.1 h1 with h1 | h1
  ·cases d9
   ·refine u87 J3 ha h1 h2 ?_
    intro e he
    rcases List.mem_append.1 he with he | he
    ·exact Or.inr (a85 (V1 he))
    ·exact Or.inl (List.mem_singleton.1 he)
   ·simp at h1
  ·cases b6
   ·refine u87 J3 hd h1 h2 ?_
    intro e he
    rcases List.mem_append.1 he with he | he
    ·have := a85 he
     exact Or.inr ⟨V1 this.1, this.2⟩
    ·exact Or.inl (List.mem_singleton.1 he)
   ·simp at h1
theorem s67 {TD : o1} {L : List o1} {b' : Nat} (J3 : (L.map Prod.fst).Nodup) {c : List o1 × Bool}
  (hc : c ∈ f6 L L.length b' TD.2.2.2.2 (acc L 0 0).2) (hf : c.2 = true) :
  E9 c.1 b' = true ∨ G8 TD (b9 c.1) = true := by
 obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
 have h2 := d7 L p hp
 have key : ∀ cc, c ∈ a7 L L.length b' (S7 TD.2.2.2.2 (acc L 0 0).2 p.1) (S7 TD.2.2.2.2 (acc L 0 0).2 p.2)
   p.1 p.2 cc → E9 c.1 b' = true ∨ G8 TD (b9 c.1) = true := by
  intro cc hc
  unfold a7 at hc
  cases hb : e9 (L.map Prod.fst) (i2 cc p.1.1 p.2.1)
  ·rw [hb] at hc
   exact n95 J3 h2.1 h2.2 hc hf
  ·rw [hb] at hc
   simp at hc
 rcases List.mem_append.1 hc with hc | hc
 ·exact key false hc
 ·exact key true hc
theorem n76 (i : Nat) : ∀ (l : List o1) (a : Nat), (nl l a).testBit i = true →
    a.testBit i = true ∨ ∃ u ∈ l, (Nat.land u.2.1 u.2.2.2.2).testBit i = true
  | [], _, h => Or.inl h
  | v :: l, a, h => by
    rcases n76 i l _ h with h | ⟨u, hu, h⟩
    · rw [O4] at h
      rcases Bool.or_eq_true_iff.1 h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨v, List.mem_cons_self .., h⟩
    · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, h⟩
theorem E87 {TD : o1} {L d1 : List o1} {z : o1} {t' : Nat}
  (i6 : ∀ e ∈ d1, e ∈ L ∨ e = z)
  (h : X0 t' (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0) z = true) : L9 TD d1 t' = true := by
 unfold X0 at h
 rw [Bool.and_eq_true, Bool.not_eq_true'] at h
 obtain ⟨t5, h⟩ := h
 obtain ⟨i, h1, h2⟩ := f1 h
 rw [O4, Bool.or_eq_false_iff] at h2
 have p8 : (nl d1 0).testBit i = false := by
  cases L8 : (nl d1 0).testBit i
  ·rfl
  ·rcases n76 i d1 0 L8 with L3 | ⟨u, hu, f5⟩
   ·simp at L3
   ·rcases i6 u hu with K9 | rfl
    ·rw [S5 i L 0 u K9 f5] at h2
     exact absurd h2.1 Bool.noConfusion
    ·rw [f5] at h2
     exact absurd h2.2 Bool.noConfusion
 unfold L9 R9
 rw [t5, Bool.true_and]
 cases hb : Nat.beq (Nat.land (Nat.land TD.2.1 TD.2.2.2.2) (nl d1 0)) (Nat.land TD.2.1 TD.2.2.2.2)
 ·rfl
 ·have he := Nat.eq_of_beq_eq_true hb
  have Y0 : (Nat.land (Nat.land TD.2.1 TD.2.2.2.2) (nl d1 0)).testBit i =
    (Nat.land TD.2.1 TD.2.2.2.2).testBit i := by rw [he]
  rw [i9 (Nat.land TD.2.1 TD.2.2.2.2), h1, p8] at Y0
  exact absurd Y0 (by decide)
theorem M35 {TD : o1} {L : List o1} {b t' : Nat} (J3 : (L.map Prod.fst).Nodup) {c : List o1 × Bool}
  (hc : c ∈ f4 L L.length b t' (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0)) (hf : c.2 = true) :
  E9 c.1 b = true ∨ L9 TD c.1 t' = true := by
 obtain ⟨a, -, hc⟩ := List.mem_flatMap.1 hc
 unfold z7 at hc
 cases hb : e9 (L.map Prod.fst) (a.1 ^^^ D5)
 ·rw [hb] at hc
  simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl
  ·change (Nat.blt (b + 1) L.length || X0 t' _ (nl L 0) (r3 a)) = true at hf
   rw [Bool.or_eq_true] at hf
   rcases hf with hf | hf
   ·left
    show Nat.blt (b + 1) (Q2 false a.1 L ++ [r3 a]).length = true
    rw [Nat.blt_eq] at hf ⊢
    have h1 := T3 false a.1 L J3
    simp only [q8, Bool.not_false] at h1
    rw [List.length_append, List.length_singleton]
    omega
   ·right
    refine E87 ?_ hf
    intro e he
    rcases List.mem_append.1 he with he | he
    ·exact Or.inl (V1 he)
    ·exact Or.inr (List.mem_singleton.1 he)
  ·change (Nat.blt (b + 1) (L.length + 1) || X0 t' _ (nl L 0) (r3 a)) = true at hf
   rw [Bool.or_eq_true] at hf
   rcases hf with hf | hf
   ·left
    show Nat.blt (b + 1) (L ++ [r3 a]).length = true
    rw [List.length_append, List.length_singleton]
    exact hf
   ·right
    refine E87 ?_ hf
    intro e he
    rcases List.mem_append.1 he with he | he
    ·exact Or.inl he
    ·exact Or.inr (List.mem_singleton.1 he)
 ·rw [hb] at hc
  simp at hc
theorem t47 {TD : o1} {L : List o1} {b t : Nat} (J3 : (L.map Prod.fst).Nodup)
    {k : List o1 × Nat × Nat × Bool}
    (hk : k ∈ m5 L L.length b t TD.2.2.2.2 (acc L 0 0).2 (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0))
    (hf : k.2.2.2 = true) :
    E9 k.1 k.2.1 = true ∨ G8 TD (b9 k.1) = true ∨ L9 TD k.1 k.2.2.1 = true := by
  unfold m5 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      rcases M35 J3 hc hf with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      rcases s67 J3 hc hf with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
def o4 {α : Type} : List α → Nat → Option α
 | [], _ => none
 | e :: _, 0 => some e
 | _ :: l, n + 1 => o4 l n
theorem q6 {α : Type} : ∀ (l : List α) (n : Nat) (e : α), o4 l n = some e → e ∈ l
  | [], _, _, h => by simp [o4] at h
  | x :: l, 0, e, h => by
      simp only [o4, Option.some.injEq] at h
      subst h; exact List.mem_cons_self ..
  | x :: l, n + 1, e, h => List.mem_cons_of_mem _ (q6 l n e h)
def B4 (T6 : List (List (List I6))) (x : Nat) : Option I6 :=
  match o4 T6 (x / 128) with
  | some D2 =>
    match o4 D2 (x / 8 % 16) with
    | some C6 => o4 C6 (x % 8)
    | none => none
  | none => none
theorem a98 (T6 : List (List (List I6))) (x : Nat) (e : I6) (h : B4 T6 x = some e) :
  ∃ D2 ∈ T6, ∃ C6 ∈ D2, e ∈ C6 := by
 unfold B4 at h
 split at h
 ·rename_i D2 h2
  split at h
  ·rename_i C6 h1
   exact ⟨D2, q6 _ _ _ h2, C6, q6 _ _ _ h1, q6 _ _ _ h⟩
  ·cases h
 ·cases h
def B6 : List Nat → List Nat → Bool
 | [], [] => true
 | a :: l, b :: m => Nat.beq a b && B6 l m
 | _, _ => false
theorem A10 : ∀ (l m : List Nat), B6 l m = true → l = m
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [B6] at h
  | _ :: _, [], h => by simp [B6] at h
  | a :: l, b :: m, h => by
    simp only [B6, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, A10 l m h.2]
def n6 (e k : I6) : Bool := B6 e.1 k.1 && Nat.beq e.2.1 k.2.1 && Nat.beq e.2.2 k.2.2
theorem T61 {e k : I6} (h : n6 e k = true) : e = k := by
 obtain ⟨S, b, t⟩ := e
 obtain ⟨S', b', t'⟩ := k
 simp only [n6, Bool.and_eq_true] at h
 rw [A10 _ _ h.1.1, Nat.eq_of_beq_eq_true h.1.2, Nat.eq_of_beq_eq_true h.2]
def s0 (T6 : List (List (List I6))) (i : Nat) (k : I6) : Bool :=
 match B4 T6 i with
 | some e => n6 e (g6 k.1, k.2.1, k.2.2)
 | none => false
def f3 (TD : o1) (T6 : List (List (List I6))) (L : List o1) (b t c x : Nat) : Bool :=
 match c with
 | 0 => G8 TD (b9 L)
 | 1 => E9 L b
 | 2 => L9 TD L t
 | 3 => n4 TD L t
 | 4 => H9 TD L b false x
 | 5 => H9 TD L b true x
 | _ => s0 T6 x (L.map Prod.fst, b, t)
def C5 {α : Type} (X : List (List (List α))) : List α := (X.map List.flatten).flatten
def G4 (X : List (List (List (I6 × Nat)))) : List (List (List I6)) := X.map (List.map (List.map Prod.fst))
theorem n68 {α : Type} {X : List (List (List α))} {e : α} : e ∈ C5 X ↔ ∃ R8 ∈ X, ∃ f9 ∈ R8, e ∈ f9 := by
 unfold C5
 rw [List.mem_flatten]
 constructor
 ·rintro ⟨l, i5, he⟩
  obtain ⟨R8, x2, rfl⟩ := List.mem_map.1 i5
  obtain ⟨f9, W5, d10⟩ := List.mem_flatten.1 he
  exact ⟨R8, x2, f9, W5, d10⟩
 ·rintro ⟨R8, x2, f9, W5, he⟩
  exact ⟨R8.flatten, List.mem_map.2 ⟨R8, x2, rfl⟩, List.mem_flatten.2 ⟨f9, W5, he⟩⟩
theorem a26 {X : List (List (List (I6 × Nat)))} {e : I6} (h : ∃ D2 ∈ G4 X, ∃ C6 ∈ D2, e ∈ C6) :
  e ∈ (C5 X).map Prod.fst := by
 obtain ⟨D2, p77, C6, M93, he⟩ := h
 obtain ⟨R8, x2, rfl⟩ := List.mem_map.1 p77
 obtain ⟨f9, W5, rfl⟩ := List.mem_map.1 M93
 obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
 exact List.mem_map.2 ⟨p, n68.2 ⟨R8, x2, f9, W5, hp⟩, rfl⟩
theorem o23 {α : Type} (p : α → Bool) (X : List (List (List α)))
  (h : X.all (fun R8 => R8.all (fun f9 => f9.all p)) = true) : (C5 X).all p = true := by
 rw [List.all_eq_true] at h ⊢
 intro e he
 obtain ⟨R8, x2, f9, W5, he⟩ := n68.1 he
 have h2 := List.all_eq_true.1 (h R8 x2) f9 W5
 exact List.all_eq_true.1 h2 e he
def U58 (W : List (List (List Nat))) (i : Nat) : Nat :=
  match o4 W (i / 64) with
  | some a =>
    match o4 a (i / 8 % 8) with
    | some b => (o4 b (i % 8)).getD 0
    | none => 0
  | none => 0
def M9 (W : List (List (List Nat))) (w : Nat) : Nat → Nat → List Nat
 | 0, _ => []
 | n + 1, v => U58 W (v % 2 ^ w) :: M9 W w n (v / 2 ^ w)
def M56 (W : List (List (List Nat))) (w : Nat) (l : List Nat) : List (I6 × Nat) :=
 l.map (fun e => ((M9 W w (e % 16) (e / 4096), e / 16 % 16, e / 256 % 16), e / 2 ^ (12 + w * (e % 16))))
theorem N48 {T : Nat} {TD : o1} {T6 : List (List (List I6))} {L : List o1} {b t c x : Nat} (C8 : TD.1 = T)
    (U0 : Good TD) (hL : ∀ e ∈ L, Good e) (J3 : (L.map Prod.fst).Nodup)
    (hD : ∀ e, (∃ D2 ∈ T6, ∃ C6 ∈ D2, e ∈ C6) → e = (g6 (L.map Prod.fst), b, t) → ¬ t4 T e.1 e.2.1 e.2.2)
    (h : f3 TD T6 L b t c x = true) : ¬ t4 T (L.map Prod.fst) b t := by
  match c, h with
  | 0, h => exact W0 B9 b t C8 U0 hL h
  | 1, h => exact U3 B9 b t J3 h
  | 2, h => exact p9 B9 b t C8 U0 hL h
  | 3, h => exact m73 B9 b t C8 U0 hL h
  | 4, h => exact Z7 B9 t C8 U0 hL J3 h
  | 5, h => exact Z7 B9 t C8 U0 hL J3 h
  | n + 6, h =>
    change s0 T6 x (L.map Prod.fst, b, t) = true at h
    intro Z4
    unfold s0 at h
    cases he : B4 T6 x with
    | none => rw [he] at h; cases h
    | some e =>
      rw [he] at h
      have e1 := T61 h
      apply hD e (a98 T6 _ e he) e1
      rw [e1]
      show q9 z4 B9 T (g6 (L.map Prod.fst)).toFinset b t
      rw [J24]
      exact Z4
def m97 (O2 n H : Nat) : Nat :=
 cond (Nat.blt (H % 8) 4) (H / 8) (cond (Nat.blt (H % 8) 6) (H / 2 ^ (3 + n)) (H / 2 ^ (3 + O2)))
end I1
namespace u5
open y4 K6 H5 B7 I1
def Y8 (W : List (List (List Nat))) (w : Nat) : Nat → Nat → List (I6 × Nat)
  | 0, _ => []
  | k + 1, v =>
    (fun e : Nat => ((M9 W w (e % 16) (e / 4096), e / 16 % 16, e / 256 % 16), e / 2 ^ (12 + w * (e % 16))))
      (v / 2 ^ 16 % 2 ^ (v % 2 ^ 16)) :: Y8 W w k (v / 2 ^ (16 + v % 2 ^ 16))
def M0 (o : Option Nat) (f : Nat → Option Nat) : Option Nat :=
 match o with
 | none => none
 | some h => f h
theorem j0 {o : Option Nat} {f : Nat → Option Nat} {r : Nat} (h : M0 o f = some r) :
  ∃ x, o = some x ∧ f x = some r := by
 cases o with
 | none => cases h
 | some x => exact ⟨x, rfl, h⟩
def X8 (TD : o1) (T6 : List (List (List I6))) (O2 m : Nat) (L : List o1) (b t H : Nat) : Bool :=
 f3 TD T6 L b t (H % 8) (cond (Nat.blt (H % 8) 6) (H / 8 % 2 ^ m) (H / 8 % 2 ^ O2))
def W8 (TD : o1) (T6 : List (List (List I6))) (O2 : Nat) (S : List Nat) (g : Nat) (L : List o1) (m b t : Nat)
    (f : Bool) (H : Nat) : Option Nat :=
  cond f (some H) (cond (e9 S g) (some H) (cond (X8 TD T6 O2 m L b t H) (some (m97 O2 m H)) none))
theorem V11 {TD : o1} {T6 : List (List (List I6))} {O2 : Nat} {S : List Nat} {g : Nat} {L : List o1}
  {m b t : Nat} {f : Bool} {H r : Nat} (h : W8 TD T6 O2 S g L m b t f H = some r) :
  f = true ∨ e9 S g = true ∨ ∃ c x, f3 TD T6 L b t c x = true := by
 cases f
 ·cases hb : e9 S g
  ·cases hk : X8 TD T6 O2 m L b t H
   ·unfold W8 at h
    rw [hb, hk] at h
    cases h
   ·exact Or.inr (Or.inr ⟨_, _, hk⟩)
  ·exact Or.inr (Or.inl rfl)
 ·exact Or.inl rfl
theorem L51 {f b : Bool} {P : Prop} (hb : b = false) (e : f = true ∨ b = true ∨ P) : f = true ∨ P := by
 rcases e with e | e | e
 ·exact Or.inl e
 ·rw [hb] at e; cases e
 ·exact Or.inr e
def C4 (L : List o1) (a d g : o1) (d9 b6 : Bool) : List o1 := Q2 b6 d.1 (Q2 d9 a.1 L) ++ [g]
def z6 (n b' l3 sd : Nat) (g : o1) (d9 b6 : Bool) : Bool :=
 Q0 n b' (q8 (!d9) + q8 (!b6)) (Nat.lor (cond d9 0 l3) (cond b6 0 sd)) g.2.2.2.2
def A9 (TD : o1) (T6 : List (List (List I6))) (O2 : Nat) (L : List o1) (n b t' b4 H6 : Nat) :
    List o1 → Nat → Option Nat
  | [], H => some H
  | a :: l, H =>
    M0 (W8 TD T6 O2 (L.map Prod.fst) (a.1 ^^^ D5) (Q2 false a.1 L ++ [r3 a]) n b t'
        (Nat.blt (b + 1) n || X0 t' b4 H6 (r3 a)) H) fun H1 =>
    M0 (W8 TD T6 O2 (L.map Prod.fst) (a.1 ^^^ D5) (L ++ [r3 a]) (n + 1) b t'
        (Nat.blt (b + 1) (n + 1) || X0 t' b4 H6 (r3 a)) H1) fun H2 =>
    A9 TD T6 O2 L n b t' b4 H6 l H2
theorem e38 {TD : o1} {T6 : List (List (List I6))} {O2 : Nat} {L : List o1} {n b t' b4 H6 : Nat} :
    ∀ (l : List o1) (H r : Nat), A9 TD T6 O2 L n b t' b4 H6 l H = some r →
    ∀ a ∈ l, ∀ k ∈ z7 L n b t' b4 H6 a, k.2 = true ∨ ∃ cc x, f3 TD T6 k.1 b t' cc x = true
  | [], _, _, _, a, ha, _, _ => by simp at ha
  | a0 :: l, H, r, h, a, ha, k, hk => by
    unfold A9 at h
    obtain ⟨H1, h1, h⟩ := j0 h
    obtain ⟨H2, h2, Y0⟩ := j0 h
    rcases List.mem_cons.1 ha with rfl | ha
    · unfold z7 at hk
      cases hb : e9 (L.map Prod.fst) (a.1 ^^^ D5)
      · rw [hb] at hk
        simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hk
        rcases hk with rfl | rfl
        · exact L51 hb (V11 h1)
        · exact L51 hb (V11 h2)
      · rw [hb] at hk
        simp at hk
    · exact e38 l H2 r Y0 a ha k hk
theorem m18 {o : Option Nat} (h : o.isSome = true) : ∃ r, o = some r := by
 cases o with
 | none => cases h
 | some r => exact ⟨r, rfl⟩
def G1 (x k m : Nat) : Nat := Nat.lor (Nat.land x m) (Nat.shiftLeft (Nat.xor x (Nat.land x m)) k)
theorem a88 (x k m p : Nat) : (G1 x k m).testBit p = true ↔
  (x.testBit p = true ∧ m.testBit p = true) ∨ (k ≤ p ∧ x.testBit (p - k) = true ∧ m.testBit (p - k) = false) := by
 unfold G1
 rw [O4, i9, T7, N6, i9]
 cases x.testBit p <;> cases m.testBit p <;> cases x.testBit (p - k) <;> cases m.testBit (p - k) <;> simp
def j1 (g w x : Nat) : Prop :=
 ∀ p, x.testBit p = true ↔ (p < 4096 ∧ p % (64 * g) < g ∧ w.testBit (g * (p / (64 * g)) + p % (64 * g)) = true)
theorem B8 {g h w x m : Nat} (hx : j1 g w x) (hm : ∀ p, m.testBit p = true ↔ (p < 4096 ∧ p % (64 * g) < h))
    (g68 : h < g)
    (F55 : ∀ p, p < 4096 → p % (64 * g) < h →
      p % (64 * h) < h ∧ h * (p / (64 * h)) + p % (64 * h) = g * (p / (64 * g)) + p % (64 * g))
    (l45 : ∀ p, p < 4096 → p % (64 * h) < h → ¬ p % (64 * g) < h →
      63 * h ≤ p ∧ (p - 63 * h) % (64 * g) < g ∧ h ≤ (p - 63 * h) % (64 * g) ∧
      g * ((p - 63 * h) / (64 * g)) + (p - 63 * h) % (64 * g) = h * (p / (64 * h)) + p % (64 * h))
    (h68 : ∀ p, 63 * h ≤ p → p - 63 * h < 4096 → (p - 63 * h) % (64 * g) < g → ¬ (p - 63 * h) % (64 * g) < h →
      p < 4096 ∧ p % (64 * h) < h ∧
      g * ((p - 63 * h) / (64 * g)) + (p - 63 * h) % (64 * g) = h * (p / (64 * h)) + p % (64 * h)) :
    j1 h w (G1 x (63 * h) m) := by
  intro p
  have T94 : m.testBit (p - 63 * h) = false ↔ ¬ (p - 63 * h < 4096 ∧ (p - 63 * h) % (64 * g) < h) := by
    rw [← hm]; simp
  rw [a88, hx p, hx (p - 63 * h), hm p, T94]
  constructor
  · rintro (⟨⟨h1, -, Y0⟩, -, h5⟩ | ⟨L3, ⟨h1, h2, Y0⟩, M5⟩)
    · obtain ⟨e1, e2⟩ := F55 p h1 h5
      exact ⟨h1, e1, by rw [e2]; exact Y0⟩
    · have u4 : ¬ (p - 63 * h) % (64 * g) < h := fun B2 => M5 ⟨h1, B2⟩
      obtain ⟨e1, e2, d8⟩ := h68 p L3 h1 h2 u4
      exact ⟨e1, e2, by rw [← d8]; exact Y0⟩
  · rintro ⟨h1, h2, Y0⟩
    by_cases c : p % (64 * g) < h
    · obtain ⟨-, e2⟩ := F55 p h1 c
      exact Or.inl ⟨⟨h1, by omega, by rw [← e2]; exact Y0⟩, h1, c⟩
    · obtain ⟨e1, e2, d8, k9⟩ := l45 p h1 h2 c
      exact Or.inr ⟨e1, ⟨by omega, e2, by rw [k9]; exact Y0⟩, fun B2 => absurd B2.2 (by omega)⟩
def J6 (G h : Nat) : Nat → Nat
 | 0 => 0
 | n + 1 => Nat.lor (2 ^ h - 1) (Nat.shiftLeft (J6 G h n) G)
theorem p6 (G h : Nat) (B2 : h ≤ G) : ∀ n p, (J6 G h n).testBit p = true ↔ (p < G * n ∧ p % G < h)
  | 0, p => by simp [J6]
  | n + 1, p => by
    rw [J6, O4, T7, Nat.testBit_two_pow_sub_one, Nat.mul_succ]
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
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, p6 G h B2 n (p - G)]
      constructor
      · rintro (h1 | ⟨-, h2, Y0⟩)
        · omega
        · exact ⟨by omega, Y0⟩
      · rintro ⟨h1, h2⟩; exact Or.inr ⟨by omega, by omega, h2⟩
theorem e12 : ∀ p, (J6 4096 32 1).testBit p = true ↔ (p < 4096 ∧ p % (64 * 64) < 32) :=
 p6 4096 32 (by decide) 1
theorem c19 : ∀ p, (J6 2048 16 2).testBit p = true ↔ (p < 4096 ∧ p % (64 * 32) < 16) :=
 p6 2048 16 (by decide) 2
theorem k63 : ∀ p, (J6 1024 8 4).testBit p = true ↔ (p < 4096 ∧ p % (64 * 16) < 8) :=
 p6 1024 8 (by decide) 4
theorem A21 : ∀ p, (J6 512 4 8).testBit p = true ↔ (p < 4096 ∧ p % (64 * 8) < 4) :=
 p6 512 4 (by decide) 8
theorem i97 : ∀ p, (J6 256 2 16).testBit p = true ↔ (p < 4096 ∧ p % (64 * 4) < 2) :=
 p6 256 2 (by decide) 16
theorem I99 : ∀ p, (J6 128 1 32).testBit p = true ↔ (p < 4096 ∧ p % (64 * 2) < 1) :=
 p6 128 1 (by decide) 32
def F6 (w : Nat) : Nat :=
 G1 (G1 (G1 (G1 (G1 (G1 w (63 * 32) (J6 4096 32 1)) (63 * 16) (J6 2048 16 2)) (63 * 8) (J6 1024 8 4))
  (63 * 4) (J6 512 4 8)) (63 * 2) (J6 256 2 16)) (63 * 1) (J6 128 1 32)
theorem t91 {w : Nat} (hw : w < 2 ^ 64) : F6 w = D6 w := by
 have L3 : j1 64 w w := by
  intro p
  by_cases hp : p < 64
  ·rw [show 64 * (p / (64 * 64)) + p % (64 * 64) = p by omega]
   exact ⟨fun h => ⟨by omega, by omega, h⟩, fun h => h.2.2⟩
  ·rw [Z10 hw (by omega)]
   simp only [Bool.false_eq_true, false_iff]
   rintro ⟨h1, h2, -⟩
   omega
 have h1 := B8 L3 e12 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have h2 := B8 h1 c19 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have Y0 := B8 h2 k63 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have M5 := B8 Y0 A21 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have h5 := B8 M5 i97 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have u4 := B8 h5 I99 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 apply Nat.eq_of_testBit_eq
 intro p
 apply Bool.eq_iff_iff.2
 unfold F6
 rw [u4 p, p7]
 simp only [Bool.and_eq_true, decide_eq_true_eq]
 constructor
 ·rintro ⟨s9, w1, m8⟩
  exact ⟨⟨s9, by omega⟩, by rw [show p / 64 = 1 * (p / (64 * 1)) + p % (64 * 1) by omega]; exact m8⟩
 ·rintro ⟨⟨s9, w1⟩, m8⟩
  exact ⟨s9, by omega, by rw [show 1 * (p / (64 * 1)) + p % (64 * 1) = p / 64 by omega]; exact m8⟩
def v55 (w : Nat) : o1 := c7 w (F6 w)
theorem R30 : ∀ (S : List Nat), (∀ w ∈ S, w < 2 ^ 64) → S.map v55 = S.map mkD
  | [], _ => rfl
  | w :: S, h => by
    rw [List.map_cons, List.map_cons, R30 S (fun v hv => h v (List.mem_cons_of_mem _ hv))]
    show c7 w (F6 w) :: _ = c7 w (D6 w) :: _
    rw [t91 (h w (List.mem_cons_self ..))]
end u5
namespace u5
open y4 K6 H5 B7 I1
def Sub (x y : Nat) : Prop := ∀ i, x.testBit i = true → y.testBit i = true
section Y25
variable {T : Nat} {TD : o1} {L : List o1}
theorem d0 (C8 : TD.1 = T) (U0 : Good TD) (hL : ∀ e ∈ L, Good e) {R8 : Nat} (x2 : Sub (acc L 0 0).2 R8)
  {e : o1} (he : e ∈ L) {p : Nat} (h : (N9 TD e R8).testBit p = true) :
  p < 4096 ∧ p % 64 = 0 ∧ ∀ hp : p / 64 < 64, b7 z4 (C2 T) (L.map Prod.fst).toFinset e.1 ⟨p / 64, hp⟩ := by
 unfold N9 l0 at h
 simp only [i9, R1, Bool.and_eq_true, decide_eq_true_eq] at h
 obtain ⟨h1, hp1, hp2⟩ := h
 refine ⟨hp1, hp2, fun hp => ?_⟩
 obtain ⟨j, hj, L6⟩ := (Z3 _ _).1 h1
 simp only [N6, i9] at L6
 have e1 : (p + j) / 64 = p / 64 := by omega
 have e2 : (p + j) % 64 = j := by omega
 have hu : TD.2.2.2.2.testBit (p + j) = true ∧ e.2.2.2.2.testBit (p + j) = true ∧
   R8.testBit (p + j) = false := by
  revert L6
  cases TD.2.2.2.2.testBit (p + j) <;> cases e.2.2.2.2.testBit (p + j) <;>
   cases R8.testBit (p + j) <;> simp
 obtain ⟨Q7, z0, N2⟩ := hu
 rw [A4 U0, e1, e2, C8] at Q7
 have D8 := (A4 (hL e he) _).1 z0
 rw [e1, e2] at D8
 refine ⟨⟨j, hj⟩, Q7.2, D8.2, fun v hv b8 => ?_⟩
 obtain ⟨e', V5, rfl⟩ := S6 hv
 show e'.1.testBit (p / 64) = e'.1.testBit j
 by_contra g5
 have Y0 : e'.2.2.2.2.testBit (p + j) = true := by
  rw [A4 (hL e' V5), e1, e2]; exact ⟨Q7.1, g5⟩
 have b1 : e' ≠ e := fun L3 => b8 (by rw [L3])
 have M5 := x2 _ (K8 (p + j) L 0 0 e' e V5 he b1 Y0 z0)
 rw [N2] at M5
 exact Bool.noConfusion M5
theorem M52 (C8 : TD.1 = T) (U0 : Good TD) (hL : ∀ e ∈ L, Good e) {R8 : Nat} (x2 : Sub (acc L 0 0).2 R8)
    {e e' : o1} (he : e ∈ L) (V5 : e' ∈ L)
    (g5 : e.1 ≠ e'.1) (h : pr (e, N9 TD e R8) (e', N9 TD e' R8) = true) :
    L4 z4 (C2 T) (L.map Prod.fst).toFinset e.1 e'.1 := by
  have key : ∀ f : o1, Good f → n5 (Nat.land (N9 TD e R8) (N9 TD e' R8)) f.2.2.2.1 = true →
      ∃ x y : Fin 64, b7 z4 (C2 T) (L.map Prod.fst).toFinset e.1 x ∧
        b7 z4 (C2 T) (L.map Prod.fst).toFinset e'.1 x ∧
        b7 z4 (C2 T) (L.map Prod.fst).toFinset e.1 y ∧
        b7 z4 (C2 T) (L.map Prod.fst).toFinset e'.1 y ∧ f.1.testBit x.val ≠ f.1.testBit y.val := by
    intro f hf hv
    obtain ⟨p, X1, h1, h2, Y0, M5⟩ := y5 hv
    rw [i9, Bool.and_eq_true] at h1 h2
    obtain ⟨s9, w1, m8⟩ := d0 C8 U0 hL x2 he h1.1
    obtain ⟨-, -, z3⟩ := d0 C8 U0 hL x2 V5 h1.2
    obtain ⟨v9, A8, U6⟩ := d0 C8 U0 hL x2 he h2.1
    obtain ⟨-, -, x8⟩ := d0 C8 U0 hL x2 V5 h2.2
    have r1 : p / 64 < 64 := by omega
    have x7 : X1 / 64 < 64 := by omega
    rw [(hf p).2.2.1] at Y0
    rw [(hf X1).2.2.1] at M5
    simp only [s9, w1, v9, A8, decide_true, Bool.true_and] at Y0 M5
    refine ⟨⟨p / 64, r1⟩, ⟨X1 / 64, x7⟩, m8 r1, z3 r1, U6 x7, x8 x7, ?_⟩
    show f.1.testBit (p / 64) ≠ f.1.testBit (X1 / 64)
    rw [Y0, M5]; exact Bool.noConfusion
  unfold pr Q4 at h
  dsimp only at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨x, y, s1, s2, y0, Q6, hd⟩ := key e (hL e he) h
    exact ⟨g5, x, y, s1, s2, y0, Q6, Or.inl hd⟩
  · obtain ⟨x, y, s1, s2, y0, Q6, hd⟩ := key e' (hL e' V5) h
    exact ⟨g5, x, y, s1, s2, y0, Q6, Or.inr hd⟩
theorem F54 (C8 : TD.1 = T) (U0 : Good TD) (hL : ∀ e ∈ L, Good e) {R8 : Nat} (x2 : Sub (acc L 0 0).2 R8)
  {e : o1} (he : e ∈ L)
  (h : e5 TD (e, N9 TD e R8) = true) : j3 z4 (C2 T) (L.map Prod.fst).toFinset e.1 := by
 unfold e5 at h
 dsimp only at h
 rw [Bool.or_eq_true] at h
 rcases h with h | h
 ·obtain ⟨p, X1, h1, h2, Y0, M5⟩ := y5 h
  rw [i9, Bool.and_eq_true] at h1 h2
  obtain ⟨s9, w1, m8⟩ := d0 C8 U0 hL x2 he h1.1
  obtain ⟨v9, A8, U6⟩ := d0 C8 U0 hL x2 he h2.1
  have r1 : p / 64 < 64 := by omega
  have x7 : X1 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [(U0 p).2.2.1] at t1
  rw [(U0 X1).2.2.1] at t2
  rw [(hL e he p).2.2.1] at Y0
  rw [(hL e he X1).2.2.1] at M5
  simp only [s9, w1, v9, A8, decide_true, Bool.true_and, C8] at Y0 M5 t1 t2
  refine ⟨⟨p / 64, r1⟩, ⟨X1 / 64, x7⟩, m8 r1, U6 x7, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (X1 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (X1 / 64)
   rw [Y0, M5]; exact Bool.noConfusion
 ·obtain ⟨p, X1, h1, h2, Y0, M5⟩ := y5 h
  rw [i9, Bool.and_eq_true] at h1 h2
  obtain ⟨s9, w1, m8⟩ := d0 C8 U0 hL x2 he h1.1
  obtain ⟨v9, A8, U6⟩ := d0 C8 U0 hL x2 he h2.1
  have r1 : p / 64 < 64 := by omega
  have x7 : X1 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [N6, (U0 p).2.2.1, R1] at t1
  rw [N6, (U0 X1).2.2.1, R1] at t2
  rw [(hL e he p).2.2.1] at Y0
  rw [(hL e he X1).2.2.1] at M5
  simp only [s9, w1, v9, A8, decide_true, Bool.true_and, C8, Bool.xor_true, Bool.not_eq_true'] at Y0 M5 t1 t2
  refine ⟨⟨p / 64, r1⟩, ⟨X1 / 64, x7⟩, m8 r1, U6 x7, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (X1 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (X1 / 64)
   rw [Y0, M5]; exact Bool.noConfusion
def q7 (TD : o1) (C : List o1) (R8 len b : Nat) (β : Bool) : Bool :=
 Nat.blt (b + 2) (len + C.length + q8 β) && I2 pr (C.map (fun e => (e, N9 TD e R8))) &&
  (!β || (C.map (fun e => (e, N9 TD e R8))).all (e5 TD))
theorem e65 (ok : Nat → Prop) (t : Nat) (C8 : TD.1 = T) (U0 : Good TD) (hL : ∀ e ∈ L, Good e)
  (J3 : (L.map Prod.fst).Nodup) {C : List o1} (a6 : ∀ e ∈ C, e ∈ L) (y9 : (C.map Prod.fst).Nodup)
  {R8 len b : Nat} (x2 : Sub (acc L 0 0).2 R8) (hlen : len ≤ L.length) {β : Bool}
  (h : q7 TD C R8 len b β = true) : ¬ q9 z4 ok T (L.map Prod.fst).toFinset b t := by
 intro Z4
 have j7 := u6 z4 (C2 T) ok T (fun _ => rfl) Z4
 unfold q7 at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨⟨l2, c8⟩, s8⟩ := h
 have V8 : ∀ i ∈ (C.map Prod.fst).toFinset, ∃ e ∈ C, e.1 = i := by
  intro i hi; rw [List.mem_toFinset, List.mem_map] at hi; exact hi
 have E4 : e8 z4 (C2 T) (L.map Prod.fst).toFinset (C.map Prod.fst).toFinset β := by
  refine ⟨fun w hw => ?_, ?_, ?_⟩
  ·obtain ⟨e, he, rfl⟩ := V8 w hw
   exact List.mem_toFinset.2 (List.mem_map_of_mem (a6 e he))
  ·intro i hi j hj hij
   obtain ⟨L0, i3, rfl⟩ := V8 i hi
   obtain ⟨S0, A2, rfl⟩ := V8 j hj
   have g5 : (L0, N9 TD L0 R8) ≠ (S0, N9 TD S0 R8) :=
    fun L3 => hij (by rw [(Prod.mk.inj L3).1])
   rcases w5 pr _ c8 _ (List.mem_map_of_mem (f := fun e => (e, N9 TD e R8)) i3)
    _ (List.mem_map_of_mem (f := fun e => (e, N9 TD e R8)) A2) g5 with h1 | h1
   ·exact M52 C8 U0 hL x2 (a6 _ i3) (a6 _ A2) hij h1
   ·exact G6 z4 (C2 T) (M52 C8 U0 hL x2 (a6 _ A2) (a6 _ i3) (Ne.symm hij) h1)
  ·intro hb i hi
   obtain ⟨L0, i3, rfl⟩ := V8 i hi
   rw [hb] at s8
   simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at s8
   exact F54 C8 U0 hL x2 (a6 _ i3)
    (s8 _ (List.mem_map_of_mem (f := fun e => (e, N9 TD e R8)) i3))
 have h1 := j7.2 _ β E4
 rw [List.toFinset_card_of_nodup J3, List.toFinset_card_of_nodup y9] at h1
 simp only [List.length_map] at h1
 have h2 : b + 2 < len + C.length + q8 β := by rw [← Nat.blt_eq]; exact l2
 omega
end Y25
theorem A91 (i : Nat) {l₁ l₂ : List o1} (hs : l₁.Sublist l₂) : ∀ (f9 R8 k4 s6 : Nat),
    (f9.testBit i = true → k4.testBit i = true) → (R8.testBit i = true → s6.testBit i = true) →
    ((acc l₁ f9 R8).1.testBit i = true → (acc l₂ k4 s6).1.testBit i = true) ∧
    ((acc l₁ f9 R8).2.testBit i = true → (acc l₂ k4 s6).2.testBit i = true) := by
  induction hs with
  | slnil => intro f9 R8 k4 s6 h1 h2; exact ⟨h1, h2⟩
  | cons a _ I0 =>
    intro f9 R8 k4 s6 h1 h2
    simp only [acc]
    apply I0
    · intro h; rw [O4, h1 h]; rfl
    · intro h; rw [O4, h2 h]; rfl
  | cons_cons a _ I0 =>
    intro f9 R8 k4 s6 h1 h2
    simp only [acc]
    apply I0
    · intro h
      rw [O4] at h ⊢
      rcases Bool.or_eq_true_iff.1 h with h | h
      · rw [h1 h]; rfl
      · rw [h, Bool.or_true]
    · intro h
      rw [O4, i9] at h ⊢
      rcases Bool.or_eq_true_iff.1 h with h | h
      · rw [h2 h]; rfl
      · rw [Bool.and_eq_true] at h
        rw [h1 h.1, h.2]; simp
theorem e26 (g : o1) : ∀ (l : List o1) (f9 R8 : Nat), acc (l ++ [g]) f9 R8 =
    (Nat.lor (acc l f9 R8).1 g.2.2.2.2, Nat.lor (acc l f9 R8).2 (Nat.land (acc l f9 R8).1 g.2.2.2.2))
  | [], _, _ => rfl
  | e :: l, f9, R8 => by
    rw [List.cons_append]
    simp only [acc]
    exact e26 g l _ _
theorem N40 (k : Bool) (w : Nat) (L : List o1) : (Q2 k w L).Sublist L := by
 cases k
 ·exact List.filter_sublist
 ·exact List.Sublist.refl _
theorem c65 {k : Bool} {w : Nat} {L : List o1} {e : o1} (he : e ∈ L) (h : (k || !(Nat.beq e.1 w)) = true) :
  e ∈ Q2 k w L := by
 cases k
 ·rw [Bool.false_or] at h
  exact List.mem_filter.2 ⟨he, h⟩
 ·exact he
theorem a42 {S : List Nat} {x : Nat} (h : e9 S x = false) : x ∉ S := by
 intro hx
 have h1 : S.any (fun v => Nat.beq v x) = true := List.any_eq_true.2 ⟨x, hx, Nat.beq_refl x⟩
 unfold e9 at h
 rw [h1] at h
 simp at h
def c9 (TD : o1) (L : List o1) (n f9 R8 b' x : Nat) (a d g : o1) (d9 b6 : Bool) : Bool :=
  (fun C : List o1 => C.all (fun e => (d9 || !(Nat.beq e.1 a.1)) && (b6 || !(Nat.beq e.1 d.1))) &&
    q7 TD C (Nat.lor R8 (Nat.land f9 g.2.2.2.2)) (n + 1 - (q8 (!d9) + q8 (!b6))) b' (Nat.beq (x % 2) 1))
  (H7 (g :: L) (x / 2))
theorem Z44 {T : Nat} {TD : o1} {L : List o1} {a d g : o1} {d9 b6 : Bool} {b' t x : Nat}
  (C8 : TD.1 = T) (U0 : Good TD) (J3 : (L.map Prod.fst).Nodup) (z9 : g.1 ∉ L.map Prod.fst)
  (i7 : ∀ e ∈ C4 L a d g d9 b6, Good e) (u99 : ((C4 L a d g d9 b6).map Prod.fst).Nodup)
  (h : c9 TD L L.length (acc L 0 0).1 (acc L 0 0).2 b' x a d g d9 b6 = true) :
  ¬ q9 z4 B9 T ((C4 L a d g d9 b6).map Prod.fst).toFinset b' t := by
 unfold c9 at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨hm, hf⟩ := h
 refine e65 B9 t C8 U0 i7 u99 (C := H7 (g :: L) (x / 2)) ?_ ?_ ?_ ?_ hf
 ·intro e he
  have V5 := (M1 (g :: L) (x / 2)).subset he
  rcases List.mem_cons.1 V5 with rfl | heL
  ·exact List.mem_append_right _ (List.mem_singleton_self _)
  ·have hc := List.all_eq_true.1 hm e he
   rw [Bool.and_eq_true] at hc
   exact List.mem_append_left _ (c65 (c65 heL hc.1) hc.2)
 ·exact (List.nodup_cons.2 ⟨z9, J3⟩).sublist ((M1 (g :: L) (x / 2)).map Prod.fst)
 ·intro i hi
  have hs : (C4 L a d g d9 b6).Sublist (L ++ [g]) :=
   ((N40 b6 d.1 _).trans (N40 d9 a.1 L)).append_right [g]
  have h2 := (A91 i hs 0 0 0 0 id id).2 hi
  rw [e26] at h2
  exact h2
 ·have h1 := T3 d9 a.1 L J3
  have h2 := T3 b6 d.1 (Q2 d9 a.1 L) (Q95 d9 a.1 L J3)
  show L.length + 1 - (q8 (!d9) + q8 (!b6)) ≤ (Q2 b6 d.1 (Q2 d9 a.1 L) ++ [g]).length
  rw [List.length_append, List.length_singleton]
  omega
def B1 (TD : o1) (T6 : List (List (List I6))) (O2 : Nat) (L : List o1) (n f9 R8 : Nat) (a d g : o1) (G : Nat)
    (d9 b6 : Bool) (m b' t : Nat) (f : Bool) (H : Nat) : Option Nat :=
  cond f (some H) (cond (e9 (L.map Prod.fst) G) (some H)
    (cond (Nat.beq (H % 8) 7)
      (cond (c9 TD L n f9 R8 b' (H / 8 % 2 ^ (n + 2)) a d g d9 b6) (some (H / 2 ^ (n + 5))) none)
      (cond (X8 TD T6 O2 m (C4 L a d g d9 b6) b' t H) (some (m97 O2 m H)) none)))
theorem N8 {TD : o1} {T6 : List (List (List I6))} {O2 : Nat} {L : List o1} {n f9 R8 : Nat} {a d g : o1}
    {G : Nat} {d9 b6 : Bool} {m b' t : Nat} {f : Bool} {H r : Nat}
    (h : B1 TD T6 O2 L n f9 R8 a d g G d9 b6 m b' t f H = some r) (hb : e9 (L.map Prod.fst) G = false) :
    f = true ∨ (∃ c x, f3 TD T6 (C4 L a d g d9 b6) b' t c x = true) ∨
      ∃ x, c9 TD L n f9 R8 b' x a d g d9 b6 = true := by
  cases f
  · cases h7 : Nat.beq (H % 8) 7
    · cases hk : X8 TD T6 O2 m (C4 L a d g d9 b6) b' t H
      · unfold B1 at h
        rw [hb, h7, hk] at h
        cases h
      · exact Or.inr (Or.inl ⟨_, _, hk⟩)
    · cases hc : c9 TD L n f9 R8 b' (H / 8 % 2 ^ (n + 2)) a d g d9 b6
      · unfold B1 at h
        rw [hb, h7, hc] at h
        cases h
      · exact Or.inr (Or.inr ⟨_, hc⟩)
  · exact Or.inl rfl
def I5 (TD : o1) (T6 : List (List (List I6))) (O2 : Nat) (L : List o1) (n f9 R8 b' t l3 sd : Nat) (a d : o1)
    (c : Bool) (H : Nat) : Option Nat :=
  M0 (B1 TD T6 O2 L n f9 R8 a d (M4 c a d) (i2 c a.1 d.1) false false (n - 1) b' t
      (z6 n b' l3 sd (M4 c a d) false false) H) fun H1 =>
  M0 (B1 TD T6 O2 L n f9 R8 a d (M4 c a d) (i2 c a.1 d.1) true false n b' t
      (z6 n b' l3 sd (M4 c a d) true false) H1) fun H2 =>
  M0 (B1 TD T6 O2 L n f9 R8 a d (M4 c a d) (i2 c a.1 d.1) false true n b' t
      (z6 n b' l3 sd (M4 c a d) false true) H2) fun F41 =>
  B1 TD T6 O2 L n f9 R8 a d (M4 c a d) (i2 c a.1 d.1) true true (n + 1) b' t
      (z6 n b' l3 sd (M4 c a d) true true) F41
def d5 (T : Nat) (TD : o1) (T6 : List (List (List I6))) (k : List o1 × Bool) (b t : Nat) : Prop :=
  k.2 = true ∨ (∃ cc x, f3 TD T6 k.1 b t cc x = true) ∨
    ((∀ e ∈ k.1, Good e) → (k.1.map Prod.fst).Nodup → ¬ q9 z4 B9 T (k.1.map Prod.fst).toFinset b t)
theorem Y2 {T : Nat} {TD : o1} {T6 : List (List (List I6))} {L : List o1} {a d g : o1} {d9 b6 : Bool}
    {b' t : Nat} {f : Bool} (C8 : TD.1 = T) (U0 : Good TD) (J3 : (L.map Prod.fst).Nodup)
    (z9 : g.1 ∉ L.map Prod.fst)
    (e : f = true ∨ (∃ c x, f3 TD T6 (C4 L a d g d9 b6) b' t c x = true) ∨
      ∃ x, c9 TD L L.length (acc L 0 0).1 (acc L 0 0).2 b' x a d g d9 b6 = true) :
    d5 T TD T6 (C4 L a d g d9 b6, f) b' t := by
  rcases e with e | e | ⟨x, e⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (fun hg M8 => Z44 C8 U0 J3 z9 hg M8 e))
theorem e77 {T : Nat} {TD : o1} {T6 : List (List (List I6))} {O2 : Nat} {L : List o1} {b' t l3 sd : Nat}
  {a d : o1} {c : Bool} {H r : Nat} (C8 : TD.1 = T) (U0 : Good TD) (J3 : (L.map Prod.fst).Nodup)
  (h : I5 TD T6 O2 L L.length (acc L 0 0).1 (acc L 0 0).2 b' t l3 sd a d c H = some r) :
  ∀ k ∈ a7 L L.length b' l3 sd a d c, d5 T TD T6 k b' t := by
 intro k hk
 unfold a7 at hk
 cases hb : e9 (L.map Prod.fst) (i2 c a.1 d.1)
 ·rw [hb] at hk
  have z9 : (M4 c a d).1 ∉ L.map Prod.fst := by rw [O0]; exact a42 hb
  unfold I5 at h
  obtain ⟨H1, h1, h⟩ := j0 h
  obtain ⟨H2, h2, h⟩ := j0 h
  obtain ⟨F41, Y0, M5⟩ := j0 h
  have e1 := Y2 C8 U0 J3 z9 (N8 h1 hb)
  have e2 := Y2 C8 U0 J3 z9 (N8 h2 hb)
  have d8 := Y2 C8 U0 J3 z9 (N8 Y0 hb)
  have k9 := Y2 C8 U0 J3 z9 (N8 M5 hb)
  obtain ⟨b6, -, hk⟩ := List.mem_flatMap.1 hk
  obtain ⟨d9, -, rfl⟩ := List.mem_map.1 hk
  cases b6 <;> cases d9
  ·exact e1
  ·exact e2
  ·exact d8
  ·exact k9
 ·rw [hb] at hk
  simp at hk
def R4 (TD : o1) (T6 : List (List (List I6))) (O2 : Nat) (L : List o1) (n f9 R8 b' t x1 : Nat) :
    List (o1 × o1) → Nat → Option Nat
  | [], H => some H
  | p :: j2, H =>
    M0 (I5 TD T6 O2 L n f9 R8 b' t (S7 x1 R8 p.1) (S7 x1 R8 p.2) p.1 p.2 false H) fun H1 =>
    M0 (I5 TD T6 O2 L n f9 R8 b' t (S7 x1 R8 p.1) (S7 x1 R8 p.2) p.1 p.2 true H1) fun H2 =>
    R4 TD T6 O2 L n f9 R8 b' t x1 j2 H2
theorem k39 {T : Nat} {TD : o1} {T6 : List (List (List I6))} {O2 : Nat} {L : List o1} {b' t x1 : Nat}
    (C8 : TD.1 = T) (U0 : Good TD) (J3 : (L.map Prod.fst).Nodup) :
    ∀ (j2 : List (o1 × o1)) (H r : Nat),
    R4 TD T6 O2 L L.length (acc L 0 0).1 (acc L 0 0).2 b' t x1 j2 H = some r →
    ∀ p ∈ j2, ∀ k ∈ g7 L L.length b' (S7 x1 (acc L 0 0).2 p.1) (S7 x1 (acc L 0 0).2 p.2) p.1 p.2,
      d5 T TD T6 k b' t
  | [], _, _, _, p, hp, _, _ => by simp at hp
  | p0 :: j2, H, r, h, p, hp, k, hk => by
    unfold R4 at h
    obtain ⟨H1, h1, h⟩ := j0 h
    obtain ⟨H2, h2, Y0⟩ := j0 h
    rcases List.mem_cons.1 hp with rfl | hp
    · unfold g7 at hk
      rcases List.mem_append.1 hk with hk | hk
      · exact e77 C8 U0 J3 h1 k hk
      · exact e77 C8 U0 J3 h2 k hk
    · exact k39 C8 U0 J3 j2 H2 r Y0 p hp k hk
def d6 (TD : o1) (T6 : List (List (List I6))) (O2 : Nat) (L : List o1) (n b t x1 f9 R8 b4 H6 H : Nat) :
    Option Nat :=
  M0 (match t with
      | 0 => some H
      | t' + 1 => A9 TD T6 O2 L n b t' b4 H6 L H) fun H1 =>
  match b with
  | 0 => some H1
  | b' + 1 => R4 TD T6 O2 L n f9 R8 b' t x1 (a5 L) H1
theorem q79 {T : Nat} {TD : o1} {T6 : List (List (List I6))} {O2 : Nat} {L : List o1} {b t x1 b4 H6 H r : Nat}
    (C8 : TD.1 = T) (U0 : Good TD) (J3 : (L.map Prod.fst).Nodup)
    (h : d6 TD T6 O2 L L.length b t x1 (acc L 0 0).1 (acc L 0 0).2 b4 H6 H = some r) :
    ∀ k ∈ m5 L L.length b t x1 (acc L 0 0).2 b4 H6, d5 T TD T6 (k.1, k.2.2.2) k.2.1 k.2.2.1 := by
  intro k hk
  unfold d6 at h
  obtain ⟨H1, h1, h2⟩ := j0 h
  unfold m5 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      unfold f4 at hc
      obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
      rcases e38 L H H1 h1 a ha c hc with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      unfold f6 at hc
      obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
      exact k39 C8 U0 J3 (a5 L) H1 r h2 p hp c hc
def P1 (T : Nat) (T6 : List (List (List I6))) (O2 : Nat) (e : I6 × Nat) : Bool :=
  e.1.1.all (fun w => Nat.ble w D5) && e.1.1.any (fun w => w != T) && H4 e.1.1 &&
    (fun L : List o1 => (d6 (mkD T) T6 O2 L L.length e.1.2.1 e.1.2.2 (mkD T).2.2.2.2 (acc L 0 0).1 (acc L 0 0).2
      (Nat.land (mkD T).2.1 (mkD T).2.2.2.2) (nl L 0) e.2).isSome) (e.1.1.map v55)
theorem t81 (T : Nat) (C8 : T < 2 ^ 64) (X : List (List (List (I6 × Nat)))) (O2 : Nat)
    (n9 : (C5 X).all (P1 T (G4 X) O2) = true) :
    ∀ e ∈ (C5 X).map Prod.fst, ¬ t4 T e.1 e.2.1 e.2.2 := by
  have U0 : Good (mkD T) := f0 C8
  suffices H : ∀ n, ∀ e ∈ (C5 X).map Prod.fst, e.2.1 + e.2.2 < n → ¬ t4 T e.1 e.2.1 e.2.2 from
    fun e he => H _ e he (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro e _ h; omega
  | succ n I0 =>
    intro e he l2 Z4
    obtain ⟨⟨⟨S, b, t⟩, hs⟩, Z2, rfl⟩ := List.mem_map.1 he
    have M8 := List.all_eq_true.1 n9 _ Z2
    simp only [P1, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, bne_iff_ne, ne_eq] at M8
    obtain ⟨⟨⟨hb, ⟨w, hw, a24⟩⟩, J3⟩, hk⟩ := M8
    have m7 : ((S.map mkD).map Prod.fst).Nodup := by rw [R7]; exact t61 S J3
    have S2 : ∀ w ∈ S, w < 2 ^ 64 := by
      intro w hw
      have := Nat.le_of_ble_eq_true (hb w hw)
      rw [l1] at this
      exact Nat.lt_of_le_of_lt this (Nat.sub_lt (Nat.two_pow_pos 64) Nat.one_pos)
    rw [R30 S S2] at hk
    obtain ⟨n66, hk⟩ := m18 hk
    have hL : ∀ e ∈ S.map mkD, Good e := by
      intro e he
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 he
      exact f0 (S2 w hw)
    have y40 : ∀ c b' t', (c, b', t') ∈ N5 S b t → b' + t' < b + t → t4 T c b' t' → False := by
      intro c b' t' hc t12 m6
      have x2 : (c, b', t') ∈ (o0 (S.map mkD) b t).map (fun k => (k.1.map Prod.fst, k.2)) := by
        rw [r58, R7]; exact hc
      obtain ⟨⟨d1, i0, t''⟩, f2, V9⟩ := List.mem_map.1 x2
      simp only [Prod.mk.injEq] at V9
      obtain ⟨rfl, rfl, rfl⟩ := V9
      have i7 := e95 hL f2
      have t8 := d98 m7 f2
      rw [← a27 (S.map mkD) (S.map mkD).length b t (mkD T).2.2.2.2 (acc (S.map mkD) 0 0).2
        (Nat.land (mkD T).2.1 (mkD T).2.2.2.2) (nl (S.map mkD) 0)] at f2
      obtain ⟨⟨L2, l66, t2, f⟩, G50, f48⟩ := List.mem_map.1 f2
      simp only [Prod.mk.injEq] at f48
      obtain ⟨rfl, rfl, rfl⟩ := f48
      rcases q79 rfl U0 m7 hk _ G50 with hf | ⟨D13, x0, T4⟩ | hfast
      · rcases t47 (TD := mkD T) m7 G50 hf with hc | hc | hc
        · exact U3 B9 _ _ t8 hc m6
        · exact W0 B9 _ _ rfl U0 i7 hc m6
        · exact p9 B9 _ _ rfl U0 i7 hc m6
      · refine N48 (T := T) rfl U0 i7 t8 (fun e2 Z35 Q48 => I0 e2 (a26 Z35) ?_) T4 m6
        rw [Q48]
        simp only at l2 ⊢
        omega
      · exact hfast i7 t8 m6
    rcases T91 z4 B9 T Z4 with h1 | ⟨t', S', rfl, Z1, w9⟩ | ⟨b', S', rfl, Z1, w9⟩
    · have : w ∈ S.toFinset := List.mem_toFinset.2 hw
      rw [h1, Finset.mem_singleton] at this
      exact a24 this
    · obtain ⟨c, hc, o9⟩ := p11 S2 Z1
      refine y40 c b t' ?_ (by omega) (by show q9 z4 B9 T c.toFinset b t'; rw [o9]; exact w9)
      unfold N5
      exact List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩)
    · obtain ⟨c, hc, o9⟩ := J17 S2 Z1
      refine y40 c b' t ?_ (by omega) (by show q9 z4 B9 T c.toFinset b' t; rw [o9]; exact w9)
      unfold N5
      exact List.mem_append_right _ (List.mem_map.2 ⟨c, hc, rfl⟩)
theorem H68 (T B : Nat) (C8 : T < 2 ^ 64) (h8 : T ≠ 0 ∧ T ≠ 2 ^ 64 - 1) (T0 : T ∉ p5)
    (X : List (List (List (I6 × Nat)))) (T6 : List (List (List I6))) (V4 : T6 = G4 X) (O2 : Nat)
    (n9 : X.all (fun R8 => R8.all (fun f9 => f9.all (P1 T T6 O2))) = true) (T9 : Nat)
    (w6 : E5 (mkD T) ((C5 X).map Prod.fst) (D7 B) T9 = true) :
    ∀ s, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x => T.testBit (PEqualNP.MetaComplexity.tableIndex x)) s →
      B + 1 ≤ s := by
  subst V4
  have k2 := o23 _ X n9
  intro s hs
  by_contra l2
  obtain ⟨e7, o, hg, e91, o2, t12⟩ := l83 T s C8 hs
  obtain ⟨L, f8, i61, I4, v3⟩ := Z77 T h8.1 e7 o hg o2
  obtain ⟨d1, M8, hle, hlast⟩ := normalize T h8 L f8 I4 v3
  rcases hlast with ⟨_, O38⟩ | hlast
  · exact T0 O38
  have Z4 := j8 T d1 p5 M8 o5 (Or.inr hlast)
  have hsum := E3 d1
  have J7 := b76 z4 B9 T Z4 (B - U2 d1) (by omega)
  have Z2 : ((p5.filter (F0 T d1)), B - U2 d1, U2 d1) ∈ z2 B :=
    List.mem_flatMap.2 ⟨_, F9 _ p5, List.mem_map.2 ⟨U2 d1, List.mem_range.2 (by omega), rfl⟩⟩
  rw [← U90] at Z2
  obtain ⟨⟨R, b', t'⟩, hk, V9⟩ := List.mem_map.1 Z2
  simp only [Prod.mk.injEq] at V9
  obtain ⟨e1, rfl, rfl⟩ := V9
  obtain ⟨H, T4⟩ := O9 _ _ _ _ w6 _ hk
  have U1 := W16 (T := T) rfl (f0 C8) (r64 hk) (A45 hk)
    (fun e he _ => t81 T C8 X O2 k2 e he) T4
  rw [e1] at U1
  exact U1 J7
end u5
namespace R23
open y4 K6 H5 B7 I1 u5
open PEqualNP.CircuitLowerBounds in
theorem F91 (g : D0) : (X4 g).1 = g.1 := by
 obtain ⟨o, l⟩ := g
 cases o <;> rfl
theorem H55 (g : D0) : m0 (X4 g) = m0 g := by
 unfold m0
 rw [F91]
theorem k7 (T : Nat) : ∀ (L : List D0) (C : List Nat), U2 (t7 T C L) ≤ U2 L
  | [], _ => Nat.le_refl _
  | g :: L, C => by
      rw [k1]
      have h1 := k7 T L C
      have h2 := k7 T L (C ++ [k8 g])
      split
      · show _ ≤ cond (m0 g) 1 0 + U2 L
        cases m0 g <;> simp only [cond] <;> omega
      · split
        · show cond (m0 (X4 g)) 1 0 + U2 _ ≤ cond (m0 g) 1 0 + U2 L
          rw [H55]
          omega
        · show _ ≤ cond (m0 g) 1 0 + U2 L
          cases m0 g <;> simp only [cond] <;> omega
open PEqualNP.CircuitLowerBounds in
theorem Z84 : ∀ (e7 : List Gate) (w : List Nat) (o : Nat),
    U2 (G9 w e7) = PEqualNP.NotBracket.notCount ⟨e7, o⟩
  | [], _, _ => rfl
  | g :: e7, w, o => by
      have I0 := Z84 e7 (C3 w g) o
      simp only [PEqualNP.NotBracket.notCount, List.filter_cons] at I0 ⊢
      show cond (m0 (g.op, g.inputs.map fun i => w.getD i 0)) 1 0 + U2 (G9 (C3 w g) e7) = _
      rw [I0]
      obtain ⟨op, s5⟩ := g
      cases op <;> simp [m0] <;> omega
open PEqualNP.CircuitLowerBounds in
theorem a63 (T : Nat) (C8 : T < 2 ^ 64) (C : Circuit) (P8 : PEqualNP.MetaComplexity.FanInTwo C)
    (Y5 : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = T.testBit (PEqualNP.MetaComplexity.tableIndex x)) :
    (∀ g ∈ C.gates, V6 g.op ∧ g.inputs.length ≤ 2) ∧ (w8 C.gates).getD C.output 0 = T ∧
      ∀ v ∈ w8 C.gates, v < 2 ^ 64 := by
  have K0 : ∀ g ∈ C.gates, V6 g.op := by
    intro g hg
    have := (P8 g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact this
  have l2 := (B0 0 (by decide) C.gates p5 _ K0 rfl o5).2
  refine ⟨fun g hg => ⟨K0 g hg, (P8 g hg).2⟩, ?_, l2⟩
  apply L7 _ _ (F4 _ l2 _) C8
  intro p hp
  have hw := (B0 p hp C.gates p5 (M3 p) K0 (N66 p hp) o5).1
  have he : C.eval (M3 p) = T.testBit (PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => p.testBit i)) :=
    Y5 (fun i : Fin 6 => p.testBit i)
  rw [m65 p hp] at he
  rw [← he, w2]
  show _ = (C.wires (M3 p)).getD C.output false
  unfold Circuit.wires
  rw [← hw]
open PEqualNP.CircuitLowerBounds in
theorem K98 (T B F1 : Nat) (C8 : T < 2 ^ 64) (h8 : T ≠ 0 ∧ T ≠ 2 ^ 64 - 1) (T0 : T ∉ p5)
  (X : List (List (List (I6 × Nat)))) (T6 : List (List (List I6))) (V4 : T6 = G4 X) (O2 : Nat)
  (n9 : X.all (fun R8 => R8.all (fun f9 => f9.all (P1 T T6 O2))) = true) (T9 : Nat)
  (w6 : E5 (mkD T) ((C5 X).map Prod.fst) ((D7 B).filter (fun k => Nat.ble k.2.2 F1)) T9 = true)
  (C : Circuit) (P8 : PEqualNP.MetaComplexity.FanInTwo C) (i1 : C.size ≤ B)
  (hnot : PEqualNP.NotBracket.notCount C ≤ F1)
  (Y5 : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = T.testBit (PEqualNP.MetaComplexity.tableIndex x)) : False := by
 subst V4
 have k2 := o23 _ X n9
 obtain ⟨hg, o2, _⟩ := a63 T C8 C P8 Y5
 obtain ⟨h1, h2, Y0, M5⟩ := U5 C.gates p5
 have I4 : ∀ g ∈ G9 p5 C.gates, V6 g.1 ∧ g.2.length ≤ 2 := by
  intro g hg'
  obtain ⟨G7, W2, e1, e2⟩ := M5 g hg'
  rw [e1, e2]; exact hg G7 W2
 have v3 : T ∈ p5 ++ W7 (G9 p5 C.gates) := by
  rw [h2]
  rw [w8, List.getD_eq_getElem?_getD] at o2
  cases h : (C.gates.foldl C3 p5)[C.output]? with
  | none => rw [h] at o2; exact absurd o2.symm h8.1
  | some v => rw [h] at o2; subst o2; exact List.mem_of_getElem? h
 have q5 : ∀ x ∈ p5, E0 p5 x := fun x hx => Or.inl hx
 have M8 := y8 T (G9 p5 C.gates) p5 p5 p5 h1 q5 I4 o5 (fun x hx => hx) (fun x hx _ => hx)
 have hle := l7 T (G9 p5 C.gates) p5
 have U4 := k7 T (G9 p5 C.gates) p5
 rw [Z84 C.gates p5 C.output] at U4
 have hlast : (W7 (t7 T p5 (G9 p5 C.gates))).getLast? = some T := by
  by_cases he : t7 T p5 (G9 p5 C.gates) = []
  ·exact absurd (U9 T h8.1 h8.2 _ p5 p5 h1 q5 v3 he) T0
  ·exact O6 T _ p5 he
 have E98 : C.size = C.gates.length := rfl
 have h65 : PEqualNP.NotBracket.notCount ⟨C.gates, C.output⟩ ≤ F1 := hnot
 generalize t7 T p5 (G9 p5 C.gates) = d1 at M8 hle U4 hlast
 have Z4 := j8 T d1 p5 M8 o5 (Or.inr hlast)
 have hsum := E3 d1
 have J7 := b76 z4 B9 T Z4 (B - U2 d1) (by omega)
 have Z2 : ((p5.filter (F0 T d1)), B - U2 d1, U2 d1) ∈ z2 B :=
  List.mem_flatMap.2 ⟨_, F9 _ p5, List.mem_map.2 ⟨U2 d1, List.mem_range.2 (by omega), rfl⟩⟩
 rw [← U90] at Z2
 obtain ⟨⟨R, b', t'⟩, hk, V9⟩ := List.mem_map.1 Z2
 simp only [Prod.mk.injEq] at V9
 obtain ⟨e1, rfl, rfl⟩ := V9
 have A54 : (R, B - U2 d1, U2 d1) ∈ (D7 B).filter (fun k => Nat.ble k.2.2 F1) :=
  List.mem_filter.2 ⟨hk, by show Nat.ble (U2 d1) F1 = true; rw [Nat.ble_eq]; omega⟩
 obtain ⟨H, T4⟩ := O9 _ _ _ _ w6 _ A54
 have U1 := W16 (T := T) rfl (f0 C8) (r64 hk) (A45 hk)
  (fun e he _ => t81 T C8 X O2 k2 e he) T4
 rw [e1] at U1
 exact U1 J7
end R23
namespace U
open y4 K6 H5 B7 I1 u5 R23
def T : Nat := 14614180562291326975
def B : Nat := 11
def F1 : Nat := 2
def O2 : Nat := 6
def W : List (List (List Nat)) := [[[0xaaaaaaaaaaaaaaaa, 0xc0c0c0c0c0c0c0c0, 0xc8c8c8c8c8c8c8c8, 0xcccccccccccccccc, 0xeaeaeaeaeaeaeaea, 0xf0f00000f0f00000, 0xf0f0f0f000000000, 0xf0f0f0f0f0f0f0f0], [0xfafafafafafafafa, 0xfcfcfcfcfcfcfcfc, 0xff00ff0000000000, 0xff00ff00ff00ff00, 0xffc0ffc0ffc0ffc0, 0xfff0fff0fff0fff0, 0xffff000000000000, 0xffff0000ffff0000], [0xffffaaaaffffaaaa, 0xffffc0c0ffffc0c0, 0xfffff0f0fffff0f0, 0xfffffafafffffafa, 0xffffff0000000000, 0xffffff00ff00ff00, 0xffffff00ffffff00, 0xffffffff00000000], [0xffffffffc0c0c0c0, 0xffffffffff00ff00]]]
def n8 : Nat := 5
def w57 := Y8 W n8 8 0x30e61e43a8730ec1c87b07c0ea1cc398730e61d4398730e61cc398730e61cc398770e61dc398770edb6db6db777a907193b00c5e41744910f10f10e203e03e03e21e21e21e21e21e21e21e21db6db6db6dbbd9eb41c64ee023d91b6db77a3d6838c99c012e1e21e21f01e21f01e21e21e043c43c43c43ce821e21e21e21edb6db6db6dde6f5a0e32770122c38c38c3c43c43c438878878878c38c381871871873a0c38c38c38c3b6db6db6db7793d6838c9dc04eb0e61cc3b8750fa1e43a8730ec1c87b07c0ea1cc398730e61d4398730ee1cc3987b218750fa1cc398770e61dc3b6db6db6dddeb41c44ec036b4728e51da3a47c8f11d2394728e51ca394728e51d8390f60f81d2394728ed1ca394728e51ca394728e51da3b6db6db6dddeb4a064ec03598730e61dc3a87d0f21d4398760e43d83e0750e61cc398730ea1cc398770e61cc3d90c3a87d0e61db6db6db6eef5a0e12760189
def C31 := Y8 W n8 8 0x61c61c61e21c61e21c61c43c43cd821e30e30e30e30f10e30e30e043c61db6db6db6dbbc1eb38404ee028d81c83d81d83f01f03e03f01d81d83d81d83c83c6560760fc07c0f60760f60760720f607c0760760760760760760760760760f60760f60f37303b07b03b07b03b07b03b0790799981d83f01f03d81d83d81d83d83c303b07b03b07b6db6db6db777ad07180a1c0cbe4e49c93b2744f89e13a2724e49c9392744e49c93b2724e49e9849d13e2724e49d9392764e49cc398730ea1d13b0761e49cc3b8724edb6db6db777ace2013b00fbc3c43c43e03c43e03c43c43c43ce821e21e043c43c43c087887887887887887887b6db6db6db7783d6838c9dc0587872b387236871f0db43b8761e2661f83f43b8770e1e70fa1dc3b8770ee1dc3b8770ee1dc3859c3839c3819b6db6db6eef5a0e328601a6c38c381878909c520878878c38c38c38c38c38c38c3b6db6db6db777b96838c9dc041b236db6ef57ad0719338025e1cc3c8750e61d8390f60f81d4398730e61cc3a8730e61cc398730e61cc398730ee1cc3b8730ee1db6db6db6f2f5a0e3276018b
def R41 := Y8 W n8 8 0x2636db6ef47ace101338025c9c49c49e09e09e09c49c49c093893c13887887887887b6db6db6db7793d670809dc04364e49c93b2744f89e13a2724e49c9392744e49c93d3093a27c4e49c9398730e61d43a2760ec3c9398770e49db6db6db6f0f59c2027601aa93893893893893c13c13c13c13c13893893893893893893893882718718718718710f1876db6db6db6ef17ace1013b80bcc9c9392764e89f13c2744e49c9392724e89c9392764e49d13e2724e49cc398730ea1d13b0761e49cc3b8724edb6db6db778ace1013b00d649c9392764e89f13c2744e49c9392724e89c9392764e49c93d3093b2724e61cc398750e89d83b0f24e61dc39276db6db6dbbbd870809d806d68e51ca3b4748f91e23a4728e51ca394748e51ca398730e61d43a4760ec3ca394768e51ca3d50a3a47c8e51db6db6db6eef59c8127601aaa718f0a718f0a70a70a718f0a788f0a718f0a788f0a70a70a70a70a718f10f33029c31c63c29c29c29c29c29c63c29c63c29c63c29c29c29c61c61cfc14e14e18e31e31e029c29c43ccc18e30e18edb6db6db6dde0f59c6028702cc
def T14 := Y8 W n8 8 0x113913913b13a13e13c13a13913913913913a13913913b13913b13913b13913b13913b13913b13913b13b13822762762776113b139138d9465b089d89d09f09f09dd844ec4e44e60e60e60ea0e84ec0ec1e44e44ec4e44ec4e60ee0ee0ef62276276db6db6db6eef59c61014381b151ca394768e91f23c4748e51ca394728e91ca394730e61cc3a8748ec1d8794728e51ca394728e51ca3b4728ed1ca394768edb6db6db777ace4193b00ec64ee664ed6c4ece6362764ec9d6cc9f13b2764eae64ea64f327c4e9664ec9dc39f987e87c4ec3c0cc9dc3a3993b6db6db6dddeb384050c036d27127024f063788c12712712712712712783061c61c43c61db6db6db6dbbbdcb38404ee023931b6db77abd6708099c012e4e49e13a2724e49c9392744e49c93b2724e49e9849d13e2724e49cc398730ea1d13b0761e49cc3b8724edb6db6db797ace1013b00cfc9c93c2744e49c9392724e89c9392764e49c93d3093a27c4e49c9398730e61d43a2760ec3c9398770e49db6db6db6eef51c20276019f98be83209e09e09c413c13c13c1904f04f04f04f10f10f10f01f10edb6db6db6ddecf59c202770134
def l86 := Y8 W n8 8 0x29c6c0a79b053853853c5814f14e14f14f14e029c29c29e29c29e29c29c29c29e1c14e14e14e14f14e14f14e14e14e14e14f04f04ec60a70a70a788f0a788f0a70a70a788f0a780f1b413c13c13b6db6db6db77b3d67180a1c0b129c29c29c29c29c29c29c29cd814e14e14e14e14e14ebe0a70a70a71736db6db6db77a3d671809dc04f24e24e24ea4e24ea4e24e24e44ec4ec4e049c89d89c49c49c49c6c12752712752712752712712712712712712722722762712752712752722762712712714712712760760f22714750f50fea093a93913913b6db6db6db777ace6180a1c0ba29c69c29c69c29c29c29c69c29e29c29e29c29e29c29c29c29c29c49cac3300538538538538538d38538d38d39f029c69c29c29c29c49c49d6c14e14e14e31e18e31e14e18e14e14e21e1e1271271276db6db6db6ef27ace301438169c9c49c49cc9c49e49c49c49c49c89d89c89c6ca30213e13893893993993bb049cc9c49e49e49dd824e64e24e24e24e24e24e24e44e44ec4e24e64e24e64e24e28e28e61e24e28e24ec0ec1e44e28e61e61f741273272272276db6db6db6eef59ca30143818e53853853a53853a53853a5814f84e14e94e14e94e14f0e0a70a70a70a7427c27427c27c27014e14e14e14e14e94e14e94e94e7c0a74a70a7427427c270a70a70a70c70a748f427c270a7427c07c0f4274274276db6db6db6eef6ace301438178538538538539b029c29c413c1388270a70a78270a780f6db6db6db6ef67b4e3013b808644e44e44ec4e84f84f04e84e44ec4e44ec4e44ec4e44ec4e44ec4e44ec4e44e44e44e44e84e44e44e44e44e44e44e44e44ec4ec4e089ca1ca1ca1d21d09c89d89c89d89d81d83d83c1c44e44e44edb6db6db6dddeb49c6028702c7
def l67 := Y8 W n8 5 0x3a7af3a7a76a7a34fb53ba79749a3d16d4ee9dd3ba774ee9dd3c19fcee74ee3d0ce3f47ea73b179c7b8f71edb6db6db777ace3014b00d3d38d38d380a71a70a78b029c29c29eac14e560538538538538538d38538d38538538538538538538538d38538d3853853893893b9829c29c29c29c29c63c29c63c29c29c43cac24e24e24edb6db6db6dddee59c6028702afa70a736053853853853853853853853853853853853b7829c29c29c9cdb6db6db6ddeaf59c60277013cd39a794ea9cd3aa734e69d53aa734e69cd39a734e69d93b276b1a770e63dc3e8754ec3c8cc9d93b276db6db6dbcbd67180a18064b4e69e53aa734ea9cd39a754ea9cd39a734e69cd39a764ec9d9c69dc398f70fa1d53b0f1f32764ec9db6db6db6eef51c602860192
def X : List (List (List (I6 × Nat))) := [[w57, C31, R41, T14, l86, l67]]
def T6 : List (List (List I6)) := G4 X
def P : I6 × Nat → Bool := P1 T T6 O2
set_option maxHeartbeats 0 in
theorem D13 : w57.all P ∧ C31.all P ∧ R41.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem f9 : T14.all P ∧ l86.all P ∧ l67.all P := by decide +kernel
theorem n9 : X.all (fun R8 => R8.all (fun f9 => f9.all P)) = true := by
 simp only [X, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, D13, f9]
def T9 : Nat := 0x2ccd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem w6 : E5 (mkD T) ((C5 X).map Prod.fst) ((D7 B).filter (fun k => Nat.ble k.2.2 F1)) T9 = true := by decide +kernel
theorem S51 (C : PEqualNP.CircuitLowerBounds.Circuit) (P8 : PEqualNP.MetaComplexity.FanInTwo C)
  (hs : C.size ≤ 11) (M8 : PEqualNP.NotBracket.notCount C ≤ 2)
  (Y5 : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (14614180562291326975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) : False :=
 K98 T B F1 (by decide +kernel) (by decide +kernel) (by decide +kernel) X T6 rfl O2 n9 T9 w6
  C P8 hs M8 Y5
end U
end PEqualNP.Outside.L_meta_139321_aux
theorem PEqualNP.Outside.L_meta_139321 :
  ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
    C.size = 11 ∧ PEqualNP.NotBracket.notCount C ≤ 2 ∧
    ∀ x : Fin 6 → Bool,
      C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (14614180562291326975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x) := by
  rintro ⟨C, P8, _, i1, hnot, Y5⟩
  exact PEqualNP.Outside.L_meta_139321_aux.U.S51 C P8 (Nat.le_of_eq i1) hnot Y5
