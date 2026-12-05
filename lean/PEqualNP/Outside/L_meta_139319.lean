import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_139319_aux
namespace z6
def w0 (c u v : Bool) : Bool := cond c (u || v) (u && v)
def b0 : Bool → Nat
 | true => 1
 | false => 0
theorem k2 (c u v : Bool) : w0 c u v = w0 c v u := by
 cases c <;> cases u <;> cases v <;> rfl
theorem w45 {c u r7 v : Bool} (h : w0 c u v ≠ w0 c r7 v) :
  w0 c u v = u ∧ w0 c r7 v = r7 ∧ v = !c := by
 cases c <;> cases u <;> cases r7 <;> cases v <;> simp_all [w0]
theorem P16 {c u v r7 L7 : Bool} (h1 : w0 c u v = true) (h2 : w0 c r7 L7 = false) :
  (u = true ∧ r7 = false) ∨ (v = true ∧ L7 = false) := by
 cases c <;> cases u <;> cases v <;> cases r7 <;> cases L7 <;> simp_all [w0]
theorem f2 {u v : Bool} (h : u ≠ v) : (!u) ≠ (!v) := by
 cases u <;> cases v <;> simp_all
def O0 {W : Type} [DecidableEq W] (k : Bool) (w : W) (X : Finset W) : Finset W := cond k X (X.erase w)
theorem B1 {W : Type} [DecidableEq W] {k : Bool} {w v : W} {X : Finset W} :
  v ∈ O0 k w X ↔ v ∈ X ∧ (v = w → k = true) := by
 cases k
 ·simp only [O0, Bool.cond_false, Finset.mem_erase]
  constructor
  ·rintro ⟨h1, h2⟩
   exact ⟨h2, fun h => absurd h h1⟩
  ·rintro ⟨h1, h2⟩
   exact ⟨fun h => Bool.false_ne_true (h2 h), h1⟩
 ·simp [O0]
theorem W6 {W : Type} [DecidableEq W] (k : Bool) {w : W} {X : Finset W} (h : w ∈ X) :
  (O0 k w X).card + 1 = X.card + b0 k := by
 cases k
 ·simp only [O0, Bool.cond_false, b0, Finset.card_erase_add_one h, Nat.add_zero]
 ·simp only [O0, Bool.cond_true, b0]
theorem V1 {W : Type} [DecidableEq W] (X : Finset W) (w : W) : X.card ≤ (X.erase w).card + 1 := by
 by_cases h : w ∈ X
 ·exact (Finset.card_erase_add_one h).ge
 ·rw [Finset.erase_eq_of_notMem h]
  omega
section g49
variable {W P : Type} [DecidableEq W] (ev : W → P → Bool) (M5 : P → Bool)
def s6 (S : Finset W) (w : W) (x q : P) : Prop :=
 M5 x ≠ M5 q ∧ ev w x ≠ ev w q ∧ ∀ v ∈ S, v ≠ w → ev v x = ev v q
def m2 (S : Finset W) (w : W) (x : P) : Prop := ∃ q, s6 ev M5 S w x q
def H8 (S : Finset W) (i j : W) : Prop :=
  i ≠ j ∧ ∃ x y, m2 ev M5 S i x ∧ m2 ev M5 S j x ∧ m2 ev M5 S i y ∧ m2 ev M5 S j y ∧
    (ev i x ≠ ev i y ∨ ev j x ≠ ev j y)
def K3 (S : Finset W) (w : W) : Prop :=
 ∃ x y, m2 ev M5 S w x ∧ m2 ev M5 S w y ∧ M5 x = M5 y ∧ ev w x ≠ ev w y
def u9 (S C : Finset W) (β : Bool) : Prop :=
 C ⊆ S ∧ (∀ i ∈ C, ∀ j ∈ C, i ≠ j → H8 ev M5 S i j) ∧ (β = true → ∀ i ∈ C, K3 ev M5 S i)
def Sep (S : Finset W) : Prop := ∀ x q, M5 x ≠ M5 q → ∃ w ∈ S, ev w x ≠ ev w q
def T2 (ok : W → Prop) (S S' : Finset W) : Prop :=
 ∃ a z k, a ∈ S ∧ z ∉ S ∧ ok z ∧ (∀ x, ev z x = !ev a x) ∧ S' = insert z (O0 k a S)
def D4 (ok : W → Prop) (S S' : Finset W) : Prop :=
  ∃ a d g c w1 a8, a ∈ S ∧ d ∈ S ∧ a ≠ d ∧ g ∉ S ∧ ok g ∧ (∀ x, ev g x = w0 c (ev a x) (ev d x)) ∧
    S' = insert g (O0 a8 d (O0 w1 a S))
def Closed (ok : W → Prop) (b5 : W) (Q : Finset W → Nat → Nat → Prop) : Prop :=
  (∀ b t, Q {b5} b t) ∧ (∀ S S' b t, T2 ev ok S S' → Q S' b t → Q S b (t + 1)) ∧
    (∀ S S' b t, D4 ev ok S S' → Q S' b t → Q S (b + 1) t)
def N8 (ok : W → Prop) (b5 : W) (S : Finset W) (b t : Nat) : Prop :=
 ∀ Q, Closed ev ok b5 Q → Q S b t
def W7 (S S' : Finset W) (w w' : W) : Prop :=
  (∀ x, m2 ev M5 S w x → m2 ev M5 S' w' x) ∧
    (∀ x y, m2 ev M5 S w x → m2 ev M5 S w y → ev w x ≠ ev w y → ev w' x ≠ ev w' y)
theorem f3 {S S' : Finset W} {i j i' e9 : W} (h : H8 ev M5 S i j) (hi : W7 ev M5 S S' i i')
  (hj : W7 ev M5 S S' j e9) (l9 : i' ≠ e9) : H8 ev M5 S' i' e9 := by
 obtain ⟨-, x, y, h1, h2, d6, A5, h5⟩ := h
 refine ⟨l9, x, y, hi.1 x h1, hj.1 x h2, hi.1 y d6, hj.1 y A5, ?_⟩
 rcases h5 with h5 | h5
 ·exact Or.inl (hi.2 x y h1 d6 h5)
 ·exact Or.inr (hj.2 x y h2 A5 h5)
theorem e88 {S : Finset W} {i j : W} (h : H8 ev M5 S i j) : H8 ev M5 S j i := by
 obtain ⟨l9, x, y, h1, h2, d6, A5, h5⟩ := h
 exact ⟨Ne.symm l9, x, y, h2, h1, A5, d6, h5.symm⟩
theorem p7 {S S' : Finset W} {w w' : W} (h : K3 ev M5 S w) (hw : W7 ev M5 S S' w w') :
  K3 ev M5 S' w' := by
 obtain ⟨x, y, h1, h2, d6, A5⟩ := h
 exact ⟨x, y, hw.1 x h1, hw.1 y h2, d6, hw.2 x y h1 h2 A5⟩
theorem X3 {S S' C D : Finset W} {β : Bool} (h : u9 ev M5 S C β) (hD : D ⊆ C)
  (k9 : ∀ w ∈ D, w ∈ S' ∧ W7 ev M5 S S' w w) : u9 ev M5 S' D β := by
 refine ⟨fun w hw => (k9 w hw).1, fun i hi j hj hij => ?_, fun hb i hi => ?_⟩
 ·exact f3 ev M5 (h.2.1 i (hD hi) j (hD hj) hij) (k9 i hi).2 (k9 j hj).2 hij
 ·exact p7 ev M5 (h.2.2 hb i (hD hi)) (k9 i hi).2
theorem d1 {S S' C D : Finset W} {β : Bool} {e g : W} (h : u9 ev M5 S C β) (hD : D ⊆ C)
  (k9 : ∀ w ∈ D, w ∈ S' ∧ W7 ev M5 S S' w w) (he : e ∈ C) (W44 : e ∉ D) (hg : g ∈ S')
  (P6 : g ∉ D) (u6 : W7 ev M5 S S' e g) : u9 ev M5 S' (insert g D) β := by
 refine ⟨?_, ?_, ?_⟩
 ·intro w hw
  rcases Finset.mem_insert.1 hw with h1 | hw
  ·exact h1 ▸ hg
  ·exact (k9 w hw).1
 ·intro i Q20 j S98 hij
  rcases Finset.mem_insert.1 Q20 with h1 | hi <;> rcases Finset.mem_insert.1 S98 with h2 | hj
  ·exact absurd (h1.trans h2.symm) hij
  ·rw [h1] at hij ⊢
   exact f3 ev M5 (h.2.1 e he j (hD hj) (fun d6 => W44 (d6 ▸ hj))) u6 (k9 j hj).2 hij
  ·rw [h2] at hij ⊢
   exact f3 ev M5 (h.2.1 i (hD hi) e he (fun d6 => W44 (d6 ▸ hi))) (k9 i hi).2 u6 hij
  ·exact f3 ev M5 (h.2.1 i (hD hi) j (hD hj) hij) (k9 i hi).2 (k9 j hj).2 hij
 ·intro hb i hi
  rcases Finset.mem_insert.1 hi with h1 | hi
  ·subst h1
   exact p7 ev M5 (h.2.2 hb e he) u6
  ·exact p7 ev M5 (h.2.2 hb i (hD hi)) (k9 i hi).2
theorem T63 {S S' : Finset W} {a d g u : W} {c : Bool}
  (hg : ∀ x, ev g x = w0 c (ev a x) (ev d x)) (w6 : ∀ v ∈ S', v ≠ g → v ∈ S)
  (ha : a ∈ S) (hd : d ∈ S) (i1 : u ≠ a) (x44 : u ≠ d) : W7 ev M5 S S' u u := by
 refine ⟨fun x ⟨q, h1, h2, d6⟩ => ⟨q, h1, h2, fun v hv a6 => ?_⟩, fun x y _ _ h => h⟩
 by_cases C5 : v = g
 ·subst C5
  rw [hg, hg, d6 a ha (Ne.symm i1), d6 d hd (Ne.symm x44)]
 ·exact d6 v (w6 v hv C5) a6
theorem f1 {S S' : Finset W} {a d g : W} {c : Bool}
  (hg : ∀ x, ev g x = w0 c (ev a x) (ev d x)) (hd : d ∈ S) (O4 : d ≠ a)
  (w6 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a) (Z9 : Sep ev M5 S') :
  ∀ x q, s6 ev M5 S a x q → s6 ev M5 S' g x q ∧ ev g x = ev a x ∧ ev g q = ev a q ∧ ev d x = !c := by
 intro x q ⟨h1, h2, d6⟩
 have v8 : ev d x = ev d q := d6 d hd O4
 have Q0 : ev g x ≠ ev g q := by
  obtain ⟨w, hw, l9⟩ := Z9 x q h1
  by_cases o7 : w = g
  ·exact o7 ▸ l9
  ·exact absurd (d6 w (w6 w hw o7).1 (w6 w hw o7).2) l9
 rw [hg, hg, v8] at Q0
 obtain ⟨e1, e2, e8⟩ := w45 Q0
 refine ⟨⟨h1, ?_, fun v hv C5 => d6 v (w6 v hv C5).1 (w6 v hv C5).2⟩, ?_, ?_, ?_⟩
 ·rw [hg, hg, v8]; exact Q0
 ·rw [hg, v8]; exact e1
 ·rw [hg]; exact e2
 ·rw [v8]; exact e8
theorem y3 {S S' : Finset W} {a d g : W} {c : Bool}
  (hg : ∀ x, ev g x = w0 c (ev a x) (ev d x)) (hd : d ∈ S) (O4 : d ≠ a)
  (w6 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a) (Z9 : Sep ev M5 S') : W7 ev M5 S S' a g := by
 have H := f1 ev M5 hg hd O4 w6 Z9
 refine ⟨fun x ⟨q, hq⟩ => ⟨q, (H x q hq).1⟩, fun x y ⟨q, hq⟩ ⟨r, K5⟩ l9 => ?_⟩
 rw [(H x q hq).2.1, (H y r K5).2.1]
 exact l9
theorem S55 {S S' : Finset W} {a d g : W} {c : Bool}
  (hg : ∀ x, ev g x = w0 c (ev a x) (ev d x)) (ha : a ∈ S) (hd : d ∈ S) (p5 : a ≠ d)
  (w6 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a ∧ v ≠ d) (Z9 : Sep ev M5 S') : ¬ H8 ev M5 S a d := by
 have J63 := f1 ev M5 hg hd (Ne.symm p5) (fun v hv C5 => ⟨(w6 v hv C5).1, (w6 v hv C5).2.1⟩) Z9
 have hg' : ∀ x, ev g x = w0 c (ev d x) (ev a x) := fun x => by rw [hg, k2]
 have n12 := f1 ev M5 hg' ha p5 (fun v hv C5 => ⟨(w6 v hv C5).1, (w6 v hv C5).2.2⟩) Z9
 rintro ⟨-, x, y, ⟨n7, s1⟩, ⟨t8, s2⟩, ⟨w5, C7⟩, ⟨f96, n9⟩, h5⟩
 have e1 := (J63 x n7 s1).2.2.2
 have e2 := (n12 x t8 s2).2.2.2
 have e8 := (J63 y w5 C7).2.2.2
 have T0 := (n12 y f96 n9).2.2.2
 rcases h5 with h5 | h5
 ·exact h5 (e2.trans T0.symm)
 ·exact h5 (e1.trans e8.symm)
theorem b20 {S S' : Finset W} {a z u : W} (u4 : ∀ x, ev z x = !ev a x)
  (w6 : ∀ v ∈ S', v ≠ z → v ∈ S) (ha : a ∈ S) (i1 : u ≠ a) : W7 ev M5 S S' u u := by
 refine ⟨fun x ⟨q, h1, h2, d6⟩ => ⟨q, h1, h2, fun v hv a6 => ?_⟩, fun x y _ _ h => h⟩
 by_cases G0 : v = z
 ·subst G0
  rw [u4, u4, d6 a ha (Ne.symm i1)]
 ·exact d6 v (w6 v hv G0) a6
theorem x81 {S S' : Finset W} {a z : W} (u4 : ∀ x, ev z x = !ev a x)
  (w6 : ∀ v ∈ S', v ≠ z → v ∈ S ∧ v ≠ a) : W7 ev M5 S S' a z := by
 refine ⟨fun x ⟨q, h1, h2, d6⟩ => ⟨q, h1, ?_, fun v hv G0 => d6 v (w6 v hv G0).1 (w6 v hv G0).2⟩,
  fun x y _ _ h => ?_⟩
 ·rw [u4, u4]; exact f2 h2
 ·rw [u4, u4]; exact f2 h
theorem p40 {S S' C : Finset W} {a d g : W} {c w1 a8 β : Bool}
  (hg : ∀ x, ev g x = w0 c (ev a x) (ev d x)) (ha : a ∈ S) (hd : d ∈ S) (p5 : a ≠ d) (w2 : g ∉ S)
  (x2 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ (v = a → w1 = true) ∧ (v = d → a8 = true))
  (J8 : ∀ v ∈ S, v ≠ a → v ≠ d → v ∈ S') (F5 : g ∈ S')
  (Z9 : Sep ev M5 S') (hC : u9 ev M5 S C β) :
  ∃ C', u9 ev M5 S' C' β ∧ C.card ≤ C'.card + b0 w1 + b0 a8 := by
 have M6 : (C.erase a).erase d ⊆ C := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
 have P6 : g ∉ (C.erase a).erase d := fun h => w2 (hC.1 (M6 h))
 have tail : ∀ w ∈ (C.erase a).erase d, w ∈ S' ∧ W7 ev M5 S S' w w := by
  intro w hw
  obtain ⟨t75, hw⟩ := Finset.mem_erase.1 hw
  obtain ⟨i0, hw⟩ := Finset.mem_erase.1 hw
  exact ⟨J8 w (hC.1 hw) i0 t75, T63 ev M5 hg (fun v hv C5 => (x2 v hv C5).1) ha hd i0 t75⟩
 have hg' : ∀ x, ev g x = w0 c (ev d x) (ev a x) := fun x => by rw [hg, k2]
 have d43 := V1 (C.erase a) d
 have a44 := V1 C a
 have Z8 := Finset.card_insert_of_notMem P6
 have y11 : a ∉ (C.erase a).erase d := fun h => Finset.notMem_erase a C (Finset.mem_of_mem_erase h)
 have X14 : d ∉ (C.erase a).erase d := Finset.notMem_erase d _
 cases w1 <;> cases a8
 ·have C2 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a := fun v hv C5 =>
   ⟨(x2 v hv C5).1, fun h => Bool.false_ne_true ((x2 v hv C5).2.1 h)⟩
  have o2 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ d := fun v hv C5 =>
   ⟨(x2 v hv C5).1, fun h => Bool.false_ne_true ((x2 v hv C5).2.2 h)⟩
  have W8 := y3 ev M5 hg hd (Ne.symm p5) C2 Z9
  have TD := y3 ev M5 hg' ha p5 o2 Z9
  by_cases O9 : a ∈ C
  ·have b1 : d ∉ C := fun b1 => S55 ev M5 hg ha hd p5
    (fun v hv C5 => ⟨(C2 v hv C5).1, (C2 v hv C5).2, (o2 v hv C5).2⟩) Z9 (hC.2.1 a O9 d b1 p5)
   refine ⟨_, d1 ev M5 hC M6 tail O9 y11 F5 P6 W8, ?_⟩
   rw [Finset.erase_eq_of_notMem (fun h => b1 (Finset.mem_of_mem_erase h))] at Z8 ⊢
   simp only [b0]
   omega
  ·by_cases b1 : d ∈ C
   ·refine ⟨_, d1 ev M5 hC M6 tail b1 X14 F5 P6 TD, ?_⟩
    rw [Finset.erase_eq_of_notMem O9] at Z8 d43 ⊢
    simp only [b0]
    omega
   ·refine ⟨_, X3 ev M5 hC M6 tail, ?_⟩
    rw [Finset.erase_eq_of_notMem O9, Finset.erase_eq_of_notMem b1]
    simp only [b0]
    omega
 ·have C2 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a := fun v hv C5 =>
   ⟨(x2 v hv C5).1, fun h => Bool.false_ne_true ((x2 v hv C5).2.1 h)⟩
  have W8 := y3 ev M5 hg hd (Ne.symm p5) C2 Z9
  by_cases O9 : a ∈ C
  ·refine ⟨_, d1 ev M5 hC M6 tail O9 y11 F5 P6 W8, ?_⟩
   simp only [b0]
   omega
  ·refine ⟨_, X3 ev M5 hC M6 tail, ?_⟩
   rw [Finset.erase_eq_of_notMem O9] at d43 ⊢
   simp only [b0]
   omega
 ·have o2 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ d := fun v hv C5 =>
   ⟨(x2 v hv C5).1, fun h => Bool.false_ne_true ((x2 v hv C5).2.2 h)⟩
  have TD := y3 ev M5 hg' ha p5 o2 Z9
  by_cases b1 : d ∈ C
  ·refine ⟨_, d1 ev M5 hC M6 tail b1 X14 F5 P6 TD, ?_⟩
   simp only [b0]
   omega
  ·refine ⟨_, X3 ev M5 hC M6 tail, ?_⟩
   rw [Finset.erase_eq_of_notMem (fun h => b1 (Finset.mem_of_mem_erase h))]
   simp only [b0]
   omega
 ·refine ⟨_, X3 ev M5 hC M6 tail, ?_⟩
  simp only [b0]
  omega
theorem F99 {S S' C : Finset W} {a z : W} {k β : Bool}
  (u4 : ∀ x, ev z x = !ev a x) (ha : a ∈ S) (T9 : z ∉ S)
  (x2 : ∀ v ∈ S', v ≠ z → v ∈ S ∧ (v = a → k = true))
  (J8 : ∀ v ∈ S, v ≠ a → v ∈ S') (X15 : z ∈ S') (hC : u9 ev M5 S C β) :
  ∃ C', u9 ev M5 S' C' β ∧ C.card ≤ C'.card + b0 k := by
 have M6 : C.erase a ⊆ C := Finset.erase_subset _ _
 have N32 : z ∉ C.erase a := fun h => T9 (hC.1 (M6 h))
 have tail : ∀ w ∈ C.erase a, w ∈ S' ∧ W7 ev M5 S S' w w := by
  intro w hw
  obtain ⟨i0, hw⟩ := Finset.mem_erase.1 hw
  exact ⟨J8 w (hC.1 hw) i0, b20 ev M5 u4 (fun v hv G0 => (x2 v hv G0).1) ha i0⟩
 have a44 := V1 C a
 have Z8 := Finset.card_insert_of_notMem N32
 cases k
 ·have C2 : ∀ v ∈ S', v ≠ z → v ∈ S ∧ v ≠ a := fun v hv G0 =>
   ⟨(x2 v hv G0).1, fun h => Bool.false_ne_true ((x2 v hv G0).2 h)⟩
  by_cases O9 : a ∈ C
  ·refine ⟨_, d1 ev M5 hC M6 tail O9 (Finset.notMem_erase a C) X15 N32
    (x81 ev M5 u4 C2), ?_⟩
   simp only [b0]
   omega
  ·refine ⟨_, X3 ev M5 hC M6 tail, ?_⟩
   rw [Finset.erase_eq_of_notMem O9]
   simp only [b0]
   omega
 ·refine ⟨_, X3 ev M5 hC M6 tail, ?_⟩
  simp only [b0]
  omega
def Bound (S : Finset W) (b : Nat) : Prop :=
 Sep ev M5 S ∧ ∀ C β, u9 ev M5 S C β → S.card + C.card + b0 β ≤ b + 2
theorem h41 (b5 : W) (z4 : ∀ x, ev b5 x = M5 x) (b : Nat) : Bound ev M5 {b5} b := by
 refine ⟨fun x q U3 => ⟨b5, Finset.mem_singleton_self _, by rw [z4, z4]; exact U3⟩, fun C β hC => ?_⟩
 have h1 : C.card ≤ 1 := by
  have := Finset.card_le_card hC.1
  rwa [Finset.card_singleton] at this
 rw [Finset.card_singleton]
 cases β
 ·simp only [b0]
  omega
 ·have f6 : C = ∅ := by
   rw [Finset.eq_empty_iff_forall_notMem]
   intro i hi
   have h13 := Finset.mem_singleton.1 (hC.1 hi)
   obtain ⟨x, y, -, -, k8, l9⟩ := hC.2.2 rfl i hi
   rw [h13, z4, z4] at l9
   exact l9 k8
  subst f6
  simp only [b0, Finset.card_empty]
  omega
theorem l91 (ok : W → Prop) {S S' : Finset W} {b : Nat} (hs : T2 ev ok S S')
    (h : Bound ev M5 S' b) : Bound ev M5 S b := by
  obtain ⟨a, z, k, ha, T9, -, u4, rfl⟩ := hs
  obtain ⟨Z9, l7⟩ := h
  have Q43 : z ∉ O0 k a S := fun h => T9 (B1.1 h).1
  have H7 := Finset.card_insert_of_notMem Q43
  have t4 := W6 k ha
  refine ⟨fun x q U3 => ?_, fun C β hC => ?_⟩
  · obtain ⟨w, hw, l9⟩ := Z9 x q U3
    rcases Finset.mem_insert.1 hw with h1 | hw
    · subst h1
      exact ⟨a, ha, fun h2 => l9 (by rw [u4, u4, h2])⟩
    · exact ⟨w, (B1.1 hw).1, l9⟩
  · obtain ⟨C', Z0, hle⟩ := F99 ev M5 u4 ha T9
      (fun v hv G0 => by
        rcases Finset.mem_insert.1 hv with h1 | hv
        · exact absurd h1 G0
        · exact B1.1 hv)
      (fun v hv Q6 => Finset.mem_insert_of_mem (B1.2 ⟨hv, fun h => absurd h Q6⟩))
      (Finset.mem_insert_self _ _) hC
    have := l7 C' β Z0
    omega
theorem Z87 (ok : W → Prop) {S S' : Finset W} {b : Nat} (hs : D4 ev ok S S')
    (h : Bound ev M5 S' b) : Bound ev M5 S (b + 1) := by
  obtain ⟨a, d, g, c, w1, a8, ha, hd, p5, w2, -, hg, rfl⟩ := hs
  obtain ⟨Z9, l7⟩ := h
  have hd' : d ∈ O0 w1 a S := B1.2 ⟨hd, fun h => absurd h (Ne.symm p5)⟩
  have c58 : g ∉ O0 a8 d (O0 w1 a S) := fun h => w2 (B1.1 (B1.1 h).1).1
  have H7 := Finset.card_insert_of_notMem c58
  have t4 := W6 a8 hd'
  have G59 := W6 w1 ha
  refine ⟨fun x q U3 => ?_, fun C β hC => ?_⟩
  · obtain ⟨w, hw, l9⟩ := Z9 x q U3
    rcases Finset.mem_insert.1 hw with h1 | hw
    · subst h1
      by_cases e1 : ev a x = ev a q
      · by_cases e2 : ev d x = ev d q
        · exact (l9 (by rw [hg, hg, e1, e2])).elim
        · exact ⟨d, hd, e2⟩
      · exact ⟨a, ha, e1⟩
    · exact ⟨w, (B1.1 (B1.1 hw).1).1, l9⟩
  · obtain ⟨C', Z0, hle⟩ := p40 ev M5 hg ha hd p5 w2
      (fun v hv C5 => by
        rcases Finset.mem_insert.1 hv with h1 | hv
        · exact absurd h1 C5
        · have h2 := B1.1 hv
          have d6 := B1.1 h2.1
          exact ⟨d6.1, d6.2, h2.2⟩)
      (fun v hv Q6 F95 => Finset.mem_insert_of_mem
        (B1.2 ⟨B1.2 ⟨hv, fun h => absurd h Q6⟩, fun h => absurd h F95⟩))
      (Finset.mem_insert_self _ _) Z9 hC
    have := l7 C' β Z0
    omega
theorem n4 (ok : W → Prop) (b5 : W) (z4 : ∀ x, ev b5 x = M5 x) {S : Finset W} {b t : Nat}
    (h : N8 ev ok b5 S b t) : Bound ev M5 S b :=
  h (fun S b _ => Bound ev M5 S b)
    ⟨fun b _ => h41 ev M5 b5 z4 b, fun _ _ _ _ hs h => l91 ev M5 ok hs h,
      fun _ _ _ _ hs h => Z87 ev M5 ok hs h⟩
def e49 (S : Finset W) : Prop := ∀ x q, M5 x = true → M5 q = false → ∃ w ∈ S, ev w x = true ∧ ev w q = false
theorem Z70 (ok : W → Prop) (b5 : W) (z4 : ∀ x, ev b5 x = M5 x) {S : Finset W} {b : Nat}
  (h : N8 ev ok b5 S b 0) : e49 ev M5 S := by
 refine h (fun S _ t => t = 0 → e49 ev M5 S) ⟨?_, ?_, ?_⟩ rfl
 ·intro _ _ _ x q hx hq
  exact ⟨b5, Finset.mem_singleton_self _, by rw [z4]; exact hx, by rw [z4]; exact hq⟩
 ·intro _ _ _ t _ _ f6
  exact absurd f6 (Nat.succ_ne_zero t)
 ·intro S S' _ _ hs T7 f6 x q hx hq
  obtain ⟨a, d, g, c, w1, a8, ha, hd, -, -, -, hg, rfl⟩ := hs
  obtain ⟨w, hw, h1, h2⟩ := T7 f6 x q hx hq
  rcases Finset.mem_insert.1 hw with e | hw
  ·rw [e, hg] at h1 h2
   rcases P16 h1 h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
   ·exact ⟨a, ha, e1, e2⟩
   ·exact ⟨d, hd, e1, e2⟩
  ·exact ⟨w, (B1.1 (B1.1 hw).1).1, h1, h2⟩
end g49
end z6
namespace z6
def R5 : Nat := 18446744073709551615
theorem K2 : R5 = 2 ^ 64 - 1 := by decide
theorem V7 (i : Nat) : R5.testBit i = decide (i < 64) := by
 rw [K2]
 exact Nat.testBit_two_pow_sub_one 64 i
def K4 (v r : Nat) : Nat := if v.testBit r then v ^^^ R5 else v
theorem C3 {v r q : Nat} (hq : q < 64) : (K4 v r).testBit q = true ↔ v.testBit q ≠ v.testBit r := by
 unfold K4
 by_cases h : v.testBit r
 ·simp [h, Nat.testBit_xor, V7, hq]
 ·simp [h]
def notM (c : Nat) : Nat := R5 ^^^ (c &&& R5)
theorem c23 (c q : Nat) : (notM c).testBit q = true ↔ q < 64 ∧ c.testBit q = false := by
 unfold notM
 by_cases hq : q < 64
 ·simp [Nat.testBit_xor, Nat.testBit_and, V7, hq]
 ·simp [Nat.testBit_xor, Nat.testBit_and, V7, hq]
def cc (r : Nat) : List Nat → Nat → Nat → Nat
 | [], _, B4 => B4
 | v :: l, m5, B4 => cc r l (m5 ||| K4 v r) (B4 ||| (m5 &&& K4 v r))
theorem I28 (r q : Nat) : ∀ (l : List Nat) (m5 B4 : Nat), B4.testBit q = true → (cc r l m5 B4).testBit q = true
  | [], _, _, h => h
  | v :: l, m5, B4, h => by
    simp only [cc]
    exact I28 r q l _ _ (by simp [Nat.testBit_or, h])
theorem k1 (r q : Nat) : ∀ (l : List Nat) (m5 B4 u : Nat), m5.testBit q = true → u ∈ l →
    (K4 u r).testBit q = true → (cc r l m5 B4).testBit q = true
  | [], _, _, _, _, hu, _ => by simp at hu
  | v :: l, m5, B4, u, h1, hu, h2 => by
    simp only [cc]
    rcases List.mem_cons.1 hu with rfl | hu
    · exact I28 r q l _ _ (by simp [Nat.testBit_or, Nat.testBit_and, h1, h2])
    · exact k1 r q l _ _ u (by simp [Nat.testBit_or, h1]) hu h2
theorem k51 (r q : Nat) : ∀ (l : List Nat) (m5 B4 u v : Nat), u ∈ l → v ∈ l → u ≠ v →
    (K4 u r).testBit q = true → (K4 v r).testBit q = true → (cc r l m5 B4).testBit q = true
  | [], _, _, _, _, hu, _, _, _, _ => by simp at hu
  | w :: l, m5, B4, u, v, hu, hv, X8, h1, h2 => by
    simp only [cc]
    rcases List.mem_cons.1 hu with rfl | hu'
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact absurd rfl X8
      · exact k1 r q l _ _ v (by simp [Nat.testBit_or, h1]) hv' h2
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact k1 r q l _ _ u (by simp [Nat.testBit_or, h2]) hu' h1
      · exact k51 r q l _ _ u v hu' hv' X8 h1 h2
def O5 (S : List Nat) : Nat → Nat → List Nat
 | _, 0 => []
 | r, n + 1 => cc r S 0 0 :: O5 S (r + 1) n
def B5 (T k c r : Nat) : Bool := (K4 T r &&& K4 k r &&& notM c) != 0
def o4 (T k : Nat) : Nat → List Nat → Nat
 | _, [] => 0
 | r, c :: cs => (if B5 T k c r then 2 ^ r else 0) ||| o4 T k (r + 1) cs
theorem X74 (T k : Nat) (S : List Nat) (p : Nat) : ∀ n r, (o4 T k r (O5 S r n)).testBit p = true →
    r ≤ p ∧ p < r + n ∧ B5 T k (cc p S 0 0) p = true := by
  intro n
  induction n with
  | zero => intro r h; simp [O5, o4] at h
  | succ n Z2 =>
    intro r h
    simp only [O5, o4, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · rw [Nat.testBit_two_pow] at h
        have e := of_decide_eq_true h
        subst e
        exact ⟨Nat.le_refl _, by omega, by assumption⟩
      · simp at h
    · obtain ⟨h1, h2, d6⟩ := Z2 (r + 1) h
      exact ⟨by omega, by omega, d6⟩
def J6 (w : Nat) (x : Fin 64) : Bool := w.testBit x.val
def U9 (T : Nat) (x : Fin 64) : Bool := T.testBit x.val
theorem N0 {T k p : Nat} {S : List Nat} (hk : k ∈ S) (hp : p < 64)
  (h : B5 T k (cc p S 0 0) p = true) : m2 J6 (U9 T) S.toFinset k ⟨p, hp⟩ := by
 unfold B5 at h
 obtain ⟨q, hq⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.1 h)
 simp only [Nat.testBit_and, Bool.and_eq_true] at hq
 obtain ⟨⟨h1, h2⟩, d6⟩ := hq
 obtain ⟨J4, hc⟩ := (c23 _ _).1 d6
 refine ⟨⟨q, J4⟩, ?_, ?_, ?_⟩
 ·show T.testBit p ≠ T.testBit q
  exact fun e => ((C3 J4).1 h1) e.symm
 ·show k.testBit p ≠ k.testBit q
  exact fun e => ((C3 J4).1 h2) e.symm
 ·intro v hv W24
  show v.testBit p = v.testBit q
  by_contra l9
  have A5 : (K4 v p).testBit q = true := (C3 J4).2 (fun e => l9 e.symm)
  have h5 := k51 p q S 0 0 k v hk (List.mem_toFinset.1 hv) (Ne.symm W24) h2 A5
  rw [hc] at h5
  exact Bool.false_ne_true h5
def r5 (s w : Nat) : Bool := (s &&& R5 &&& w) != 0 && (s &&& notM w) != 0
theorem V86 {s w : Nat} (h : r5 s w = true) : ∃ x y, x < 64 ∧ y < 64 ∧ s.testBit x = true ∧
  s.testBit y = true ∧ w.testBit x ≠ w.testBit y := by
 simp only [r5, Bool.and_eq_true] at h
 obtain ⟨h1, h2⟩ := h
 obtain ⟨x, hx⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.1 h1)
 obtain ⟨y, hy⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.1 h2)
 simp only [Nat.testBit_and, Bool.and_eq_true, V7, decide_eq_true_eq] at hx hy
 obtain ⟨⟨S67, j4⟩, e26⟩ := hx
 obtain ⟨u69, L44⟩ := hy
 obtain ⟨H76, r79⟩ := (c23 _ _).1 L44
 exact ⟨x, y, j4, H76, S67, u69, by rw [e26, r79]; decide⟩
def n5 (T : Nat) (S : List Nat) (k : Nat) : Nat := o4 T k 0 (O5 S 0 64)
theorem o9 {T k p : Nat} {S : List Nat} (hk : k ∈ S) (h : (n5 T S k).testBit p = true) :
  ∃ hp : p < 64, m2 J6 (U9 T) S.toFinset k ⟨p, hp⟩ := by
 obtain ⟨-, h2, d6⟩ := X74 T k S p 64 0 h
 have hp : p < 64 := by omega
 exact ⟨hp, N0 hk hp d6⟩
def E65 (w s w' s' : Nat) : Bool := r5 (s &&& s') w || r5 (s &&& s') w'
theorem K9 {T : Nat} {S : List Nat} {i j : Nat} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
  (h : E65 i (n5 T S i) j (n5 T S j) = true) : H8 J6 (U9 T) S.toFinset i j := by
 have key : ∀ w, r5 (n5 T S i &&& n5 T S j) w = true → ∃ x y : Fin 64,
   m2 J6 (U9 T) S.toFinset i x ∧ m2 J6 (U9 T) S.toFinset j x ∧
   m2 J6 (U9 T) S.toFinset i y ∧ m2 J6 (U9 T) S.toFinset j y ∧
   w.testBit x.val ≠ w.testBit y.val := by
  intro w hw
  obtain ⟨x, y, hx, hy, V0, i7, l9⟩ := V86 hw
  simp only [Nat.testBit_and, Bool.and_eq_true] at V0 i7
  obtain ⟨_, s1⟩ := o9 hi V0.1
  obtain ⟨_, s2⟩ := o9 hj V0.2
  obtain ⟨_, C7⟩ := o9 hi i7.1
  obtain ⟨_, n9⟩ := o9 hj i7.2
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩, s1, s2, C7, n9, l9⟩
 simp only [E65, Bool.or_eq_true] at h
 rcases h with h | h
 ·obtain ⟨x, y, s1, s2, C7, n9, l9⟩ := key i h
  exact ⟨hij, x, y, s1, s2, C7, n9, Or.inl l9⟩
 ·obtain ⟨x, y, s1, s2, C7, n9, l9⟩ := key j h
  exact ⟨hij, x, y, s1, s2, C7, n9, Or.inr l9⟩
def N9 : List Nat → Bool
 | [] => true
 | x :: l => l.all (fun y => x != y) && N9 l
theorem s83 : ∀ l : List Nat, N9 l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    simp only [N9, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
    exact List.nodup_cons.2 ⟨fun hx => h.1 x hx rfl, s83 l h.2⟩
end z6
namespace B9
open z6
section b61
variable {W P : Type} [DecidableEq W] (ev : W → P → Bool) (M5 : P → Bool)
def Le (S : Finset W) (p q : P) : Prop := ∀ w ∈ S, ev w p = true → ev w q = true
def Q4 (S : Finset W) : Nat → P → Prop
 | 0, _ => True
 | n + 1, r => ∃ p q, Q4 S n p ∧ M5 p = true ∧ Le ev S p q ∧ M5 q = false ∧ Le ev S q r
theorem M63 {S : Finset W} {p q r : P} (h1 : Le ev S p q) (h2 : Le ev S q r) : Le ev S p r :=
 fun w hw h => h2 w hw (h1 w hw h)
theorem K83 {S : Finset W} (n : Nat) : ∀ {p r : P}, Q4 ev M5 S n p → Le ev S p r → Q4 ev M5 S n r := by
  cases n with
  | zero => intro _ _ _ _; exact trivial
  | succ n =>
    intro p r h t24
    obtain ⟨I6, q, h1, h2, d6, A5, h5⟩ := h
    exact ⟨I6, q, h1, h2, d6, A5, M63 ev h5 t24⟩
theorem b4 {S : Finset W} : ∀ (n m : Nat) {r : P}, m ≤ n → Q4 ev M5 S n r → Q4 ev M5 S m r
  | 0, m, r, hm, _ => by
    have : m = 0 := by omega
    subst this; exact trivial
  | n + 1, m, r, hm, h => by
    by_cases e : m = n + 1
    · subst e; exact h
    · obtain ⟨p, q, h1, h2, d6, A5, h5⟩ := h
      exact b4 n m (by omega) (K83 ev M5 n h1 (M63 ev d6 h5))
theorem e68 {S S' : Finset W} (z5 : ∀ p q, Le ev S p q → Le ev S' p q) :
    ∀ (n : Nat) {r : P}, Q4 ev M5 S n r → Q4 ev M5 S' n r
  | 0, _, _ => trivial
  | n + 1, _, h => by
    obtain ⟨p, q, h1, h2, d6, A5, h5⟩ := h
    exact ⟨p, q, e68 z5 n h1, h2, z5 _ _ d6, A5, z5 _ _ h5⟩
theorem R4 {S : Finset W} {a z : W} {k : Bool} (u4 : ∀ x, ev z x = !ev a x) {p q : P}
  (h : Le ev S p q) (e : ev a p = ev a q) : Le ev (insert z (O0 k a S)) p q := by
 intro w hw hp
 rcases Finset.mem_insert.1 hw with h1 | hw
 ·subst h1
  rw [u4] at hp ⊢
  rw [← e]; exact hp
 ·exact h w (B1.1 hw).1 hp
theorem U8 {S : Finset W} {a z : W} {k : Bool} (u4 : ∀ x, ev z x = !ev a x) (ha : a ∈ S) :
    ∀ (n : Nat) {r : P}, Q4 ev M5 S n r → ev a r = false → Q4 ev M5 (insert z (O0 k a S)) n r
  | 0, _, _, _ => trivial
  | n + 1, r, h, K5 => by
    obtain ⟨p, q, h1, h2, d6, A5, h5⟩ := h
    have hq : ev a q = false := by
      cases e : ev a q
      · rfl
      · rw [h5 a ha e] at K5; exact absurd K5 Bool.noConfusion
    have hp : ev a p = false := by
      cases e : ev a p
      · rfl
      · rw [d6 a ha e] at hq; exact absurd hq Bool.noConfusion
    exact ⟨p, q, U8 u4 ha n h1 hp, h2, R4 ev u4 d6 (hp.trans hq.symm),
      A5, R4 ev u4 h5 (hq.trans K5.symm)⟩
theorem z15 {S : Finset W} {a z : W} {k : Bool} (u4 : ∀ x, ev z x = !ev a x) (ha : a ∈ S) :
    ∀ (n : Nat) {r : P}, Q4 ev M5 S n r → ev a r = true →
      ∃ i j, n ≤ i + j + 1 ∧ (∃ s, Q4 ev M5 (insert z (O0 k a S)) i s) ∧ Q4 ev M5 (insert z (O0 k a S)) j r
  | 0, r, _, _ => ⟨0, 0, by omega, ⟨r, trivial⟩, trivial⟩
  | n + 1, r, h, K5 => by
    obtain ⟨p, q, h1, h2, d6, A5, h5⟩ := h
    cases e : ev a p
    · exact ⟨n, 0, by omega, ⟨p, U8 ev M5 u4 ha n h1 e⟩, trivial⟩
    · have eq : ev a q = true := d6 a ha e
      obtain ⟨i, j, hij, hs, hj⟩ := z15 u4 ha n h1 e
      exact ⟨i, j + 1, by omega, hs, ⟨p, q, hj, h2, R4 ev u4 d6 (e.trans eq.symm), A5,
        R4 ev u4 h5 (eq.trans K5.symm)⟩⟩
theorem c37 {c u v r7 L7 : Bool} (h1 : u = true → r7 = true) (h2 : v = true → L7 = true)
  (h : w0 c u v = true) : w0 c r7 L7 = true := by
 cases c <;> cases u <;> cases v <;> cases r7 <;> cases L7 <;> simp_all [w0]
theorem j76 (ok : W → Prop) (b5 : W) (z4 : ∀ x, ev b5 x = M5 x) {S : Finset W} {b t : Nat}
  (h : N8 ev ok b5 S b t) : ∀ r, ¬ Q4 ev M5 S (2 ^ t) r := by
 refine h (fun S _ t => ∀ r, ¬ Q4 ev M5 S (2 ^ t) r) ⟨?_, ?_, ?_⟩
 ·intro _ t r hd
  have h1 := b4 ev M5 (2 ^ t) 1 (Nat.one_le_two_pow) hd
  obtain ⟨p, q, -, h2, d6, A5, -⟩ := h1
  have := d6 b5 (Finset.mem_singleton_self _) (by rw [z4]; exact h2)
  rw [z4, A5] at this
  exact Bool.noConfusion this
 ·intro S S' _ t hs T7 r hd
  obtain ⟨a, z, k, ha, -, -, u4, rfl⟩ := hs
  cases e : ev a r
  ·exact T7 r (b4 ev M5 _ _ (by rw [Nat.pow_succ]; omega) (U8 ev M5 u4 ha _ hd e))
  ·obtain ⟨i, j, hij, ⟨s, hs⟩, hj⟩ := z15 ev M5 u4 ha _ hd e
   rw [Nat.pow_succ] at hij
   by_cases hi : 2 ^ t ≤ i
   ·exact T7 s (b4 ev M5 _ _ hi hs)
   ·exact T7 r (b4 ev M5 _ _ (by omega) hj)
 ·intro S S' _ t hs T7 r hd
  obtain ⟨a, d, g, c, w1, a8, ha, hd', -, -, -, hg, rfl⟩ := hs
  refine T7 r (e68 ev M5 ?_ _ hd)
  intro p q hpq w hw hp
  rcases Finset.mem_insert.1 hw with e | hw
  ·subst e
   rw [hg] at hp ⊢
   exact c37 (hpq a ha) (hpq d hd') hp
  ·exact hpq w (B1.1 (B1.1 hw).1).1 hp
end b61
abbrev k4 := Nat × Nat × Nat × Nat × Nat
theorem L5 (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or a b i
theorem A3 (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and a b i
theorem w3 (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor a b i
theorem R1 (a m i : Nat) : (Nat.shiftLeft a m).testBit i = (decide (i ≥ m) && a.testBit (i - m)) :=
 Nat.testBit_shiftLeft a
theorem Q56 (a m i : Nat) : (Nat.shiftRight a m).testBit i = a.testBit (m + i) := Nat.testBit_shiftRight a
def N2 (Y m : Nat) : Nat := Nat.lor Y (Nat.shiftLeft Y m)
def t9 (Y m : Nat) : Nat := Nat.lor Y (Nat.shiftRight Y m)
def T6 (s : Nat) : Nat → Nat → Nat
 | 0, X => X
 | k + 1, X => N2 (T6 s k X) (s * 2 ^ k)
def S5 (s : Nat) : Nat → Nat → Nat
 | 0, X => X
 | k + 1, X => t9 (S5 s k X) (s * 2 ^ k)
def i9 (X : Nat) : Nat := N2 (N2 (N2 (N2 (N2 (N2 X 1) 2) 4) 8) 16) 32
def O6 (X : Nat) : Nat := N2 (N2 (N2 (N2 (N2 (N2 X 64) 128) 256) 512) 1024) 2048
def D7 (X : Nat) : Nat := t9 (t9 (t9 (t9 (t9 (t9 X 1) 2) 4) 8) 16) 32
def J29 (X : Nat) : Nat := t9 (t9 (t9 (t9 (t9 (t9 X 64) 128) 256) 512) 1024) 2048
theorem z70 (s X : Nat) (k : Nat) : ∀ i, (T6 s k X).testBit i = true ↔
    ∃ j, j < 2 ^ k ∧ s * j ≤ i ∧ X.testBit (i - s * j) = true := by
  induction k with
  | zero =>
    intro i
    simp only [T6, Nat.pow_zero]
    constructor
    · intro h; exact ⟨0, by omega, by simp, by simpa using h⟩
    · rintro ⟨j, hj, -, h⟩
      have : j = 0 := by omega
      subst this; simpa using h
  | succ k Z2 =>
    intro i
    simp only [T6, N2, L5, R1, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Z2]
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    constructor
    · rintro (⟨j, hj, h1, h2⟩ | ⟨f6, j, hj, h1, h2⟩)
      · exact ⟨j, by omega, h1, h2⟩
      · refine ⟨j + 2 ^ k, by omega, ?_, ?_⟩
        · rw [Nat.mul_add]; omega
        · rw [Nat.mul_add, show i - (s * j + s * 2 ^ k) = i - s * 2 ^ k - s * j by omega]; exact h2
    · rintro ⟨j, hj, h1, h2⟩
      by_cases M9 : j < 2 ^ k
      · exact Or.inl ⟨j, M9, h1, h2⟩
      · obtain ⟨e9, rfl⟩ : ∃ e9, j = e9 + 2 ^ k := ⟨j - 2 ^ k, by omega⟩
        rw [Nat.mul_add] at h1 h2
        refine Or.inr ⟨by omega, e9, by omega, by omega, ?_⟩
        rw [show i - s * 2 ^ k - s * e9 = i - (s * e9 + s * 2 ^ k) by omega]; exact h2
theorem c50 (s X : Nat) (k : Nat) : ∀ i, (S5 s k X).testBit i = true ↔
    ∃ j, j < 2 ^ k ∧ X.testBit (i + s * j) = true := by
  induction k with
  | zero =>
    intro i
    simp only [S5, Nat.pow_zero]
    constructor
    · intro h; exact ⟨0, by omega, by simpa using h⟩
    · rintro ⟨j, hj, h⟩
      have : j = 0 := by omega
      subst this; simpa using h
  | succ k Z2 =>
    intro i
    simp only [S5, t9, L5, Q56, Bool.or_eq_true, Z2]
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    constructor
    · rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩)
      · exact ⟨j, by omega, h⟩
      · refine ⟨j + 2 ^ k, by omega, ?_⟩
        rw [Nat.mul_add, show i + (s * j + s * 2 ^ k) = s * 2 ^ k + i + s * j by omega]; exact h
    · rintro ⟨j, hj, h⟩
      by_cases M9 : j < 2 ^ k
      · exact Or.inl ⟨j, M9, h⟩
      · obtain ⟨e9, rfl⟩ : ∃ e9, j = e9 + 2 ^ k := ⟨j - 2 ^ k, by omega⟩
        refine Or.inr ⟨e9, by omega, ?_⟩
        rw [Nat.mul_add, show i + (s * e9 + s * 2 ^ k) = s * 2 ^ k + i + s * e9 by omega] at h; exact h
theorem P20 (X i : Nat) : (i9 X).testBit i = true ↔ ∃ j, j < 64 ∧ j ≤ i ∧ X.testBit (i - j) = true := by
 have h := z70 1 X 6 i
 simp only [Nat.one_mul] at h
 exact h
theorem I53 (X i : Nat) : (O6 X).testBit i = true ↔
  ∃ j, j < 64 ∧ 64 * j ≤ i ∧ X.testBit (i - 64 * j) = true := z70 64 X 6 i
theorem I9 (X i : Nat) : (D7 X).testBit i = true ↔ ∃ j, j < 64 ∧ X.testBit (i + j) = true := by
 have h := c50 1 X 6 i
 simp only [Nat.one_mul] at h
 exact h
theorem J89 (X i : Nat) : (J29 X).testBit i = true ↔ ∃ j, j < 64 ∧ X.testBit (i + 64 * j) = true :=
 c50 64 X 6 i
def i3 (w : Nat) : Nat → Nat → Nat
 | _, 0 => 0
 | x, n + 1 => Nat.lor (cond (w.testBit x) (2 ^ (64 * x)) 0) (i3 w (x + 1) n)
def W9 (w : Nat) : Nat := i3 w 0 64
theorem x41 (w : Nat) : ∀ (n x i : Nat), (i3 w x n).testBit i = true ↔
    ∃ y, x ≤ y ∧ y < x + n ∧ i = 64 * y ∧ w.testBit y = true
  | 0, x, i => by
    constructor
    · intro h; simp [i3] at h
    · rintro ⟨y, h1, h2, -, -⟩; exact absurd h2 (by omega)
  | n + 1, x, i => by
    simp only [i3, L5, Bool.or_eq_true, x41 w n (x + 1) i]
    constructor
    · rintro (h | ⟨y, h1, h2, d6, A5⟩)
      · cases hw : w.testBit x
        · rw [hw] at h; simp at h
        · rw [hw] at h
          simp only [Bool.cond_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
          exact ⟨x, by omega, by omega, h.symm, hw⟩
      · exact ⟨y, by omega, by omega, d6, A5⟩
    · rintro ⟨y, h1, h2, d6, A5⟩
      by_cases e : y = x
      · subst e
        left
        rw [A5]
        simp only [Bool.cond_true, Nat.testBit_two_pow, decide_eq_true_eq]
        exact d6.symm
      · exact Or.inr ⟨y, by omega, by omega, d6, A5⟩
theorem U1 (w i : Nat) : (W9 w).testBit i = (decide (i < 4096) && decide (i % 64 = 0) && w.testBit (i / 64)) := by
 apply Bool.eq_iff_iff.2
 rw [W9, x41]
 simp only [Bool.and_eq_true, decide_eq_true_eq]
 constructor
 ·rintro ⟨y, -, h2, rfl, A5⟩
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rwa [show 64 * y / 64 = y by omega]
 ·rintro ⟨⟨h1, h2⟩, d6⟩
  exact ⟨i / 64, by omega, by omega, by omega, d6⟩
def d15 (n : Nat) : Nat := Nat.pow 2 n - 1
theorem h31 (n i : Nat) : (d15 n).testBit i = decide (i < n) := Nat.testBit_two_pow_sub_one n i
def v5 : Nat := d15 4096
theorem h9 (i : Nat) : v5.testBit i = decide (i < 4096) := h31 4096 i
def t6 : Nat := v5 / R5
theorem B52 : t6 = W9 R5 := by decide +kernel
theorem F0 (i : Nat) : t6.testBit i = (decide (i < 4096) && decide (i % 64 = 0)) := by
 rw [B52, U1, V7]
 by_cases h : i < 4096
 ·have : i / 64 < 64 := by omega
  simp [h, this]
 ·simp [h]
def Good (e : k4) : Prop :=
  ∀ i, e.2.1.testBit i = (decide (i < 4096) && e.1.testBit (i / 64)) ∧
    e.2.2.1.testBit i = (decide (i < 4096) && e.1.testBit (i % 64)) ∧
    e.2.2.2.1.testBit i = (decide (i < 4096) && decide (i % 64 = 0) && e.1.testBit (i / 64)) ∧
    e.2.2.2.2.testBit i = (decide (i < 4096) && (e.1.testBit (i / 64) != e.1.testBit (i % 64)))
def y9 (w r c s : Nat) : k4 := (w, r, c, s, Nat.xor r c)
def a5 (w s : Nat) : k4 := y9 w (i9 s) (O6 w) s
def mkD (w : Nat) : k4 := a5 w (W9 w)
theorem x5 {w r c s : Nat}
  (K5 : ∀ i, r.testBit i = (decide (i < 4096) && w.testBit (i / 64)))
  (hc : ∀ i, c.testBit i = (decide (i < 4096) && w.testBit (i % 64)))
  (hs : ∀ i, s.testBit i = (decide (i < 4096) && decide (i % 64 = 0) && w.testBit (i / 64))) :
  Good (y9 w r c s) := by
 intro i
 refine ⟨K5 i, hc i, hs i, ?_⟩
 show (Nat.xor r c).testBit i = (decide (i < 4096) && (w.testBit (i / 64) != w.testBit (i % 64)))
 rw [w3, K5, hc]
 cases decide (i < 4096) <;> cases w.testBit (i / 64) <;> cases w.testBit (i % 64) <;> rfl
theorem i68 {w k : Nat} (hw : w < 2 ^ 64) (hk : 64 ≤ k) : w.testBit k = false :=
 Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) hk))
theorem o3 {w : Nat} (hw : w < 2 ^ 64) : Good (mkD w) := by
 apply x5
 ·intro i
  apply Bool.eq_iff_iff.2
  rw [P20]
  simp only [U1, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  ·rintro ⟨j, hj, G22, ⟨h1, h2⟩, d6⟩
   have e : (i - j) / 64 = i / 64 := by omega
   rw [e] at d6
   exact ⟨by omega, d6⟩
  ·rintro ⟨h1, h2⟩
   refine ⟨i % 64, by omega, by omega, ⟨by omega, by omega⟩, ?_⟩
   rwa [show (i - i % 64) / 64 = i / 64 by omega]
 ·intro i
  apply Bool.eq_iff_iff.2
  rw [I53]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  ·rintro ⟨j, hj, G22, h⟩
   have z5 : i - 64 * j < 64 := by
    by_contra hc
    rw [i68 hw (by omega)] at h
    exact Bool.noConfusion h
   rw [show i - 64 * j = i % 64 by omega] at h
   exact ⟨by omega, h⟩
  ·rintro ⟨h1, h2⟩
   refine ⟨i / 64, by omega, by omega, ?_⟩
   rwa [show i - 64 * (i / 64) = i % 64 by omega]
 ·exact U1 w
def s9 (a : k4) : k4 := y9 (Nat.xor a.1 R5) (Nat.xor a.2.1 v5) (Nat.xor a.2.2.1 v5) (Nat.xor a.2.2.2.1 t6)
def K1 (c : Bool) (a d : k4) : k4 :=
 cond c (y9 (Nat.lor a.1 d.1) (Nat.lor a.2.1 d.2.1) (Nat.lor a.2.2.1 d.2.2.1) (Nat.lor a.2.2.2.1 d.2.2.2.1))
  (y9 (Nat.land a.1 d.1) (Nat.land a.2.1 d.2.1) (Nat.land a.2.2.1 d.2.2.1) (Nat.land a.2.2.2.1 d.2.2.2.1))
theorem q17 {a : k4} (h : Good a) : Good (s9 a) := by
 apply x5
 ·intro i
  simp only [w3, (h i).1, h9, V7]
  by_cases hi : i < 4096
  ·have : i / 64 < 64 := by omega
   simp [hi, this]
  ·simp [hi]
 ·intro i
  simp only [w3, (h i).2.1, h9, V7]
  by_cases hi : i < 4096
  ·have : i % 64 < 64 := by omega
   simp [hi, this]
  ·simp [hi]
 ·intro i
  simp only [w3, (h i).2.2.1, F0, V7]
  by_cases hi : i < 4096
  ·have : i / 64 < 64 := by omega
   by_cases h2 : i % 64 = 0 <;> simp [hi, this, h2]
  ·simp [hi]
theorem T21 (c : Bool) {a d : k4} (ha : Good a) (hd : Good d) : Good (K1 c a d) := by
 cases c
 ·apply x5
  ·intro i; simp only [A3, (ha i).1, (hd i).1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [A3, (ha i).2.1, (hd i).2.1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [A3, (ha i).2.2.1, (hd i).2.2.1]
   cases decide (i < 4096) <;> cases decide (i % 64 = 0) <;> simp
 ·apply x5
  ·intro i; simp only [L5, (ha i).1, (hd i).1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [L5, (ha i).2.1, (hd i).2.1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [L5, (ha i).2.2.1, (hd i).2.2.1]
   cases decide (i < 4096) <;> cases decide (i % 64 = 0) <;> simp
theorem C6 {e : k4} (h : Good e) (i : Nat) : e.2.2.2.2.testBit i = true ↔
  i < 4096 ∧ e.1.testBit (i / 64) ≠ e.1.testBit (i % 64) := by
 rw [(h i).2.2.2]; simp [bne_iff_ne]
theorem j2 {e : k4} (h : Good e) (i : Nat) : (Nat.land e.2.1 e.2.2.2.2).testBit i = true ↔
  i < 4096 ∧ e.1.testBit (i / 64) = true ∧ e.1.testBit (i % 64) = false := by
 rw [A3, (h i).1, (h i).2.2.2]
 by_cases hi : i < 4096
 ·simp only [hi, decide_true, Bool.true_and, true_and]
  cases e.1.testBit (i / 64) <;> cases e.1.testBit (i % 64) <;> simp
 ·simp [hi]
theorem R28 {e : k4} (h : Good e) (i : Nat) : (Nat.land e.2.2.1 e.2.2.2.2).testBit i = true ↔
  i < 4096 ∧ e.1.testBit (i % 64) = true ∧ e.1.testBit (i / 64) = false := by
 rw [A3, (h i).2.1, (h i).2.2.2]
 by_cases hi : i < 4096
 ·simp only [hi, decide_true, Bool.true_and, true_and]
  cases e.1.testBit (i / 64) <;> cases e.1.testBit (i % 64) <;> simp
 ·simp [hi]
def acc : List k4 → Nat → Nat → Nat × Nat
 | [], m5, B4 => (m5, B4)
 | e :: l, m5, B4 => acc l (Nat.lor m5 e.2.2.2.2) (Nat.lor B4 (Nat.land m5 e.2.2.2.2))
theorem x47 (i : Nat) : ∀ (l : List k4) (m5 B4 : Nat), B4.testBit i = true → (acc l m5 B4).2.testBit i = true
 | [], _, _, h => h
 | _ :: l, _, _, h => x47 i l _ _ (by rw [L5, h]; rfl)
theorem j8 (i : Nat) : ∀ (l : List k4) (m5 B4 : Nat) (u : k4), m5.testBit i = true → u ∈ l →
    u.2.2.2.2.testBit i = true → (acc l m5 B4).2.testBit i = true
  | [], _, _, _, _, hu, _ => by simp at hu
  | v :: l, m5, B4, u, h1, hu, h2 => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact x47 i l _ _ (by rw [L5, A3, h1, h2]; simp)
    · exact j8 i l _ _ u (by rw [L5, h1]; rfl) hu h2
theorem A7 (i : Nat) : ∀ (l : List k4) (m5 B4 : Nat) (u v : k4), u ∈ l → v ∈ l → u ≠ v →
    u.2.2.2.2.testBit i = true → v.2.2.2.2.testBit i = true → (acc l m5 B4).2.testBit i = true
  | [], _, _, _, _, hu, _, _, _, _ => by simp at hu
  | w :: l, m5, B4, u, v, hu, hv, X8, h1, h2 => by
    rcases List.mem_cons.1 hu with rfl | hu'
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact absurd rfl X8
      · exact j8 i l _ _ v (by rw [L5, h1, Bool.or_true]) hv' h2
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact j8 i l _ _ u (by rw [L5, h2, Bool.or_true]) hu' h1
      · exact A7 i l _ _ u v hu' hv' X8 h1 h2
def nl : List k4 → Nat → Nat
 | [], a => a
 | e :: l, a => nl l (Nat.lor a (Nat.land e.2.1 e.2.2.2.2))
def F6 : List k4 → Nat → Nat
 | [], a => a
 | e :: l, a => F6 l (Nat.lor a (Nat.land e.2.2.1 e.2.2.2.2))
theorem V87 (i : Nat) : ∀ (l : List k4) (a : Nat), a.testBit i = true → (nl l a).testBit i = true
 | [], _, h => h
 | _ :: l, _, h => V87 i l _ (by rw [L5, h]; rfl)
theorem M1 (i : Nat) : ∀ (l : List k4) (a : Nat) (u : k4), u ∈ l →
    (Nat.land u.2.1 u.2.2.2.2).testBit i = true → (nl l a).testBit i = true
  | [], _, _, hu, _ => by simp at hu
  | v :: l, a, u, hu, h => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact V87 i l _ (by rw [L5, h, Bool.or_true])
    · exact M1 i l _ u hu h
theorem O48 (i : Nat) : ∀ (l : List k4) (a : Nat), a.testBit i = true → (F6 l a).testBit i = true
 | [], _, h => h
 | _ :: l, _, h => O48 i l _ (by rw [L5, h]; rfl)
theorem t21 (i : Nat) : ∀ (l : List k4) (a : Nat) (u : k4), u ∈ l →
    (Nat.land u.2.2.1 u.2.2.2.2).testBit i = true → (F6 l a).testBit i = true
  | [], _, _, hu, _ => by simp at hu
  | v :: l, a, u, hu, h => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact O48 i l _ (by rw [L5, h, Bool.or_true])
    · exact t21 i l _ u hu h
theorem C20 (i : Nat) (l : List k4) (h : (nl l 0).testBit i = false) (u : k4) (hu : u ∈ l) :
  (Nat.land u.2.1 u.2.2.2.2).testBit i = false := by
 cases e : (Nat.land u.2.1 u.2.2.2.2).testBit i
 ·rfl
 ·rw [M1 i l 0 u hu e] at h; exact absurd h Bool.noConfusion
theorem x54 (i : Nat) (l : List k4) (h : (F6 l 0).testBit i = false) (u : k4) (hu : u ∈ l) :
  (Nat.land u.2.2.1 u.2.2.2.2).testBit i = false := by
 cases e : (Nat.land u.2.2.1 u.2.2.2.2).testBit i
 ·rfl
 ·rw [t21 i l 0 u hu e] at h; exact absurd h Bool.noConfusion
theorem m4 {a b : Nat} (h : Nat.beq (Nat.land a b) a = false) : ∃ i, a.testBit i = true ∧ b.testBit i = false := by
 obtain ⟨i, hi⟩ := Nat.exists_testBit_ne_of_ne (Nat.ne_of_beq_eq_false h)
 refine ⟨i, ?_⟩
 rw [A3] at hi
 revert hi
 cases a.testBit i <;> cases b.testBit i <;> simp
def v85 (sh y : Nat) : Bool := !(Nat.beq y 0) && !(Nat.beq y sh)
def J7 (sh a : Nat) : Bool := v85 sh (Nat.land sh a)
theorem G5 {sh a : Nat} (h : J7 sh a = true) : ∃ p I6, sh.testBit p = true ∧ sh.testBit I6 = true ∧
  a.testBit p = true ∧ a.testBit I6 = false := by
 simp only [J7, v85, Bool.and_eq_true, Bool.not_eq_true'] at h
 obtain ⟨p, hp⟩ := Nat.exists_testBit_of_ne_zero (Nat.ne_of_beq_eq_false h.1)
 obtain ⟨I6, G7⟩ := Nat.exists_testBit_ne_of_ne (Nat.ne_of_beq_eq_false h.2)
 rw [A3] at hp G7
 refine ⟨p, I6, ?_⟩
 revert hp G7
 cases sh.testBit p <;> cases a.testBit p <;> cases sh.testBit I6 <;> cases a.testBit I6 <;> simp
def y4 (u B4 : Nat) : Nat := Nat.land (D7 (Nat.xor u (Nat.land u B4))) t6
def m3 (TD e : k4) (B4 : Nat) : Nat := y4 (Nat.land TD.2.2.2.2 e.2.2.2.2) B4
def j7 (sh a b : Nat) : Bool := J7 sh a || J7 sh b
def pr (p I6 : k4 × Nat) : Bool := j7 (Nat.land p.2 I6.2) p.1.2.2.2.1 I6.1.2.2.2.1
def l8 (TD : k4) (p : k4 × Nat) : Bool :=
 J7 (Nat.land p.2 TD.2.2.2.1) p.1.2.2.2.1 || J7 (Nat.land p.2 (Nat.xor TD.2.2.2.1 t6)) p.1.2.2.2.1
def q5 {α : Type} : List α → Nat → List α
 | [], _ => []
 | w :: l, m => cond (Nat.beq (Nat.land m 1) 1) (w :: q5 l (Nat.shiftRight m 1)) (q5 l (Nat.shiftRight m 1))
theorem S2 {α : Type} : ∀ (l : List α) (m : Nat), (q5 l m).Sublist l
  | [], _ => List.Sublist.slnil
  | w :: l, m => by
    simp only [q5]
    cases Nat.beq (Nat.land m 1) 1
    · exact (S2 l _).cons w
    · exact (S2 l _).cons_cons w
def n8 {α : Type} (f : α → α → Bool) : List α → Bool
 | [] => true
 | p :: l => l.all (f p) && n8 f l
theorem J9 {α : Type} (f : α → α → Bool) : ∀ (L : List α), n8 f L = true → ∀ p ∈ L, ∀ I6 ∈ L, p ≠ I6 →
    f p I6 = true ∨ f I6 p = true
  | [], _, p, hp, _, _, _ => by simp at hp
  | p0 :: l, h, p, hp, I6, G7, l9 => by
    simp only [n8, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases List.mem_cons.1 hp with e1 | hp1 <;> rcases List.mem_cons.1 G7 with e2 | hp2
    · exact (l9 (by rw [e1, e2])).elim
    · rw [e1]; exact Or.inl (h1 I6 hp2)
    · rw [e2]; exact Or.inr (h1 p hp1)
    · exact J9 f l h2 p hp1 I6 hp2 l9
def l82 (TD : k4) (L : List k4) (b : Nat) (β : Bool) (C : List (k4 × Nat)) : Bool :=
 Nat.blt (b + 2) (L.length + C.length + b0 β) && n8 pr C && (!β || C.all (l8 TD))
def M7 (TD : k4) (L : List k4) (b : Nat) (β : Bool) (m : Nat) : Bool :=
 l82 TD L b β ((q5 L m).map (fun e => (e, m3 TD e (acc L 0 0).2)))
def j0 (TD : k4) (m5 : Nat) : Bool := !(Nat.beq (Nat.land TD.2.2.2.2 m5) TD.2.2.2.2)
def X9 (S6 o29 : Nat) : Bool := !(Nat.beq (Nat.land S6 o29) S6)
def y7 (TD : k4) (L : List k4) (t : Nat) : Bool :=
 Nat.beq t 0 && X9 (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0)
def g54 (GE X : Nat) : Nat := Nat.land (D7 (Nat.land GE (O6 X))) t6
def q7 (LE Y : Nat) : Nat := Nat.land (J29 (Nat.land LE (i9 Y))) R5
def k5 (LE GE P9 NT E : Nat) : Nat := q7 LE (Nat.land (g54 GE (Nat.land E P9)) NT)
def w4 (LE GE P9 NT : Nat) : Nat → Nat → Nat
 | 0, E => E
 | n + 1, E => w4 LE GE P9 NT n (k5 LE GE P9 NT E)
def r25 (LE GE P9 NT t : Nat) : Bool := !(Nat.beq (w4 LE GE P9 NT (2 ^ t) R5) 0)
def Q3 (TD : k4) (L : List k4) (t : Nat) : Bool :=
 r25 (Nat.xor v5 (nl L 0)) (Nat.xor v5 (F6 L 0)) TD.1 (Nat.xor TD.2.2.2.1 t6) t
def p9 (L : List k4) (b : Nat) : Bool := Nat.blt (b + 1) L.length
section s15
variable {T : Nat} {TD : k4} {L : List k4}
theorem q8 {v : Nat} (h : v ∈ (L.map Prod.fst).toFinset) : ∃ e ∈ L, e.1 = v := by
 rw [List.mem_toFinset, List.mem_map] at h; exact h
theorem N0 (k9 : TD.1 = T) (q6 : Good TD) (hL : ∀ e ∈ L, Good e) {e : k4} (he : e ∈ L) {p : Nat}
  (h : (m3 TD e (acc L 0 0).2).testBit p = true) :
  p < 4096 ∧ p % 64 = 0 ∧ ∀ hp : p / 64 < 64, m2 J6 (U9 T) (L.map Prod.fst).toFinset e.1 ⟨p / 64, hp⟩ := by
 unfold m3 y4 at h
 simp only [A3, F0, Bool.and_eq_true, decide_eq_true_eq] at h
 obtain ⟨h1, hp1, hp2⟩ := h
 refine ⟨hp1, hp2, fun hp => ?_⟩
 obtain ⟨j, hj, X4⟩ := (I9 _ _).1 h1
 simp only [w3, A3] at X4
 have e1 : (p + j) / 64 = p / 64 := by omega
 have e2 : (p + j) % 64 = j := by omega
 have hu : TD.2.2.2.2.testBit (p + j) = true ∧ e.2.2.2.2.testBit (p + j) = true ∧
   (acc L 0 0).2.testBit (p + j) = false := by
  revert X4
  cases TD.2.2.2.2.testBit (p + j) <;> cases e.2.2.2.2.testBit (p + j) <;>
   cases (acc L 0 0).2.testBit (p + j) <;> simp
 obtain ⟨Y4, G4, g7⟩ := hu
 rw [C6 q6, e1, e2, k9] at Y4
 have F4 := (C6 (hL e he) _).1 G4
 rw [e1, e2] at F4
 refine ⟨⟨j, hj⟩, Y4.2, F4.2, fun v hv Y6 => ?_⟩
 obtain ⟨e', j1, rfl⟩ := q8 hv
 show e'.1.testBit (p / 64) = e'.1.testBit j
 by_contra l9
 have d6 : e'.2.2.2.2.testBit (p + j) = true := by
  rw [C6 (hL e' j1), e1, e2]; exact ⟨Y4.1, l9⟩
 have f4 : e' ≠ e := fun f6 => Y6 (by rw [f6])
 rw [A7 (p + j) L 0 0 e' e j1 he f4 d6 G4] at g7
 exact Bool.noConfusion g7
theorem K9 (k9 : TD.1 = T) (q6 : Good TD) (hL : ∀ e ∈ L, Good e) {e e' : k4} (he : e ∈ L) (j1 : e' ∈ L)
    (l9 : e.1 ≠ e'.1) (h : pr (e, m3 TD e (acc L 0 0).2) (e', m3 TD e' (acc L 0 0).2) = true) :
    H8 J6 (U9 T) (L.map Prod.fst).toFinset e.1 e'.1 := by
  have key : ∀ f : k4, Good f → J7 (Nat.land (m3 TD e (acc L 0 0).2) (m3 TD e' (acc L 0 0).2)) f.2.2.2.1 = true →
      ∃ x y : Fin 64, m2 J6 (U9 T) (L.map Prod.fst).toFinset e.1 x ∧
        m2 J6 (U9 T) (L.map Prod.fst).toFinset e'.1 x ∧
        m2 J6 (U9 T) (L.map Prod.fst).toFinset e.1 y ∧
        m2 J6 (U9 T) (L.map Prod.fst).toFinset e'.1 y ∧ f.1.testBit x.val ≠ f.1.testBit y.val := by
    intro f hf hv
    obtain ⟨p, I6, h1, h2, d6, A5⟩ := G5 hv
    rw [A3, Bool.and_eq_true] at h1 h2
    obtain ⟨p4, t7, A6⟩ := N0 k9 q6 hL he h1.1
    obtain ⟨-, -, O8⟩ := N0 k9 q6 hL j1 h1.2
    obtain ⟨m5, B4, B7⟩ := N0 k9 q6 hL he h2.1
    obtain ⟨-, -, Q8⟩ := N0 k9 q6 hL j1 h2.2
    have n7 : p / 64 < 64 := by omega
    have t8 : I6 / 64 < 64 := by omega
    rw [(hf p).2.2.1] at d6
    rw [(hf I6).2.2.1] at A5
    simp only [p4, t7, m5, B4, decide_true, Bool.true_and] at d6 A5
    refine ⟨⟨p / 64, n7⟩, ⟨I6 / 64, t8⟩, A6 n7, O8 n7, B7 t8, Q8 t8, ?_⟩
    show f.1.testBit (p / 64) ≠ f.1.testBit (I6 / 64)
    rw [d6, A5]; exact Bool.noConfusion
  unfold pr j7 at h
  dsimp only at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨x, y, s1, s2, C7, n9, hd⟩ := key e (hL e he) h
    exact ⟨l9, x, y, s1, s2, C7, n9, Or.inl hd⟩
  · obtain ⟨x, y, s1, s2, C7, n9, hd⟩ := key e' (hL e' j1) h
    exact ⟨l9, x, y, s1, s2, C7, n9, Or.inr hd⟩
theorem F62 (k9 : TD.1 = T) (q6 : Good TD) (hL : ∀ e ∈ L, Good e) {e : k4} (he : e ∈ L)
  (h : l8 TD (e, m3 TD e (acc L 0 0).2) = true) : K3 J6 (U9 T) (L.map Prod.fst).toFinset e.1 := by
 unfold l8 at h
 dsimp only at h
 rw [Bool.or_eq_true] at h
 rcases h with h | h
 ·obtain ⟨p, I6, h1, h2, d6, A5⟩ := G5 h
  rw [A3, Bool.and_eq_true] at h1 h2
  obtain ⟨p4, t7, A6⟩ := N0 k9 q6 hL he h1.1
  obtain ⟨m5, B4, B7⟩ := N0 k9 q6 hL he h2.1
  have n7 : p / 64 < 64 := by omega
  have t8 : I6 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [(q6 p).2.2.1] at t1
  rw [(q6 I6).2.2.1] at t2
  rw [(hL e he p).2.2.1] at d6
  rw [(hL e he I6).2.2.1] at A5
  simp only [p4, t7, m5, B4, decide_true, Bool.true_and, k9] at d6 A5 t1 t2
  refine ⟨⟨p / 64, n7⟩, ⟨I6 / 64, t8⟩, A6 n7, B7 t8, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (I6 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (I6 / 64)
   rw [d6, A5]; exact Bool.noConfusion
 ·obtain ⟨p, I6, h1, h2, d6, A5⟩ := G5 h
  rw [A3, Bool.and_eq_true] at h1 h2
  obtain ⟨p4, t7, A6⟩ := N0 k9 q6 hL he h1.1
  obtain ⟨m5, B4, B7⟩ := N0 k9 q6 hL he h2.1
  have n7 : p / 64 < 64 := by omega
  have t8 : I6 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [w3, (q6 p).2.2.1, F0] at t1
  rw [w3, (q6 I6).2.2.1, F0] at t2
  rw [(hL e he p).2.2.1] at d6
  rw [(hL e he I6).2.2.1] at A5
  simp only [p4, t7, m5, B4, decide_true, Bool.true_and, k9, Bool.xor_true, Bool.not_eq_true'] at d6 A5 t1 t2
  refine ⟨⟨p / 64, n7⟩, ⟨I6 / 64, t8⟩, A6 n7, B7 t8, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (I6 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (I6 / 64)
   rw [d6, A5]; exact Bool.noConfusion
theorem d9 (ok : Nat → Prop) (t : Nat) (k9 : TD.1 = T) (q6 : Good TD) (hL : ∀ e ∈ L, Good e)
  (R0 : (L.map Prod.fst).Nodup) {b : Nat} {β : Bool} {m : Nat} (h : M7 TD L b β m = true) :
  ¬ N8 J6 ok T (L.map Prod.fst).toFinset b t := by
 intro K5
 have o5 := n4 J6 (U9 T) ok T (fun _ => rfl) K5
 unfold M7 l82 at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨⟨V3, r3⟩, L9⟩ := h
 have w9 := S2 L m
 have m6 : ((q5 L m).map Prod.fst).Nodup := R0.sublist (w9.map Prod.fst)
 have O2 : ∀ i ∈ ((q5 L m).map Prod.fst).toFinset, ∃ e ∈ q5 L m, e.1 = i := by
  intro i hi; rw [List.mem_toFinset, List.mem_map] at hi; exact hi
 have l7 : u9 J6 (U9 T) (L.map Prod.fst).toFinset ((q5 L m).map Prod.fst).toFinset β := by
  refine ⟨fun w hw => ?_, ?_, ?_⟩
  ·obtain ⟨e, he, rfl⟩ := O2 w hw
   exact List.mem_toFinset.2 (List.mem_map_of_mem (w9.subset he))
  ·intro i hi j hj hij
   obtain ⟨Z4, G3, rfl⟩ := O2 i hi
   obtain ⟨D8, W1, rfl⟩ := O2 j hj
   have l9 : (Z4, m3 TD Z4 (acc L 0 0).2) ≠ (D8, m3 TD D8 (acc L 0 0).2) :=
    fun f6 => hij (by rw [(Prod.mk.inj f6).1])
   rcases J9 pr _ r3 _ (List.mem_map_of_mem (f := fun e => (e, m3 TD e (acc L 0 0).2)) G3)
    _ (List.mem_map_of_mem (f := fun e => (e, m3 TD e (acc L 0 0).2)) W1) l9 with h1 | h1
   ·exact K9 k9 q6 hL (w9.subset G3) (w9.subset W1) hij h1
   ·exact e88 J6 (U9 T) (K9 k9 q6 hL (w9.subset W1) (w9.subset G3) (Ne.symm hij) h1)
  ·intro hb i hi
   obtain ⟨Z4, G3, rfl⟩ := O2 i hi
   rw [hb] at L9
   simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at L9
   exact F62 k9 q6 hL (w9.subset G3)
    (L9 _ (List.mem_map_of_mem (f := fun e => (e, m3 TD e (acc L 0 0).2)) G3))
 have h1 := o5.2 _ β l7
 rw [List.toFinset_card_of_nodup R0, List.toFinset_card_of_nodup m6, List.length_map, List.length_map] at h1
 have h2 : b + 2 < L.length + ((q5 L m).map (fun e => (e, m3 TD e (acc L 0 0).2))).length + b0 β := by
  rw [← Nat.blt_eq]; exact V3
 rw [List.length_map] at h2
 omega
theorem U6 (ok : Nat → Prop) (b t : Nat) (k9 : TD.1 = T) (q6 : Good TD) (hL : ∀ e ∈ L, Good e)
  (h : y7 TD L t = true) : ¬ N8 J6 ok T (L.map Prod.fst).toFinset b t := by
 intro K5
 unfold y7 X9 at h
 rw [Bool.and_eq_true, Bool.not_eq_true'] at h
 obtain ⟨j6, h⟩ := h
 have B68 : t = 0 := Nat.eq_of_beq_eq_true j6
 subst B68
 have hm := Z70 J6 (U9 T) ok T (fun _ => rfl) K5
 obtain ⟨i, h1, h2⟩ := m4 h
 obtain ⟨v9, s7, h40⟩ := (j2 q6 i).1 h1
 rw [k9] at s7 h40
 obtain ⟨w, hw, G9, t92⟩ := hm ⟨i / 64, by omega⟩ ⟨i % 64, by omega⟩ s7 h40
 obtain ⟨e, he, rfl⟩ := q8 hw
 have d6 := (j2 (hL e he) i).2 ⟨v9, G9, t92⟩
 rw [M1 i L 0 e he d6] at h2
 exact Bool.noConfusion h2
theorem c64 (hL : ∀ e ∈ L, Good e) {i x y : Nat} (hi : i < 4096) (hx : i / 64 = x) (hy : i % 64 = y)
  (E9 : x < 64) (I7 : y < 64) (h : (Nat.xor v5 (nl L 0)).testBit i = true) :
  Le J6 (L.map Prod.fst).toFinset ⟨x, E9⟩ ⟨y, I7⟩ := by
 subst hx hy
 rw [w3, h9] at h
 simp only [hi, decide_true, Bool.true_xor, Bool.not_eq_true'] at h
 intro w hw h1
 obtain ⟨e, he, rfl⟩ := q8 hw
 have f6 := C20 i L h e he
 show e.1.testBit (i % 64) = true
 cases e2 : e.1.testBit (i % 64)
 ·rw [(j2 (hL e he) i).2 ⟨hi, h1, e2⟩] at f6; exact absurd f6 Bool.noConfusion
 ·rfl
theorem G34 (hL : ∀ e ∈ L, Good e) {i x y : Nat} (hi : i < 4096) (hx : i / 64 = x) (hy : i % 64 = y)
  (E9 : x < 64) (I7 : y < 64) (h : (Nat.xor v5 (F6 L 0)).testBit i = true) :
  Le J6 (L.map Prod.fst).toFinset ⟨y, I7⟩ ⟨x, E9⟩ := by
 subst hx hy
 rw [w3, h9] at h
 simp only [hi, decide_true, Bool.true_xor, Bool.not_eq_true'] at h
 intro w hw h1
 obtain ⟨e, he, rfl⟩ := q8 hw
 have f6 := x54 i L h e he
 show e.1.testBit (i / 64) = true
 cases e2 : e.1.testBit (i / 64)
 ·rw [(R28 (hL e he) i).2 ⟨hi, h1, e2⟩] at f6; exact absurd f6 Bool.noConfusion
 ·rfl
def Inv (L : List k4) (T E j : Nat) : Prop :=
  (∀ i, 64 ≤ i → E.testBit i = false) ∧
    ∀ r (K5 : r < 64), E.testBit r = true → Q4 J6 (U9 T) (L.map Prod.fst).toFinset j ⟨r, K5⟩
theorem h71 (k9 : TD.1 = T) (q6 : Good TD) (hL : ∀ e ∈ L, Good e) {E j : Nat} (v23 : Inv L T E j) :
  Inv L T (k5 (Nat.xor v5 (nl L 0)) (Nat.xor v5 (F6 L 0)) TD.1 (Nat.xor TD.2.2.2.1 t6) E) (j + 1) := by
 refine ⟨fun i hi => ?_, fun r K5 h => ?_⟩
 ·unfold k5 q7
  rw [A3, V7]
  simp only [show ¬ i < 64 by omega, decide_false, Bool.and_false]
 unfold k5 q7 at h
 rw [A3, Bool.and_eq_true] at h
 obtain ⟨W5, Q5, U59⟩ := (J89 _ _).1 h.1
 rw [A3, Bool.and_eq_true] at U59
 obtain ⟨j14, B17⟩ := U59
 have I29 : r + 64 * W5 < 4096 := by omega
 have F24 := c64 hL I29 (show (r + 64 * W5) / 64 = W5 by omega) (show (r + 64 * W5) % 64 = r by omega) Q5 K5 j14
 obtain ⟨e9, Y95, A55, S13⟩ := (P20 _ _).1 B17
 rw [A3, Bool.and_eq_true] at S13
 obtain ⟨G1, i36⟩ := S13
 rw [w3, (q6 _).2.2.1, F0] at i36
 have J96 : decide (r + 64 * W5 - e9 < 4096) = true ∧ decide ((r + 64 * W5 - e9) % 64 = 0) = true ∧
   TD.1.testBit ((r + 64 * W5 - e9) / 64) = false := by
  revert i36
  cases decide (r + 64 * W5 - e9 < 4096) <;> cases decide ((r + 64 * W5 - e9) % 64 = 0) <;>
   cases TD.1.testBit ((r + 64 * W5 - e9) / 64) <;> simp
 obtain ⟨k63, A15, d4⟩ := J96
 have i97 := of_decide_eq_true k63
 have j81 := of_decide_eq_true A15
 have Z4 : r + 64 * W5 - e9 = 64 * W5 := by omega
 rw [Z4] at G1 d4
 rw [show 64 * W5 / 64 = W5 by omega, k9] at d4
 unfold g54 at G1
 rw [A3, Bool.and_eq_true] at G1
 obtain ⟨O93, -⟩ := G1
 obtain ⟨p, hp, hP⟩ := (I9 _ _).1 O93
 rw [A3, Bool.and_eq_true] at hP
 obtain ⟨D24, X4⟩ := hP
 have Z56 : 64 * W5 + p < 4096 := by omega
 have D31 := G34 hL Z56 (show (64 * W5 + p) / 64 = W5 by omega) (show (64 * W5 + p) % 64 = p by omega) Q5 hp D24
 obtain ⟨k, hk, Q45, s41⟩ := (I53 _ _).1 X4
 rw [A3, Bool.and_eq_true] at s41
 obtain ⟨r9, E5⟩ := s41
 have V3 : 64 * W5 + p - 64 * k < 64 := by
  by_contra hc
  rw [v23.1 _ (by omega)] at r9
  exact Bool.noConfusion r9
 rw [show 64 * W5 + p - 64 * k = p by omega] at r9 E5
 rw [k9] at E5
 exact ⟨⟨p, hp⟩, ⟨W5, Q5⟩, v23.2 p hp r9, E5, D31, d4, F24⟩
theorem a41 (k9 : TD.1 = T) (q6 : Good TD) (hL : ∀ e ∈ L, Good e) :
    ∀ (n : Nat) {E j : Nat}, Inv L T E j →
      Inv L T (w4 (Nat.xor v5 (nl L 0)) (Nat.xor v5 (F6 L 0)) TD.1 (Nat.xor TD.2.2.2.1 t6) n E) (j + n)
  | 0, _, _, h => h
  | n + 1, E, j, h => by
    have := a41 k9 q6 hL n (h71 k9 q6 hL h)
    rw [show j + 1 + n = j + (n + 1) by omega] at this
    exact this
theorem H12 (ok : Nat → Prop) (b t : Nat) (k9 : TD.1 = T) (q6 : Good TD) (hL : ∀ e ∈ L, Good e)
  (h : Q3 TD L t = true) : ¬ N8 J6 ok T (L.map Prod.fst).toFinset b t := by
 intro R3
 have hI : Inv L T R5 0 := ⟨fun i hi => by rw [V7]; exact decide_eq_false (by omega), fun _ _ _ => trivial⟩
 have i4 := a41 k9 q6 hL (2 ^ t) hI
 rw [Nat.zero_add] at i4
 unfold Q3 r25 at h
 rw [Bool.not_eq_true'] at h
 obtain ⟨r, E0⟩ := Nat.exists_testBit_of_ne_zero (Nat.ne_of_beq_eq_false h)
 have K5 : r < 64 := by
  by_contra hc
  rw [i4.1 r (by omega)] at E0
  exact Bool.noConfusion E0
 exact j76 J6 (U9 T) ok T (fun _ => rfl) R3 ⟨r, K5⟩ (i4.2 r K5 E0)
theorem f5 (ok : Nat → Prop) (b t : Nat) (R0 : (L.map Prod.fst).Nodup)
    (h : p9 L b = true) : ¬ N8 J6 ok T (L.map Prod.fst).toFinset b t := by
  intro K5
  have o5 := n4 J6 (U9 T) ok T (fun _ => rfl) K5
  have l7 : u9 J6 (U9 T) (L.map Prod.fst).toFinset ∅ true :=
    ⟨Finset.empty_subset _, fun i hi => absurd hi (Finset.notMem_empty i),
      fun _ i hi => absurd hi (Finset.notMem_empty i)⟩
  have h1 := o5.2 ∅ true l7
  rw [List.toFinset_card_of_nodup R0, List.length_map, Finset.card_empty] at h1
  unfold p9 at h
  rw [Nat.blt_eq] at h
  simp only [b0] at h1
  omega
end s15
end B9
namespace Y2
def F2 : Nat := 2 ^ 64 - 1
theorem V4 (p : Nat) : F2.testBit p = decide (p < 64) := Nat.testBit_two_pow_sub_one 64 p
theorem j3 : F2 < 2 ^ 64 := by unfold F2; omega
theorem O82 (a : Nat) (ha : a < 2 ^ 64) : F2 ^^^ a < 2 ^ 64 := Nat.xor_lt_two_pow j3 ha
theorem e5 (y : Nat) (hy : y < 2 ^ 64) : y &&& F2 = y := by
 unfold F2; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hy]
def bitsOf : List Bool → Nat
 | [] => 0
 | b :: l => cond b 1 0 + 2 * bitsOf l
theorem C27 : ∀ (l : List Bool) (n : Nat), (bitsOf l).testBit n = l.getD n false
  | [], n => by simp [bitsOf]
  | b :: l, 0 => by
      have h : (cond b 1 0 + 2 * bitsOf l) % 2 = cond b 1 0 := by cases b <;> simp only [cond] <;> omega
      simp only [bitsOf, Nat.testBit_zero, h, List.getD_cons_zero]
      cases b <;> rfl
  | b :: l, n + 1 => by
      have h : (cond b 1 0 + 2 * bitsOf l) / 2 = bitsOf l := by cases b <;> simp only [cond] <;> omega
      rw [bitsOf, Nat.testBit_succ, h, List.getD_cons_succ, C27 l n]
theorem f91 : ∀ (l : List Bool), bitsOf l < 2 ^ l.length
  | [] => by simp [bitsOf]
  | b :: l => by
      have := f91 l
      rw [bitsOf, List.length_cons, Nat.pow_succ]
      generalize 2 ^ l.length = m at *
      cases b <;> simp only [cond] <;> omega
theorem getD_eq (l : List Bool) (n : Nat) : l.getD n false = (l[n]?).getD false := by
 rw [List.getD_eq_getElem?_getD]
def Q9 (i : Nat) : Nat := ((List.range 64).filter (fun p => p.testBit i)).foldr (fun p acc => acc ||| (1 <<< p)) 0
def l3 : List Nat := (List.range 6).map Q9
theorem o53 : ∀ i < 6, Q9 i = bitsOf ((List.range 64).map (fun p => p.testBit i)) := by
 decide +kernel
theorem i75 (i : Nat) (hi : i < 6) : Q9 i < 2 ^ 64 := by
 rw [o53 i hi]
 have := f91 ((List.range 64).map (fun p => p.testBit i))
 simpa using this
theorem b21 (i : Nat) (hi : i < 6) (p : Nat) (hp : p < 64) : (Q9 i).testBit p = p.testBit i := by
 rw [o53 i hi, C27, getD_eq, List.getElem?_map, List.getElem?_range hp]; rfl
theorem I8 : ∀ v ∈ l3, v < 2 ^ 64 := by
 intro v hv
 simp only [l3, List.mem_map, List.mem_range] at hv
 obtain ⟨i, hi, rfl⟩ := hv
 exact i75 i hi
open PEqualNP.CircuitLowerBounds in
def o0 : GateOp → List Nat → Nat
 | GateOp.and, xs => xs.foldr (fun x y => x &&& y) F2
 | GateOp.or, xs => xs.foldr (fun x y => x ||| y) 0
 | GateOp.not, xs => F2 ^^^ xs.headD 0
 | _, _ => 0
open PEqualNP.CircuitLowerBounds in
def T4 (w : List Nat) (g : Gate) : List Nat := w ++ [o0 g.op (g.inputs.map fun i => w.getD i 0)]
open PEqualNP.CircuitLowerBounds in
def B3 (P1 : List Gate) : List Nat := P1.foldl T4 l3
open PEqualNP.CircuitLowerBounds in
def q9 (op : GateOp) : Prop := op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not
def K6 (p : Nat) : List Bool := List.ofFn (fun i : Fin 6 => p.testBit i)
theorem j77 : ∀ p < 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => p.testBit i) = p := by
 simp only [PEqualNP.MetaComplexity.tableIndex, Fin.sum_univ_six]
 decide +kernel
theorem V20 (p : Nat) (hp : p < 64) : ∀ xs : List Nat,
    (xs.foldr (fun x y => x &&& y) F2).testBit p = (xs.map fun v => v.testBit p).all id
  | [] => by simp [V4, hp]
  | x :: xs => by
      rw [List.foldr_cons, Nat.testBit_and, V20 p hp xs]; simp
theorem E55 (p : Nat) : ∀ xs : List Nat,
    (xs.foldr (fun x y => x ||| y) 0).testBit p = (xs.map fun v => v.testBit p).any id
  | [] => by simp
  | x :: xs => by
      rw [List.foldr_cons, Nat.testBit_or, E55 p xs]; simp
open PEqualNP.CircuitLowerBounds in
theorem L15 (op : GateOp) (V2 : q9 op) (xs : List Nat) (p : Nat) (hp : p < 64) :
  (o0 op xs).testBit p = op.eval (xs.map fun v => v.testBit p) := by
 rcases V2 with rfl | rfl | rfl
 ·exact V20 p hp xs
 ·exact E55 p xs
 ·show (F2 ^^^ xs.headD 0).testBit p = !((xs.map fun v => v.testBit p).headD false)
  rw [Nat.testBit_xor, V4, decide_eq_true hp]
  cases xs <;> simp
theorem p54 : ∀ xs : List Nat, xs.foldr (fun x y => x &&& y) F2 < 2 ^ 64
 | [] => j3
 | x :: xs => Nat.and_lt_two_pow x (p54 xs)
theorem x23 : ∀ xs : List Nat, (∀ v ∈ xs, v < 2 ^ 64) → xs.foldr (fun x y => x ||| y) 0 < 2 ^ 64
 | [], _ => by decide
 | x :: xs, h => Nat.or_lt_two_pow (h x (by simp)) (x23 xs (fun v hv => h v (by simp [hv])))
open PEqualNP.CircuitLowerBounds in
theorem Z6 (op : GateOp) (xs : List Nat) (h : ∀ v ∈ xs, v < 2 ^ 64) : o0 op xs < 2 ^ 64 := by
  cases op with
  | and => exact p54 xs
  | or => exact x23 xs h
  | not =>
    apply O82
    cases xs with
    | nil => show 0 < 2 ^ 64; decide
    | cons x xs => exact h x (by simp)
  | mod m => show 0 < 2 ^ 64; decide
  | maj => show 0 < 2 ^ 64; decide
theorem L8 (w : List Nat) (p i : Nat) : (w.getD i 0).testBit p = (w.map fun v => v.testBit p).getD i false := by
 rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
 cases w[i]? <;> simp
theorem k6 (w : List Nat) (hw : ∀ v ∈ w, v < 2 ^ 64) (i : Nat) : w.getD i 0 < 2 ^ 64 := by
 rw [List.getD_eq_getElem?_getD]
 cases h : w[i]? with
 | none => show 0 < 2 ^ 64; decide
 | some v => exact hw v (List.mem_of_getElem? h)
open PEqualNP.CircuitLowerBounds in
theorem S3 (p : Nat) (hp : p < 64) : ∀ (P1 : List Gate) (w : List Nat) (w' : List Bool),
    (∀ g ∈ P1, q9 g.op) → w.map (fun v => v.testBit p) = w' → (∀ v ∈ w, v < 2 ^ 64) →
    (P1.foldl T4 w).map (fun v => v.testBit p) =
      P1.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w' ∧
    ∀ v ∈ P1.foldl T4 w, v < 2 ^ 64
  | [], w, w', _, h, z5 => ⟨h, z5⟩
  | g :: P1, w, w', V2, h, z5 => by
      rw [List.foldl_cons, List.foldl_cons]
      apply S3 p hp P1
      · exact fun g' hg' => V2 g' (by simp [hg'])
      · rw [T4, List.map_append, h, List.map_cons, List.map_nil,
          L15 g.op (V2 g (by simp)) _ p hp, List.map_map]
        congr 3
        apply List.map_congr_left
        intro i _
        simp only [Function.comp, L8, h]
      · intro v hv
        rw [T4, List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact z5 v hv
        · apply Z6
          intro x hx
          simp only [List.mem_map] at hx
          obtain ⟨i, _, rfl⟩ := hx
          exact k6 w z5 i
theorem q42 (p : Nat) (hp : p < 64) : l3.map (fun v => v.testBit p) = K6 p := by
 simp only [l3, List.map_map, K6]
 have : ∀ i ∈ List.range 6, ((fun v : Nat => v.testBit p) ∘ Q9) i = p.testBit i := by
  intro i hi; exact b21 i (List.mem_range.mp hi) p hp
 rw [List.map_congr_left this]
 rfl
theorem z2 (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : ∀ p < 64, x.testBit p = y.testBit p) :
  x = y := by
 apply Nat.eq_of_testBit_eq
 intro p
 rcases Nat.lt_or_ge p 64 with hp | hp
 ·exact h p hp
 ·rw [Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hp)),
   Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hp))]
open PEqualNP.CircuitLowerBounds in
theorem N52 (T s : Nat) (k9 : T < 2 ^ 64)
    (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x => T.testBit (PEqualNP.MetaComplexity.tableIndex x)) s) :
    ∃ (P1 : List Gate) (o : Nat), (∀ g ∈ P1, q9 g.op ∧ g.inputs.length ≤ 2) ∧ P1.length ≤ s ∧
      (B3 P1).getD o 0 = T ∧ ∀ v ∈ B3 P1, v < 2 ^ 64 := by
  obtain ⟨C, D9, W3, s8⟩ := h
  have V2 : ∀ g ∈ C.gates, q9 g.op := by
    intro g hg
    have := (D9 g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact this
  have V3 := (S3 0 (by decide) C.gates l3 _ V2 rfl I8).2
  refine ⟨C.gates, C.output, fun g hg => ⟨V2 g hg, (D9 g hg).2⟩, W3, ?_, V3⟩
  apply z2 _ _ (k6 _ V3 _) k9
  intro p hp
  have hw := (S3 p hp C.gates l3 (K6 p) V2 (q42 p hp) I8).1
  have he : C.eval (K6 p) = T.testBit (PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => p.testBit i)) :=
    s8 (fun i : Fin 6 => p.testBit i)
  rw [j77 p hp] at he
  rw [← he, L8]
  show _ = (C.wires (K6 p)).getD C.output false
  unfold Circuit.wires
  rw [← hw]
abbrev C8 := PEqualNP.CircuitLowerBounds.GateOp × List Nat
def J2 (g : C8) : Nat := o0 g.1 g.2
def L3 (L : List C8) : List Nat := L.map J2
def b9 : List Nat → List C8 → Prop
 | _, [] => True
 | A, g :: L => (∀ x ∈ g.2, x ∈ A ∨ x = 0 ∨ x = F2) ∧ b9 (A ++ [J2 g]) L
open PEqualNP.CircuitLowerBounds in
def P2 : List Nat → List Gate → List C8
 | _, [] => []
 | w, g :: P1 => (g.op, g.inputs.map fun i => w.getD i 0) :: P2 (T4 w g) P1
open PEqualNP.CircuitLowerBounds in
theorem Q7 : ∀ (P1 : List Gate) (w : List Nat),
    b9 w (P2 w P1) ∧ w ++ L3 (P2 w P1) = P1.foldl T4 w ∧ (P2 w P1).length = P1.length ∧
    ∀ g ∈ P2 w P1, ∃ x9 ∈ P1, g.1 = x9.op ∧ g.2.length = x9.inputs.length
  | [], w => ⟨trivial, by simp [L3, P2], rfl, by simp [P2]⟩
  | g :: P1, w => by
      obtain ⟨h1, h2, d6, A5⟩ := Q7 P1 (T4 w g)
      refine ⟨⟨?_, h1⟩, ?_, by simp [P2, d6], ?_⟩
      · intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨i, _, rfl⟩ := hx
        rw [List.getD_eq_getElem?_getD]
        cases h : w[i]? with
        | none => exact Or.inr (Or.inl rfl)
        | some v => exact Or.inl (List.mem_of_getElem? h)
      · rw [List.foldl_cons, ← h2, P2, L3, List.map_cons, T4]
        simp [L3, J2]
      · intro g' hg'
        simp only [P2, List.mem_cons] at hg'
        rcases hg' with rfl | hg'
        · exact ⟨g, by simp, rfl, by simp⟩
        · obtain ⟨x9, I2, e1, e2⟩ := A5 g' hg'
          exact ⟨x9, by simp [I2], e1, e2⟩
theorem I23 (T : Nat) (t5 : T ≠ 0)
    (P1 : List PEqualNP.CircuitLowerBounds.Gate) (o : Nat)
    (hg : ∀ g ∈ P1, q9 g.op ∧ g.inputs.length ≤ 2) (a7 : (B3 P1).getD o 0 = T) :
    ∃ L : List C8, b9 l3 L ∧ L.length = P1.length ∧ (∀ g ∈ L, q9 g.1 ∧ g.2.length ≤ 2) ∧
      T ∈ l3 ++ L3 L := by
  obtain ⟨h1, h2, d6, A5⟩ := Q7 P1 l3
  refine ⟨P2 l3 P1, h1, d6, ?_, ?_⟩
  · intro g hg'
    obtain ⟨x9, I2, e1, e2⟩ := A5 g hg'
    rw [e1, e2]; exact hg x9 I2
  · rw [h2]
    rw [B3, List.getD_eq_getElem?_getD] at a7
    cases h : (P1.foldl T4 l3)[o]? with
    | none => rw [h] at a7; exact absurd a7.symm t5
    | some v => rw [h] at a7; subst a7; exact List.mem_of_getElem? h
open PEqualNP.CircuitLowerBounds in
def l2 : List Nat → List C8 → Prop
  | _, [] => True
  | A, g :: L => J2 g ∉ A ∧ (J2 g ≠ 0 ∧ J2 g ≠ F2) ∧
      ((∃ x y, (g.1 = GateOp.and ∨ g.1 = GateOp.or) ∧ g.2 = [x, y] ∧ x ∈ A ∧ y ∈ A ∧ x ≠ y ∧ x ≠ F2 ^^^ y) ∨
       (∃ x, g.1 = GateOp.not ∧ g.2 = [x] ∧ x ∈ A)) ∧
      (L = [] ∨ ∃ g' ∈ L, J2 g ∈ g'.2) ∧ l2 (A ++ [J2 g]) L
def t3 (C : List Nat) (u : Nat) : Prop := u ∈ C ∨ u = 0 ∨ u = F2
open PEqualNP.CircuitLowerBounds in
def f7 : C8 → C8
 | (GateOp.not, xs) => (GateOp.not, [xs.headD 0])
 | g => g
def W4 (C : List Nat) (u : Nat) : Bool := decide (u ∈ C) || u == 0 || u == F2
def D6 (T u : Nat) (R : List C8) : Bool := (R.isEmpty && u == T) || R.any (fun g' => decide (u ∈ g'.2))
def X5 (T : Nat) : List Nat → List C8 → List C8
  | _, [] => []
  | C, g :: L =>
    if W4 C (J2 g) then X5 T C L
    else if D6 T (J2 g) (X5 T (C ++ [J2 g]) L) then f7 g :: X5 T (C ++ [J2 g]) L
    else X5 T (C ++ [J2 g]) L
theorem n6 (T : Nat) (C : List Nat) (g : C8) (L : List C8) : X5 T C (g :: L) =
  if W4 C (J2 g) then X5 T C L
  else if D6 T (J2 g) (X5 T (C ++ [J2 g]) L) then f7 g :: X5 T (C ++ [J2 g]) L
  else X5 T (C ++ [J2 g]) L := rfl
theorem V8 (C : List Nat) (u : Nat) : W4 C u = true ↔ t3 C u := by
 simp [W4, t3, or_assoc]
theorem d2 (T u : Nat) (R : List C8) : D6 T u R = true ↔ (R = [] ∧ u = T) ∨ ∃ g' ∈ R, u ∈ g'.2 := by
 simp [D6, List.any_eq_true]
open PEqualNP.CircuitLowerBounds in
theorem A8 (g : C8) : J2 (f7 g) = J2 g := by
 obtain ⟨o, l⟩ := g
 cases o <;> rfl
theorem P4 (T : Nat) : ∀ (L : List C8) (C : List Nat), (X5 T C L).length ≤ L.length
  | [], _ => by simp [X5]
  | g :: L, C => by
      rw [n6]
      have h1 := P4 T L C
      have h2 := P4 T L (C ++ [J2 g])
      split
      · simp; omega
      · split
        · simp; omega
        · simp; omega
theorem M2 (T : Nat) : ∀ (L : List C8) (C : List Nat), X5 T C L ≠ [] →
    (L3 (X5 T C L)).getLast? = some T
  | [], _, h => absurd rfl h
  | g :: L, C, h => by
      rw [n6] at h ⊢
      split
      · rw [if_pos (by assumption)] at h; exact M2 T L C h
      · rw [if_neg (by assumption)] at h
        split
        · rename_i hk
          rw [d2] at hk
          cases R3 : X5 T (C ++ [J2 g]) L with
          | nil =>
            rw [R3] at hk
            rcases hk with ⟨_, hu⟩ | ⟨g', hg', _⟩
            · simp [L3, A8, hu]
            · simp at hg'
          | cons w29 R =>
            have := M2 T L (C ++ [J2 g]) (by rw [R3]; simp)
            rw [R3] at this
            simpa [L3, List.getLast?_cons_cons] using this
        · rw [if_neg (by assumption)] at h; exact M2 T L _ h
theorem w71 {C : List Nat} {x : Nat} (u : Nat) (h : t3 C x) : t3 (C ++ [u]) x := by
 rcases h with h | h | h
 ·exact Or.inl (List.mem_append_left _ h)
 ·exact Or.inr (Or.inl h)
 ·exact Or.inr (Or.inr h)
theorem S9 {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) {x : Nat} (h : t3 C x) : x < 2 ^ 64 := by
 rcases h with h | rfl | rfl
 ·exact hC x h
 ·exact Nat.two_pow_pos 64
 ·exact j3
theorem z3 (T : Nat) (K8 : T ≠ 0) (O3 : T ≠ F2) : ∀ (L : List C8) (C D : List Nat), b9 D L →
    (∀ x ∈ D, t3 C x) → T ∈ D ++ L3 L → X5 T C L = [] → T ∈ C
  | [], C, D, _, hD, k9, _ => by
      simp [L3] at k9
      rcases hD T k9 with h | h | h
      · exact h
      · exact absurd h K8
      · exact absurd h O3
  | g :: L, C, D, ⟨_, hw⟩, hD, k9, h => by
      have F50 : T ∈ (D ++ [J2 g]) ++ L3 L := by simpa [L3] using k9
      rw [n6] at h
      split at h
      · rename_i hd
        rw [V8] at hd
        apply z3 T K8 O3 L C _ hw _ F50 h
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hD x hx
        · rw [List.mem_singleton] at hx; subst hx; exact hd
      · split at h
        · cases h
        · rename_i hk
          have hC := z3 T K8 O3 L (C ++ [J2 g]) _ hw (fun x hx => by
            rcases List.mem_append.mp hx with hx | hx
            · exact w71 _ (hD x hx)
            · rw [List.mem_singleton] at hx; subst hx; exact Or.inl (List.mem_append_right _ (by simp))) F50 h
          rcases List.mem_append.mp hC with hC | hC
          · exact hC
          · rw [List.mem_singleton] at hC
            exact absurd ((d2 _ _ _).mpr (Or.inl ⟨h, hC.symm⟩)) hk
theorem Z7 (y : Nat) (hy : y < 2 ^ 64) (p : Nat) (hp : 64 ≤ p) : y.testBit p = false :=
 Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hp))
theorem e65 (y : Nat) (hy : y < 2 ^ 64) : F2 &&& y = y := by
 rw [Nat.and_comm]; exact e5 y hy
theorem s59 (y : Nat) (hy : y < 2 ^ 64) : F2 ||| y = F2 := by
 apply Nat.eq_of_testBit_eq; intro p
 rw [Nat.testBit_or, V4]
 rcases Nat.lt_or_ge p 64 with h | h
 ·simp [h]
 ·simp [Nat.not_lt.mpr h, Z7 y hy p h]
theorem K88 (y : Nat) (hy : y < 2 ^ 64) : (F2 ^^^ y) &&& y = 0 := by
 apply Nat.eq_of_testBit_eq; intro p
 rw [Nat.testBit_and, Nat.testBit_xor, V4, Nat.zero_testBit]
 rcases Nat.lt_or_ge p 64 with h | h
 ·cases y.testBit p <;> simp [h]
 ·simp [Nat.not_lt.mpr h, Z7 y hy p h]
theorem T15 (y : Nat) (hy : y < 2 ^ 64) : (F2 ^^^ y) ||| y = F2 := by
 apply Nat.eq_of_testBit_eq; intro p
 rw [Nat.testBit_or, Nat.testBit_xor, V4]
 rcases Nat.lt_or_ge p 64 with h | h
 ·cases y.testBit p <;> simp [h]
 ·simp [Nat.not_lt.mpr h, Z7 y hy p h]
theorem v14 {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) (x y : Nat) (hx : t3 C x) (hy : t3 C y)
  (hu : ¬ t3 C (x &&& y)) : x ∈ C ∧ y ∈ C ∧ x ≠ y ∧ x ≠ F2 ^^^ y := by
 have k7 := S9 hC hx
 have g3 := S9 hC hy
 refine ⟨?_, ?_, ?_, ?_⟩
 ·rcases hx with h | rfl | rfl
  ·exact h
  ·exact absurd (Or.inr (Or.inl (Nat.zero_and y))) hu
  ·exact absurd (by rw [e65 y g3]; exact hy) hu
 ·rcases hy with h | rfl | rfl
  ·exact h
  ·exact absurd (Or.inr (Or.inl (Nat.and_zero x))) hu
  ·exact absurd (by rw [e5 x k7]; exact hx) hu
 ·rintro rfl; exact hu (by rw [Nat.and_self]; exact hx)
 ·intro e; subst e; exact hu (Or.inr (Or.inl (K88 y g3)))
theorem c49 {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) (x y : Nat) (hx : t3 C x) (hy : t3 C y)
  (hu : ¬ t3 C (x ||| y)) : x ∈ C ∧ y ∈ C ∧ x ≠ y ∧ x ≠ F2 ^^^ y := by
 have k7 := S9 hC hx
 have g3 := S9 hC hy
 refine ⟨?_, ?_, ?_, ?_⟩
 ·rcases hx with h | rfl | rfl
  ·exact h
  ·exact absurd (by rw [Nat.zero_or]; exact hy) hu
  ·exact absurd (Or.inr (Or.inr (s59 y g3))) hu
 ·rcases hy with h | rfl | rfl
  ·exact h
  ·exact absurd (by rw [Nat.or_zero]; exact hx) hu
  ·exact absurd (Or.inr (Or.inr (by rw [Nat.or_comm]; exact s59 x k7))) hu
 ·rintro rfl; exact hu (by rw [Nat.or_self]; exact hx)
 ·intro e; subst e; exact hu (Or.inr (Or.inr (T15 y g3)))
theorem j13 {C : List Nat} (x : Nat) (hx : t3 C x) (hu : ¬ t3 C (F2 ^^^ x)) : x ∈ C := by
 rcases hx with h | rfl | rfl
 ·exact h
 ·exact absurd (Or.inr (Or.inr (Nat.xor_zero F2))) hu
 ·exact absurd (Or.inr (Or.inl (Nat.xor_self F2))) hu
open PEqualNP.CircuitLowerBounds in
theorem shape {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) (g : C8) (V2 : q9 g.1) (z5 : g.2.length ≤ 2)
    (J8 : ∀ x ∈ g.2, t3 C x) (hu : ¬ t3 C (J2 g)) :
    (∃ x y, ((f7 g).1 = GateOp.and ∨ (f7 g).1 = GateOp.or) ∧ (f7 g).2 = [x, y] ∧ x ∈ C ∧ y ∈ C ∧
      x ≠ y ∧ x ≠ F2 ^^^ y) ∨ (∃ x, (f7 g).1 = GateOp.not ∧ (f7 g).2 = [x] ∧ x ∈ C) := by
  obtain ⟨o, l⟩ := g
  simp only at V2 z5 J8
  rcases V2 with rfl | rfl | rfl
  · rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
    · exact absurd (Or.inr (Or.inr rfl)) hu
    · exfalso; apply hu
      show t3 C (x &&& F2)
      rw [e5 x (S9 hC (J8 x (by simp)))]; exact J8 x (by simp)
    · left
      have e : J2 (GateOp.and, [x, y]) = x &&& y := by
        show x &&& (y &&& F2) = x &&& y
        rw [e5 y (S9 hC (J8 y (by simp)))]
      rw [e] at hu
      exact ⟨x, y, Or.inl rfl, rfl, v14 hC x y (J8 x (by simp)) (J8 y (by simp)) hu⟩
    · simp at z5
  · rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
    · exact absurd (Or.inr (Or.inl rfl)) hu
    · exfalso; apply hu
      show t3 C (x ||| 0)
      rw [Nat.or_zero]; exact J8 x (by simp)
    · left
      have e : J2 (GateOp.or, [x, y]) = x ||| y := by
        show x ||| (y ||| 0) = x ||| y
        rw [Nat.or_zero]
      rw [e] at hu
      exact ⟨x, y, Or.inr rfl, rfl, c49 hC x y (J8 x (by simp)) (J8 y (by simp)) hu⟩
    · simp at z5
  · right
    refine ⟨l.headD 0, rfl, rfl, j13 _ ?_ hu⟩
    cases l with
    | nil => exact Or.inr (Or.inl rfl)
    | cons x l => exact J8 x (by simp)
theorem x3 (T : Nat) : ∀ (L : List C8) (C D B : List Nat), b9 D L → (∀ x ∈ D, t3 C x) →
    (∀ g ∈ L, q9 g.1 ∧ g.2.length ≤ 2) → (∀ v ∈ C, v < 2 ^ 64) → (∀ x ∈ B, x ∈ C) →
    (∀ x ∈ C, (∃ g ∈ X5 T C L, x ∈ g.2) → x ∈ B) → l2 B (X5 T C L)
  | [], _, _, _, _, _, _, _, _, _ => trivial
  | g :: L, C, D, B, ⟨G9, hw⟩, hD, hg, hC, m9, o5 => by
      have J8 : ∀ x ∈ g.2, t3 C x := by
        intro x hx
        rcases G9 x hx with h | h | h
        · exact hD x h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have J0 : ∀ g' ∈ L, q9 g'.1 ∧ g'.2.length ≤ 2 := fun g' hg' => hg g' (by simp [hg'])
      rw [n6] at o5 ⊢
      split
      · rename_i hd
        rw [if_pos hd] at o5
        rw [V8] at hd
        apply x3 T L C _ B hw _ J0 hC m9 o5
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hD x hx
        · rw [List.mem_singleton] at hx; subst hx; exact hd
      · rename_i hd
        rw [if_neg hd] at o5
        have o8 : ¬ t3 C (J2 g) := fun h => hd ((V8 _ _).mpr h)
        have f81 : ∀ x ∈ D ++ [J2 g], t3 (C ++ [J2 g]) x := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact w71 _ (hD x hx)
          · rw [List.mem_singleton] at hx; subst hx; exact Or.inl (List.mem_append_right _ (by simp))
        have Z0 : ∀ v ∈ C ++ [J2 g], v < 2 ^ 64 := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact hC v hv
          · rw [List.mem_singleton] at hv; subst hv
            exact Z6 _ _ (fun x hx => S9 hC (J8 x hx))
        split
        · rename_i hk
          rw [if_pos hk] at o5
          rw [d2] at hk
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [A8]; exact fun h => o8 (Or.inl (m9 _ h))
          · rw [A8]; exact ⟨fun h => o8 (Or.inr (Or.inl h)), fun h => o8 (Or.inr (Or.inr h))⟩
          · have R7 : ∀ x ∈ (f7 g).2, x ∈ C → x ∈ B := fun x hx m28 =>
              o5 x m28 ⟨f7 g, List.mem_cons_self .., hx⟩
            rcases shape hC g (hg g (by simp)).1 (hg g (by simp)).2 J8 o8 with
              ⟨x, y, V2, h2, hx, hy, k8, hc⟩ | ⟨x, V2, h2, hx⟩
            · exact Or.inl ⟨x, y, V2, h2, R7 x (by simp [h2]) hx, R7 y (by simp [h2]) hy, k8, hc⟩
            · exact Or.inr ⟨x, V2, h2, R7 x (by simp [h2]) hx⟩
          · rw [A8]
            rcases hk with ⟨h, _⟩ | h
            · exact Or.inl h
            · exact Or.inr h
          · rw [A8]
            apply x3 T L (C ++ [J2 g]) _ (B ++ [J2 g]) hw f81 J0 Z0
            · intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact List.mem_append_left _ (m9 x hx)
              · exact List.mem_append_right _ hx
            · intro x hx K5
              rcases List.mem_append.mp hx with hx | hx
              · obtain ⟨g', hg', v96⟩ := K5
                exact List.mem_append_left _ (o5 x hx ⟨g', List.mem_cons_of_mem _ hg', v96⟩)
              · exact List.mem_append_right _ hx
        · rename_i hk
          rw [if_neg hk] at o5
          apply x3 T L (C ++ [J2 g]) _ B hw f81 J0 Z0
          · intro x hx; exact List.mem_append_left _ (m9 x hx)
          · intro x hx K5
            rcases List.mem_append.mp hx with hx | hx
            · exact o5 x hx K5
            · rw [List.mem_singleton] at hx; subst hx
              exact absurd ((d2 _ _ _).mpr (Or.inr K5)) hk
theorem normalize (T : Nat) (t5 : T ≠ 0 ∧ T ≠ 2 ^ 64 - 1) (L : List C8) (X6 : b9 l3 L)
    (hg : ∀ g ∈ L, q9 g.1 ∧ g.2.length ≤ 2) (k9 : T ∈ l3 ++ L3 L) :
    ∃ s0 : List C8, l2 l3 s0 ∧ s0.length ≤ L.length ∧
      ((s0 = [] ∧ T ∈ l3) ∨ (L3 s0).getLast? = some T) := by
  have u0 : ∀ x ∈ l3, t3 l3 x := fun x hx => Or.inl hx
  refine ⟨X5 T l3 L, x3 T L l3 l3 l3 X6 u0 hg I8 (fun x hx => hx) (fun x hx _ => hx),
    P4 T L l3, ?_⟩
  by_cases he : X5 T l3 L = []
  · exact Or.inl ⟨he, z3 T t5.1 t5.2 L l3 l3 X6 u0 k9 he⟩
  · exact Or.inr (M2 T L l3 he)
end Y2
namespace Y2
open z6
def P3 (w : Nat) : Prop := w < 2 ^ 64 ∧ w ≠ 0 ∧ w ≠ R5
abbrev w8 (T : Nat) (S : List Nat) (b t : Nat) : Prop := N8 J6 P3 T S.toFinset b t
section R95
variable {W P : Type} [DecidableEq W] (ev : W → P → Bool) (ok : W → Prop) (b5 : W)
theorem U4 (b t : Nat) : N8 ev ok b5 {b5} b t := fun _ T7 => T7.1 b t
theorem V9 {S S' : Finset W} {b t : Nat} (hs : T2 ev ok S S') (h : N8 ev ok b5 S' b t) :
  N8 ev ok b5 S b (t + 1) := fun Q T7 => T7.2.1 S S' b t hs (h Q T7)
theorem b8 {S S' : Finset W} {b t : Nat} (hs : D4 ev ok S S') (h : N8 ev ok b5 S' b t) :
  N8 ev ok b5 S (b + 1) t := fun Q T7 => T7.2.2 S S' b t hs (h Q T7)
theorem Q77 {S : Finset W} {b t : Nat} (h : N8 ev ok b5 S b t) :
  ∀ b', b ≤ b' → N8 ev ok b5 S b' t := by
 refine h (fun S b t => ∀ b', b ≤ b' → N8 ev ok b5 S b' t) ⟨?_, ?_, ?_⟩
 ·intro b t b' _
  exact U4 ev ok b5 b' t
 ·intro S S' b t hs T7 b' hb
  exact V9 ev ok b5 hs (T7 b' hb)
 ·intro S S' b t hs T7 b' hb
  obtain ⟨l4, rfl⟩ : ∃ l4, b' = l4 + 1 := ⟨b' - 1, by omega⟩
  exact b8 ev ok b5 hs (T7 l4 (by omega))
theorem j19 {S : Finset W} {b t : Nat} (h : N8 ev ok b5 S b t) :
    S = {b5} ∨ (∃ t' S', t = t' + 1 ∧ T2 ev ok S S' ∧ N8 ev ok b5 S' b t') ∨
      (∃ b' S', b = b' + 1 ∧ D4 ev ok S S' ∧ N8 ev ok b5 S' b' t) := by
  refine (h (fun S b t => (S = {b5} ∨ (∃ t' S', t = t' + 1 ∧ T2 ev ok S S' ∧ N8 ev ok b5 S' b t') ∨
      (∃ b' S', b = b' + 1 ∧ D4 ev ok S S' ∧ N8 ev ok b5 S' b' t)) ∧ N8 ev ok b5 S b t)
    ⟨?_, ?_, ?_⟩).1
  · intro b t
    exact ⟨Or.inl rfl, U4 ev ok b5 b t⟩
  · intro S S' b t hs T7
    exact ⟨Or.inr (Or.inl ⟨t, S', rfl, hs, T7.2⟩), V9 ev ok b5 hs T7.2⟩
  · intro S S' b t hs T7
    exact ⟨Or.inr (Or.inr ⟨b, S', rfl, hs, T7.2⟩), b8 ev ok b5 hs T7.2⟩
end R95
def y8 (T : Nat) (L : List C8) (v : Nat) : Bool := L.any (fun g => decide (v ∈ g.2)) || v == T
open PEqualNP.CircuitLowerBounds in
def g6 (g : C8) : Bool :=
 match g.1 with
 | GateOp.not => true
 | _ => false
def Y5 : List C8 → Nat
 | [] => 0
 | g :: L => cond (g6 g) 1 0 + Y5 L
def L0 : List C8 → Nat
 | [] => 0
 | g :: L => cond (g6 g) 0 1 + L0 L
theorem I4 : ∀ L : List C8, L0 L + Y5 L = L.length
  | [] => rfl
  | g :: L => by
      have := I4 L
      simp only [L0, Y5, List.length_cons]
      cases g6 g <;> simp only [cond] <;> omega
theorem O7 (T : Nat) (g : C8) (L : List C8) (v : Nat) :
  y8 T (g :: L) v = (decide (v ∈ g.2) || y8 T L v) := by
 simp only [y8, List.any_cons, Bool.or_assoc]
theorem K45 : R5 = F2 := by rw [K2]; rfl
theorem A54 (T : Nat) (L : List C8) (A : List Nat) (x y u : Nat) (o : PEqualNP.CircuitLowerBounds.GateOp)
    (hu : y8 T L u = true) :
    ((A ++ [u]).filter (y8 T L)).toFinset =
      insert u (O0 (y8 T L y) y (O0 (y8 T L x) x (A.filter (y8 T ((o, [x, y]) :: L))).toFinset)) := by
  ext v
  simp only [Finset.mem_insert, B1, List.mem_toFinset, List.mem_filter, List.mem_append,
    List.mem_singleton]
  rw [O7]
  constructor
  · rintro ⟨hv | rfl, h⟩
    · exact Or.inr ⟨⟨⟨hv, by rw [h, Bool.or_true]⟩, fun e => e ▸ h⟩, fun e => e ▸ h⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨⟨⟨hv, h1⟩, h2⟩, d6⟩)
    · exact ⟨Or.inr rfl, hu⟩
    · refine ⟨Or.inl hv, ?_⟩
      by_cases ex : v = x
      · subst ex; exact h2 rfl
      · by_cases x88 : v = y
        · subst x88; exact d6 rfl
        · have e : decide (v ∈ [x, y]) = false := by simp [ex, x88]
          rw [e, Bool.false_or] at h1
          exact h1
theorem u72 (T : Nat) (L : List C8) (A : List Nat) (x u : Nat) (o : PEqualNP.CircuitLowerBounds.GateOp)
    (hu : y8 T L u = true) :
    ((A ++ [u]).filter (y8 T L)).toFinset =
      insert u (O0 (y8 T L x) x (A.filter (y8 T ((o, [x]) :: L))).toFinset) := by
  ext v
  simp only [Finset.mem_insert, B1, List.mem_toFinset, List.mem_filter, List.mem_append,
    List.mem_singleton]
  rw [O7]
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
theorem H5 (T : Nat) (L : List C8) (A : List Nat) (o : PEqualNP.CircuitLowerBounds.GateOp) (l : List Nat)
  (x : Nat) (hx : x ∈ A) (k7 : x ∈ l) : x ∈ (A.filter (y8 T ((o, l) :: L))).toFinset := by
 rw [List.mem_toFinset, List.mem_filter, O7]
 exact ⟨hx, by simp [k7]⟩
theorem last_cons (T : Nat) (g : C8) (L : List C8) (h : (L3 (g :: L)).getLast? = some T) :
  (L = [] ∧ J2 g = T) ∨ (L3 L).getLast? = some T := by
 cases L with
 | nil => left; simpa [L3] using h
 | cons g' L => right; simpa [L3, List.getLast?_cons_cons] using h
theorem i5 (T : Nat) : ∀ (L : List C8) (A : List Nat), l2 A L → (∀ v ∈ A, v < 2 ^ 64) →
    ((L = [] ∧ T ∈ A) ∨ (L3 L).getLast? = some T) →
    N8 J6 P3 T (A.filter (y8 T L)).toFinset (L0 L) (Y5 L)
  | [], A, _, _, z5 => by
      have k9 : T ∈ A := by
        rcases z5 with ⟨_, h⟩ | h
        · exact h
        · simp [L3] at h
      have e : (A.filter (y8 T [])).toFinset = {T} := by
        ext v
        simp only [List.mem_toFinset, List.mem_filter, Finset.mem_singleton, y8, List.any_nil, Bool.false_or,
          beq_iff_eq]
        constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨k9, rfl⟩
      rw [e]
      exact U4 J6 P3 T _ _
  | g :: L, A, ⟨P71, ⟨f6, hm⟩, Q71, K80, G75⟩, u0, z5 => by
      have z24 : (L = [] ∧ J2 g = T) ∨ (L3 L).getLast? = some T := by
        rcases z5 with ⟨h, _⟩ | h
        · exact absurd h (List.cons_ne_nil _ _)
        · exact last_cons T g L h
      have hu : y8 T L (J2 g) = true := by
        rcases K80 with h | ⟨g', hg', hv⟩
        · rcases z24 with ⟨_, e⟩ | h'
          · simp [y8, e]
          · subst h; simp [L3] at h'
        · simp only [y8, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
          exact Or.inl ⟨g', hg', hv⟩
      have hlast : (L = [] ∧ T ∈ A ++ [J2 g]) ∨ (L3 L).getLast? = some T := by
        rcases z24 with ⟨h, e⟩ | h
        · exact Or.inl ⟨h, by rw [e]; simp⟩
        · exact Or.inr h
      obtain ⟨o, l⟩ := g
      have p3 : ∀ (V3 : J2 (o, l) < 2 ^ 64), P3 (J2 (o, l)) := fun V3 =>
        ⟨V3, f6, by rw [K45]; exact hm⟩
      rcases Q71 with ⟨x, y, Z1, t93, hx, hy, k8, _⟩ | ⟨x, Z1, o72, hx⟩
      · simp only at Z1 t93
        subst t93
        have V3 : J2 (o, [x, y]) < 2 ^ 64 := Z6 _ _ (by
          intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl
          · exact u0 _ hx
          · exact u0 _ hy)
        have i8 : ∀ v ∈ A ++ [J2 (o, [x, y])], v < 2 ^ 64 := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact u0 v hv
          · rw [List.mem_singleton] at hv; rw [hv]; exact V3
        have f0 := i5 T L (A ++ [J2 (o, [x, y])]) G75 i8 hlast
        rw [A54 T L A x y _ o hu] at f0
        have Y1 : L0 ((o, [x, y]) :: L) = L0 L + 1 := by
          rcases Z1 with rfl | rfl <;> simp only [L0, g6, cond] <;> omega
        have h8 : Y5 ((o, [x, y]) :: L) = Y5 L := by
          rcases Z1 with rfl | rfl <;> simp only [Y5, g6, cond] <;> omega
        rw [Y1, h8]
        have w2 : J2 (o, [x, y]) ∉ (A.filter (y8 T ((o, [x, y]) :: L))).toFinset := by
          rw [List.mem_toFinset, List.mem_filter]
          exact fun h => P71 h.1
        rcases Z1 with rfl | rfl
        · refine b8 J6 P3 T ⟨x, y, _, false, _, _, H5 T L A _ _ x hx (by simp),
            H5 T L A _ _ y hy (by simp), k8, w2, p3 V3, ?_, rfl⟩ f0
          intro i
          show (x &&& (y &&& F2)).testBit i.val = (x.testBit i.val && y.testBit i.val)
          rw [Nat.testBit_and, Nat.testBit_and, V4, decide_eq_true i.isLt, Bool.and_true]
        · refine b8 J6 P3 T ⟨x, y, _, true, _, _, H5 T L A _ _ x hx (by simp),
            H5 T L A _ _ y hy (by simp), k8, w2, p3 V3, ?_, rfl⟩ f0
          intro i
          show (x ||| (y ||| 0)).testBit i.val = (x.testBit i.val || y.testBit i.val)
          rw [Nat.or_zero, Nat.testBit_or]
      · simp only at Z1 o72
        subst o72
        subst Z1
        have V3 : J2 (PEqualNP.CircuitLowerBounds.GateOp.not, [x]) < 2 ^ 64 := O82 x (u0 x hx)
        have i8 : ∀ v ∈ A ++ [J2 (PEqualNP.CircuitLowerBounds.GateOp.not, [x])], v < 2 ^ 64 := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact u0 v hv
          · rw [List.mem_singleton] at hv; rw [hv]; exact V3
        have f0 := i5 T L _ G75 i8 hlast
        rw [u72 T L A x _ _ hu] at f0
        have Y1 : L0 ((PEqualNP.CircuitLowerBounds.GateOp.not, [x]) :: L) = L0 L := by
          simp only [L0, g6, cond]; omega
        have h8 : Y5 ((PEqualNP.CircuitLowerBounds.GateOp.not, [x]) :: L) = Y5 L + 1 := by
          simp only [Y5, g6, cond]; omega
        rw [Y1, h8]
        have w2 : J2 (PEqualNP.CircuitLowerBounds.GateOp.not, [x]) ∉
            (A.filter (y8 T ((PEqualNP.CircuitLowerBounds.GateOp.not, [x]) :: L))).toFinset := by
          rw [List.mem_toFinset, List.mem_filter]
          exact fun h => P71 h.1
        refine V9 J6 P3 T ⟨x, _, _, H5 T L A _ _ x hx (by simp), w2, p3 V3, ?_, rfl⟩ f0
        intro i
        show (F2 ^^^ x).testBit i.val = !x.testBit i.val
        rw [Nat.testBit_xor, V4, decide_eq_true i.isLt]
        cases x.testBit i.val <;> rfl
end Y2
namespace Y2
open z6
def B6 (S : List Nat) (g : Nat) : Bool := S.any (fun v => v == g) || g == 0 || g == R5
def l1 (k : Bool) (w : Nat) (S : List Nat) : List Nat := cond k S (S.filter (fun v => v != w))
def r8 (c : Bool) (a d : Nat) : Nat := cond c (a ||| d) (a &&& d)
def x8 (S : List Nat) (a : Nat) : List (List Nat) :=
 cond (B6 S (a ^^^ R5)) [] [l1 false a S ++ [a ^^^ R5], S ++ [a ^^^ R5]]
def R8 (S : List Nat) : List (List Nat) := S.flatMap (x8 S)
def pairs : List Nat → List (Nat × Nat)
 | [] => []
 | a :: l => l.map (fun d => (a, d)) ++ pairs l
def b7 (S : List Nat) (a d g : Nat) : List (List Nat) :=
 [false, true].flatMap (fun a8 => [false, true].map (fun w1 => l1 a8 d (l1 w1 a S) ++ [g]))
def z0 (S : List Nat) (a d : Nat) (c : Bool) : List (List Nat) :=
 cond (B6 S (r8 c a d)) [] (b7 S a d (r8 c a d))
def S0 (S : List Nat) : List (List Nat) :=
 (pairs S).flatMap (fun p => z0 S p.1 p.2 false ++ z0 S p.1 p.2 true)
def X7 (S : List Nat) (b t : Nat) : List (List Nat × Nat × Nat) :=
  (match t with
    | 0 => []
    | t' + 1 => (R8 S).map (fun c => (c, b, t'))) ++
  (match b with
    | 0 => []
    | b' + 1 => (S0 S).map (fun c => (c, b', t)))
theorem c93 {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : ∀ i : Fin 64, x.testBit i.val = y.testBit i.val) :
  x = y := z2 x y hx hy (fun p hp => h ⟨p, hp⟩)
theorem b43 : R5 < 2 ^ 64 := by rw [K45]; exact j3
theorem h81 {S : List Nat} {g : Nat} (hg : g ∉ S) (f6 : g ≠ 0) (hm : g ≠ R5) : B6 S g = false := by
 cases hb : B6 S g
 ·rfl
 ·exfalso
  simp only [B6, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hb
  rcases hb with (⟨v, hv, rfl⟩ | h) | h
  ·exact hg hv
  ·exact f6 h
  ·exact hm h
theorem q0 (k : Bool) (w : Nat) (S : List Nat) : (l1 k w S).toFinset = O0 k w S.toFinset := by
 cases k
 ·ext v
  simp only [l1, O0, cond, List.mem_toFinset, List.mem_filter, Finset.mem_erase, bne_iff_ne, ne_eq]
  exact and_comm
 ·rfl
theorem C9 (l : List Nat) (z : Nat) : (l ++ [z]).toFinset = insert z l.toFinset := by
 ext v
 simp [or_comm]
theorem S25 (w1 a8 : Bool) (a d : Nat) (X : Finset Nat) : O0 w1 a (O0 a8 d X) = O0 a8 d (O0 w1 a X) := by
 ext v
 simp only [B1]
 constructor <;> rintro ⟨⟨h1, h2⟩, d6⟩ <;> exact ⟨⟨h1, d6⟩, h2⟩
theorem H44 : ∀ (S : List Nat) (a d : Nat), a ∈ S → d ∈ S → a ≠ d → (a, d) ∈ pairs S ∨ (d, a) ∈ pairs S
  | [], _, _, ha, _, _ => by simp at ha
  | x :: l, a, d, ha, hd, p5 => by
      simp only [pairs, List.mem_append, List.mem_map, Prod.mk.injEq]
      rcases List.mem_cons.1 ha with rfl | ha'
      · rcases List.mem_cons.1 hd with rfl | hd'
        · exact absurd rfl p5
        · exact Or.inl (Or.inl ⟨d, hd', rfl, rfl⟩)
      · rcases List.mem_cons.1 hd with rfl | hd'
        · exact Or.inr (Or.inl ⟨a, ha', rfl, rfl⟩)
        · rcases H44 l a d ha' hd' p5 with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h)
theorem g43 (c : Bool) (a d i : Nat) : (r8 c a d).testBit i = w0 c (a.testBit i) (d.testBit i) := by
 cases c
 ·simp only [r8, w0, cond, Nat.testBit_and]
 ·simp only [r8, w0, cond, Nat.testBit_or]
theorem i13 (c : Bool) {a d : Nat} (ha : a < 2 ^ 64) (hd : d < 2 ^ 64) : r8 c a d < 2 ^ 64 := by
 cases c
 ·exact Nat.and_lt_two_pow a hd
 ·exact Nat.or_lt_two_pow ha hd
theorem y98 (c : Bool) (a d : Nat) : r8 c a d = r8 c d a := by
 cases c
 ·exact Nat.and_comm a d
 ·exact Nat.or_comm a d
theorem J66 (S : List Nat) (a d g : Nat) (w1 a8 : Bool) : l1 a8 d (l1 w1 a S) ++ [g] ∈ b7 S a d g := by
 cases w1 <;> cases a8 <;> simp [b7]
theorem X10 {S : List Nat} (Z3 : ∀ w ∈ S, w < 2 ^ 64) {S' : Finset Nat}
  (h : T2 J6 P3 S.toFinset S') : ∃ c ∈ R8 S, c.toFinset = S' := by
 obtain ⟨a, z, k, ha, u4, p3, s8, rfl⟩ := h
 have ha' := List.mem_toFinset.1 ha
 have N34 := Z3 a ha'
 have f35 : z = a ^^^ R5 := by
  apply c93 p3.1 (Nat.xor_lt_two_pow N34 b43)
  intro i
  have := s8 i
  simp only [J6] at this
  rw [this, Nat.testBit_xor, V7, decide_eq_true i.isLt]
  cases a.testBit i.val <;> rfl
 subst f35
 have hb := h81 (S := S) (fun h => u4 (List.mem_toFinset.2 h)) p3.2.1 p3.2.2
 refine ⟨l1 k a S ++ [a ^^^ R5], List.mem_flatMap.2 ⟨a, ha', ?_⟩, ?_⟩
 ·unfold x8
  rw [hb]
  cases k <;> simp [l1]
 ·rw [C9, q0]
theorem v36 {S : List Nat} (Z3 : ∀ w ∈ S, w < 2 ^ 64) {S' : Finset Nat}
  (h : D4 J6 P3 S.toFinset S') : ∃ c ∈ S0 S, c.toFinset = S' := by
 obtain ⟨a, d, g, c, w1, a8, ha, hd, p5, hg, p3, s8, rfl⟩ := h
 have ha' := List.mem_toFinset.1 ha
 have hd' := List.mem_toFinset.1 hd
 have F70 : g = r8 c a d := by
  apply c93 p3.1 (i13 c (Z3 a ha') (Z3 d hd'))
  intro i
  have := s8 i
  simp only [J6] at this
  rw [this, g43]
 subst F70
 have hb := h81 (S := S) (fun h => hg (List.mem_toFinset.2 h)) p3.2.1 p3.2.2
 have hc : ∀ (x y : Nat), r8 c x y = r8 c a d → B6 S (r8 c x y) = false →
   ∀ w1 a8, l1 a8 y (l1 w1 x S) ++ [r8 c a d] ∈ z0 S x y false ++ z0 S x y true := by
  intro x y e j50 w1 a8
  cases c
  ·apply List.mem_append_left
   unfold z0
   rw [j50, ← e]
   exact J66 S x y _ w1 a8
  ·apply List.mem_append_right
   unfold z0
   rw [j50, ← e]
   exact J66 S x y _ w1 a8
 rcases H44 S a d ha' hd' p5 with hp | hp
 ·refine ⟨l1 a8 d (l1 w1 a S) ++ [r8 c a d], List.mem_flatMap.2 ⟨(a, d), hp, hc a d rfl hb w1 a8⟩, ?_⟩
  rw [C9, q0, q0]
 ·have e := y98 c d a
  refine ⟨l1 w1 a (l1 a8 d S) ++ [r8 c a d], List.mem_flatMap.2 ⟨(d, a), hp, hc d a e (by rw [e]; exact hb) a8 w1⟩, ?_⟩
  rw [C9, q0, q0, S25]
def S7 (x : Nat) : List Nat → List Nat
 | [] => [x]
 | y :: l => cond (Nat.ble x y) (x :: y :: l) (y :: S7 x l)
def p6 : List Nat → List Nat
 | [] => []
 | x :: l => S7 x (p6 l)
theorem w83 (x v : Nat) : ∀ l : List Nat, v ∈ S7 x l ↔ v = x ∨ v ∈ l
  | [] => by simp [S7]
  | y :: l => by
      unfold S7
      cases Nat.ble x y
      · simp only [cond, List.mem_cons, w83 x v l]
        tauto
      · simp only [cond, List.mem_cons]
theorem w37 (v : Nat) : ∀ l : List Nat, v ∈ p6 l ↔ v ∈ l
  | [] => Iff.rfl
  | x :: l => by
      simp only [p6, w83, w37 v l, List.mem_cons]
theorem V28 (l : List Nat) : (p6 l).toFinset = l.toFinset := by
 ext v
 simp only [List.mem_toFinset, w37]
abbrev j9 := List Nat × Nat × Nat
def nth : List j9 → Nat → Option j9
 | [], _ => none
 | e :: _, 0 => some e
 | _ :: l, n + 1 => nth l n
theorem nth_mem : ∀ (l : List j9) (n : Nat) (e : j9), nth l n = some e → e ∈ l
  | [], _, _, h => by simp [nth] at h
  | x :: l, 0, e, h => by
      simp only [nth, Option.some.injEq] at h
      subst h; exact List.mem_cons_self ..
  | x :: l, n + 1, e, h => List.mem_cons_of_mem _ (nth_mem l n e h)
def z9 (D : List j9) (i : Nat) (k : j9) : Bool :=
 match nth D i with
 | some e => decide (e = (p6 k.1, k.2.1, k.2.2))
 | none => false
def E1 : List Nat → List (List Nat)
 | [] => [[]]
 | a :: l => E1 l ++ (E1 l).map (fun s => a :: s)
theorem J3 (p : Nat → Bool) : ∀ l : List Nat, l.filter p ∈ E1 l
  | [] => by simp [E1]
  | a :: l => by
      rw [List.filter_cons]
      cases p a
      · exact List.mem_append_left _ (J3 p l)
      · exact List.mem_append_right _ (List.mem_map.2 ⟨_, J3 p l, rfl⟩)
def l0 (B : Nat) : List j9 := (E1 l3).flatMap (fun R => (List.range (B + 1)).map (fun t => (R, B - t, t)))
end Y2
namespace U2
open z6 B9 Y2
def u8 (k : Bool) (w : Nat) (L : List k4) : List k4 := cond k L (L.filter (fun e => !(Nat.beq e.1 w)))
theorem y2 (a w : Nat) : (!(Nat.beq a w)) = (a != w) := by
 cases h : Nat.beq a w
 ·have h' := Nat.ne_of_beq_eq_false h
  simp [h']
 ·have h' := Nat.eq_of_beq_eq_true h
  subst h'
  simp
theorem I1 (k : Bool) (w : Nat) (L : List k4) : (u8 k w L).map Prod.fst = l1 k w (L.map Prod.fst) := by
 cases k
 ·show (L.filter _).map Prod.fst = (L.map Prod.fst).filter _
  rw [List.filter_map]
  exact congrArg (List.map Prod.fst) (List.filter_congr (fun e _ => y2 e.1 w))
 ·rfl
def H6 (S : List Nat) (g : Nat) : Bool := S.any (fun v => Nat.beq v g) || Nat.beq g 0 || Nat.beq g R5
theorem S75 (a b : Nat) : Nat.beq a b = (a == b) := by
 cases h : Nat.beq a b
 ·have h' := Nat.ne_of_beq_eq_false h
  simp [h']
 ·have h' := Nat.eq_of_beq_eq_true h
  subst h'
  simp
theorem m0 (S : List Nat) (g : Nat) : H6 S g = B6 S g := by
 simp only [H6, B6, S75]
theorem N5 {k : Bool} {w : Nat} {L : List k4} {e : k4} (h : e ∈ u8 k w L) : e ∈ L := by
 cases k
 ·exact (List.mem_filter.1 h).1
 ·exact h
theorem Q2 {α β γ δ : Type} (F : α → List β) (G : β → γ) (f : α → δ) (F' : δ → List γ)
    (h : ∀ a, (F a).map G = F' (f a)) : ∀ l : List α, (l.flatMap F).map G = (l.map f).flatMap F'
  | [] => rfl
  | a :: l => by
    simp only [List.flatMap_cons, List.map_append, List.map_cons, h, Q2 F G f F' h l]
def O1 (L : List k4) (a : k4) : List (List k4) :=
 cond (H6 (L.map Prod.fst) (a.1 ^^^ R5)) [] [u8 false a.1 L ++ [s9 a], L ++ [s9 a]]
def Y9 (L : List k4) : List (List k4) := L.flatMap (O1 L)
theorem L61 (L : List k4) (a : k4) : (O1 L a).map (List.map Prod.fst) = x8 (L.map Prod.fst) a.1 := by
 unfold O1 x8
 rw [m0]
 cases B6 (L.map Prod.fst) (a.1 ^^^ R5)
 ·simp only [Bool.cond_false, List.map_cons, List.map_nil, List.map_append, I1]
  rfl
 ·rfl
theorem p88 (L : List k4) : (Y9 L).map (List.map Prod.fst) = R8 (L.map Prod.fst) :=
 Q2 _ _ _ _ (L61 L) L
def N4 : List k4 → List (k4 × k4)
 | [] => []
 | a :: l => l.map (fun d => (a, d)) ++ N4 l
theorem T76 : ∀ L : List k4, (N4 L).map (fun p => (p.1.1, p.2.1)) = pairs (L.map Prod.fst)
  | [] => rfl
  | a :: l => by
    simp only [N4, pairs, List.map_append, List.map_map, List.map_cons, T76 l]
    rfl
theorem x1 : ∀ (L : List k4) (p : k4 × k4), p ∈ N4 L → p.1 ∈ L ∧ p.2 ∈ L
  | [], _, h => by simp [N4] at h
  | a :: l, p, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
      exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hd⟩
    · have := x1 l p h
      exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩
def B2 (L : List k4) (a d g : k4) : List (List k4) :=
 [false, true].flatMap (fun a8 => [false, true].map (fun w1 => u8 a8 d.1 (u8 w1 a.1 L) ++ [g]))
def r6 (L : List k4) (a d : k4) (c : Bool) : List (List k4) :=
 cond (H6 (L.map Prod.fst) (r8 c a.1 d.1)) [] (B2 L a d (K1 c a d))
def x7 (L : List k4) : List (List k4) :=
 (N4 L).flatMap (fun p => r6 L p.1 p.2 false ++ r6 L p.1 p.2 true)
theorem Z5 (c : Bool) (a d : k4) : (K1 c a d).1 = r8 c a.1 d.1 := by
 cases c <;> rfl
theorem t68 (L : List k4) (a d g : k4) : (B2 L a d g).map (List.map Prod.fst) = b7 (L.map Prod.fst) a.1 d.1 g.1 := by
 simp only [B2, b7, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.map_append,
  List.append_nil, I1]
theorem D42 (L : List k4) (a d : k4) (c : Bool) :
  (r6 L a d c).map (List.map Prod.fst) = z0 (L.map Prod.fst) a.1 d.1 c := by
 unfold r6 z0
 rw [m0]
 cases B6 (L.map Prod.fst) (r8 c a.1 d.1)
 ·simp only [Bool.cond_false]
  rw [t68, Z5]
 ·rfl
theorem C88 (L : List k4) : (x7 L).map (List.map Prod.fst) = S0 (L.map Prod.fst) := by
 unfold x7 S0
 rw [← T76]
 exact Q2 (fun p : k4 × k4 => r6 L p.1 p.2 false ++ r6 L p.1 p.2 true) (List.map Prod.fst)
  (fun p : k4 × k4 => (p.1.1, p.2.1))
  (fun p : Nat × Nat => z0 (L.map Prod.fst) p.1 p.2 false ++ z0 (L.map Prod.fst) p.1 p.2 true)
  (fun p => by rw [List.map_append, D42, D42]) _
def g9 (L : List k4) (b t : Nat) : List (List k4 × Nat × Nat) :=
  (match t with
    | 0 => []
    | t' + 1 => (Y9 L).map (fun c => (c, b, t'))) ++
  (match b with
    | 0 => []
    | b' + 1 => (x7 L).map (fun c => (c, b', t)))
theorem Q10 (L : List k4) (b t : Nat) :
    (g9 L b t).map (fun k => (k.1.map Prod.fst, k.2)) = X7 (L.map Prod.fst) b t := by
  unfold g9 X7
  rw [List.map_append]
  congr 1
  · cases t with
    | zero => rfl
    | succ t' =>
      show List.map _ (List.map (fun c => (c, b, t')) (Y9 L)) =
        List.map (fun c => (c, b, t')) (R8 (L.map Prod.fst))
      rw [← p88, List.map_map, List.map_map]
      rfl
  · cases b with
    | zero => rfl
    | succ b' =>
      show List.map _ (List.map (fun c => (c, b', t)) (x7 L)) =
        List.map (fun c => (c, b', t)) (S0 (L.map Prod.fst))
      rw [← C88, List.map_map, List.map_map]
      rfl
theorem i66 {L : List k4} (hL : ∀ e ∈ L, Good e) {c : List k4} (hc : c ∈ Y9 L) :
  ∀ e ∈ c, Good e := by
 obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
 unfold O1 at hc
 rw [m0] at hc
 cases hb : B6 (L.map Prod.fst) (a.1 ^^^ R5)
 ·rw [hb] at hc
  simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hc
  intro e he
  rcases hc with rfl | rfl <;> rcases List.mem_append.1 he with he | he
  ·exact hL e (N5 he)
  ·rw [List.mem_singleton.1 he]; exact q17 (hL a ha)
  ·exact hL e he
  ·rw [List.mem_singleton.1 he]; exact q17 (hL a ha)
 ·rw [hb] at hc
  simp at hc
theorem E54 {L : List k4} (hL : ∀ e ∈ L, Good e) {a d g : k4} (hg : Good g) {c : List k4}
  (hc : c ∈ B2 L a d g) : ∀ e ∈ c, Good e := by
 obtain ⟨a8, -, hc⟩ := List.mem_flatMap.1 hc
 obtain ⟨w1, -, rfl⟩ := List.mem_map.1 hc
 intro e he
 rcases List.mem_append.1 he with he | he
 ·exact hL e (N5 (N5 he))
 ·rw [List.mem_singleton.1 he]; exact hg
theorem r49 {L : List k4} (hL : ∀ e ∈ L, Good e) {a d : k4} (ha : a ∈ L) (hd : d ∈ L) (cc : Bool)
  {c : List k4} (hc : c ∈ r6 L a d cc) : ∀ e ∈ c, Good e := by
 unfold r6 at hc
 rw [m0] at hc
 cases hb : B6 (L.map Prod.fst) (r8 cc a.1 d.1)
 ·rw [hb] at hc
  exact E54 hL (T21 cc (hL a ha) (hL d hd)) hc
 ·rw [hb] at hc
  simp at hc
theorem K16 {L : List k4} (hL : ∀ e ∈ L, Good e) {c : List k4} (hc : c ∈ x7 L) :
  ∀ e ∈ c, Good e := by
 obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
 have h2 := x1 L p hp
 rcases List.mem_append.1 hc with hc | hc
 ·exact r49 hL h2.1 h2.2 false hc
 ·exact r49 hL h2.1 h2.2 true hc
theorem h36 {L : List k4} (hL : ∀ e ∈ L, Good e) {b t : Nat} {k : List k4 × Nat × Nat}
    (hk : k ∈ g9 L b t) : ∀ e ∈ k.1, Good e := by
  unfold g9 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      exact i66 hL hc
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      exact K16 hL hc
theorem t39 {S : List Nat} {g : Nat} (h : B6 S g = false) : g ∉ S := by
 intro hg
 have : S.any (fun v => v == g) = true := List.any_eq_true.2 ⟨g, hg, beq_self_eq_true g⟩
 simp only [B6, this, Bool.true_or] at h
 exact Bool.noConfusion h
theorem i6 : ∀ (l : List Nat) (g : Nat), l.Nodup → g ∉ l → (l ++ [g]).Nodup
  | [], g, _, _ => List.nodup_singleton g
  | x :: l, g, h, hg => by
    rw [List.cons_append]
    have h' := List.nodup_cons.1 h
    refine List.nodup_cons.2 ⟨?_, i6 l g h'.2 (fun hm => hg (List.mem_cons_of_mem _ hm))⟩
    intro hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h'.1 hx
    · exact hg (by rw [← List.mem_singleton.1 hx]; exact List.mem_cons_self ..)
theorem w7 (k : Bool) (w : Nat) (S : List Nat) : (l1 k w S).Sublist S := by
 cases k
 ·exact List.filter_sublist ..
 ·exact List.Sublist.refl _
theorem h33 {L : List k4} (hL : (L.map Prod.fst).Nodup) {b t : Nat} {k : List k4 × Nat × Nat}
    (hk : k ∈ g9 L b t) : (k.1.map Prod.fst).Nodup := by
  unfold g9 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
      unfold O1 at hc
      rw [m0] at hc
      cases hb : B6 (L.map Prod.fst) (a.1 ^^^ R5)
      · rw [hb] at hc
        simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hc
        have hg := t39 hb
        rcases hc with rfl | rfl
        · show ((u8 false a.1 L ++ [s9 a]).map Prod.fst).Nodup
          rw [List.map_append, I1]
          exact i6 _ _ (hL.sublist (w7 _ _ _)) (fun h => hg ((w7 _ _ _).subset h))
        · show ((L ++ [s9 a]).map Prod.fst).Nodup
          rw [List.map_append]
          exact i6 _ _ hL hg
      · rw [hb] at hc
        simp at hc
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      obtain ⟨p, -, hc⟩ := List.mem_flatMap.1 hc
      have key : ∀ cc, c ∈ r6 L p.1 p.2 cc → (c.map Prod.fst).Nodup := by
        intro cc hc
        unfold r6 at hc
        rw [m0] at hc
        cases hb : B6 (L.map Prod.fst) (r8 cc p.1.1 p.2.1)
        · rw [hb] at hc
          have hg := t39 hb
          obtain ⟨a8, -, hc⟩ := List.mem_flatMap.1 hc
          obtain ⟨w1, -, rfl⟩ := List.mem_map.1 hc
          rw [List.map_append, I1, I1]
          have hs := (w7 a8 p.2.1 _).trans (w7 w1 p.1.1 (L.map Prod.fst))
          refine i6 _ (K1 cc p.1 p.2).1 (hL.sublist hs) ?_
          rw [Z5]
          exact fun h => hg (hs.subset h)
        · rw [hb] at hc
          simp at hc
      rcases List.mem_append.1 hc with hc | hc
      · exact key false hc
      · exact key true hc
def P7 : List k4 → Nat
 | [] => 0
 | e :: l => Nat.lor e.2.2.2.2 (P7 l)
theorem k46 (i : Nat) : ∀ (l : List k4) (u : k4), u ∈ l → u.2.2.2.2.testBit i = true → (P7 l).testBit i = true
  | [], _, hu, _ => by simp at hu
  | v :: l, u, hu, h => by
    rw [P7, L5]
    rcases List.mem_cons.1 hu with rfl | hu
    · rw [h, Bool.true_or]
    · rw [k46 i l u hu h, Bool.or_true]
theorem A2 {T : Nat} {TD : k4} {L : List k4} (ok : Nat → Prop) (b t : Nat) (k9 : TD.1 = T) (q6 : Good TD)
  (hL : ∀ e ∈ L, Good e) (h : j0 TD (P7 L) = true) : ¬ N8 J6 ok T (L.map Prod.fst).toFinset b t := by
 intro K5
 have Z9 := (n4 J6 (U9 T) ok T (fun _ => rfl) K5).1
 unfold j0 at h
 rw [Bool.not_eq_true'] at h
 obtain ⟨i, h1, h2⟩ := m4 h
 obtain ⟨v9, s7⟩ := (C6 q6 i).1 h1
 rw [k9] at s7
 obtain ⟨w, hw, l9⟩ := Z9 ⟨i / 64, by omega⟩ ⟨i % 64, by omega⟩ s7
 obtain ⟨e, he, rfl⟩ := q8 hw
 have d6 : e.2.2.2.2.testBit i = true := (C6 (hL e he) i).2 ⟨v9, l9⟩
 rw [k46 i L e he d6] at h2
 exact Bool.noConfusion h2
def y70 (TD : k4) (D : List j9) (L : List k4) (b t c x : Nat) : Bool :=
 match c with
 | 0 => j0 TD (P7 L)
 | 1 => p9 L b
 | 2 => y7 TD L t
 | 3 => Q3 TD L t
 | 4 => M7 TD L b false x
 | 5 => M7 TD L b true x
 | _ => z9 D x (L.map Prod.fst, b, t)
def G6 (TD : k4) (D : List j9) (L : List k4) (b t H : Nat) : Bool := y70 TD D L b t (H % 8) (H / 8 % 65536)
theorem q12 {T : Nat} {TD : k4} {D : List j9} {L : List k4} {b t H : Nat} (k9 : TD.1 = T)
    (q6 : Good TD) (hL : ∀ e ∈ L, Good e) (R0 : (L.map Prod.fst).Nodup)
    (hD : ∀ e ∈ D, e = (p6 (L.map Prod.fst), b, t) → ¬ w8 T e.1 e.2.1 e.2.2)
    (h : G6 TD D L b t H = true) : ¬ w8 T (L.map Prod.fst) b t := by
  unfold G6 at h
  generalize H % 8 = c at h
  generalize H / 8 % 65536 = x at h
  match c, h with
  | 0, h => exact A2 P3 b t k9 q6 hL h
  | 1, h => exact f5 P3 b t R0 h
  | 2, h => exact U6 P3 b t k9 q6 hL h
  | 3, h => exact H12 P3 b t k9 q6 hL h
  | 4, h => exact d9 P3 t k9 q6 hL R0 h
  | 5, h => exact d9 P3 t k9 q6 hL R0 h
  | n + 6, h =>
    change z9 D x (L.map Prod.fst, b, t) = true at h
    intro K5
    unfold z9 at h
    cases he : nth D x with
    | none => rw [he] at h; cases h
    | some e =>
      rw [he] at h
      have e1 := of_decide_eq_true h
      apply hD e (nth_mem D _ e he) e1
      rw [e1]
      show N8 J6 P3 T (p6 (L.map Prod.fst)).toFinset b t
      rw [V28]
      exact K5
def q48 (H : Nat) : Nat := cond (Nat.blt (H % 8) 4) (H / 8) (H / 524288)
def b6 (TD : k4) (D : List j9) : List (List k4 × Nat × Nat) → Nat → Bool
 | [], _ => true
 | k :: p8, H => G6 TD D k.1 k.2.1 k.2.2 H && b6 TD D p8 (q48 H)
theorem A4 (TD : k4) (D : List j9) : ∀ (p8 : List (List k4 × Nat × Nat)) (H : Nat), b6 TD D p8 H = true →
    ∀ k ∈ p8, ∃ H', G6 TD D k.1 k.2.1 k.2.2 H' = true
  | [], _, _, k, hk => by simp at hk
  | k0 :: p8, H, h, k, hk => by
    simp only [b6, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hk with rfl | hk
    · exact ⟨_, h.1⟩
    · exact A4 TD D p8 _ h.2 k hk
theorem f9 : ∀ S : List Nat, (S.map mkD).map Prod.fst = S
 | [] => rfl
 | a :: l => congrArg (List.cons a) (f9 l)
def F3 : List k4 → List (List k4)
 | [] => [[]]
 | a :: l => F3 l ++ (F3 l).map (fun s => a :: s)
theorem f84 : ∀ L : List k4, (F3 L).map (List.map Prod.fst) = E1 (L.map Prod.fst)
  | [] => rfl
  | a :: l => by
    rw [List.map_cons]
    unfold F3 E1
    rw [← f84 l, List.map_append, List.map_map, List.map_map]
    rfl
theorem F7 : ∀ (L R : List k4), R ∈ F3 L → ∀ e ∈ R, e ∈ L
  | [], R, h, e, he => by
    simp only [F3, List.mem_singleton] at h
    subst h; simp at he
  | a :: l, R, h, e, he => by
    rcases List.mem_append.1 h with h | h
    · exact List.mem_cons_of_mem _ (F7 l R h e he)
    · obtain ⟨P8, M8, rfl⟩ := List.mem_map.1 h
      rcases List.mem_cons.1 he with rfl | he
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (F7 l P8 M8 e he)
def I0 : List k4 := l3.map mkD
def e6 (B : Nat) : List (List k4 × Nat × Nat) :=
 (F3 I0).flatMap (fun R => (List.range (B + 1)).map (fun t => (R, B - t, t)))
theorem P69 (B : Nat) : (e6 B).map (fun k => (k.1.map Prod.fst, k.2)) = l0 B := by
 unfold e6 l0
 rw [Q2 _ _ (List.map Prod.fst) (fun R => (List.range (B + 1)).map (fun t => (R, B - t, t)))
  (fun R => by rw [List.map_map]; rfl), f84, I0, f9]
theorem n40 {B : Nat} {k : List k4 × Nat × Nat} (hk : k ∈ e6 B) : ∀ e ∈ k.1, Good e := by
 obtain ⟨R, R3, hk⟩ := List.mem_flatMap.1 hk
 obtain ⟨t, -, rfl⟩ := List.mem_map.1 hk
 intro e he
 obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (F7 _ R R3 e he)
 exact o3 (I8 w hw)
theorem U7 : ∀ (L R : List k4), R ∈ F3 L → R.Sublist L
  | [], R, h => by
    simp only [F3, List.mem_singleton] at h
    subst h; exact List.Sublist.slnil
  | a :: l, R, h => by
    rcases List.mem_append.1 h with h | h
    · exact (U7 l R h).cons a
    · obtain ⟨P8, M8, rfl⟩ := List.mem_map.1 h
      exact (U7 l P8 M8).cons_cons a
theorem i60 : l3.Nodup := by decide +kernel
theorem v12 {B : Nat} {k : List k4 × Nat × Nat} (hk : k ∈ e6 B) : (k.1.map Prod.fst).Nodup := by
 obtain ⟨R, R3, hk⟩ := List.mem_flatMap.1 hk
 obtain ⟨t, -, rfl⟩ := List.mem_map.1 hk
 have := (U7 _ R R3).map Prod.fst
 rw [I0, f9] at this
 exact i60.sublist this
end U2
namespace L4
open z6 B9 Y2 U2
def l5 (g5 B4 : Nat) (e : k4) : Nat := Nat.land g5 (Nat.xor e.2.2.2.2 (Nat.land e.2.2.2.2 B4))
def F1 (n b' c29 z45 t33 : Nat) : Bool := Nat.blt (b' + 1) (n + 1 - c29) || !(Nat.beq (Nat.land z45 t33) z45)
def U0 (L : List k4) (n b' M3 sd : Nat) (a d g : k4) : List (List k4 × Bool) :=
  [false, true].flatMap (fun a8 => [false, true].map (fun w1 =>
    (u8 a8 d.1 (u8 w1 a.1 L) ++ [g],
      F1 n b' (b0 (!w1) + b0 (!a8)) (Nat.lor (cond w1 0 M3) (cond a8 0 sd)) g.2.2.2.2)))
def u5 (L : List k4) (n b' M3 sd : Nat) (a d : k4) (c : Bool) : List (List k4 × Bool) :=
 cond (H6 (L.map Prod.fst) (r8 c a.1 d.1)) [] (U0 L n b' M3 sd a d (K1 c a d))
def X0 (L : List k4) (n b' M3 sd : Nat) (a d : k4) : List (List k4 × Bool) :=
 u5 L n b' M3 sd a d false ++ u5 L n b' M3 sd a d true
def A1 (L : List k4) (n b' g5 B4 : Nat) : List (List k4 × Bool) :=
 (N4 L).flatMap (fun p => X0 L n b' (l5 g5 B4 p.1) (l5 g5 B4 p.2) p.1 p.2)
def M0 (t' S6 m8 : Nat) (z : k4) : Bool :=
 Nat.beq t' 0 && !(Nat.beq (Nat.land S6 (Nat.lor m8 (Nat.land z.2.1 z.2.2.2.2))) S6)
def y5 (L : List k4) (n b t' S6 m8 : Nat) (a : k4) : List (List k4 × Bool) :=
  cond (H6 (L.map Prod.fst) (a.1 ^^^ R5)) []
    [(u8 false a.1 L ++ [s9 a], Nat.blt (b + 1) n || M0 t' S6 m8 (s9 a)),
     (L ++ [s9 a], Nat.blt (b + 1) (n + 1) || M0 t' S6 m8 (s9 a))]
def r4 (L : List k4) (n b t' S6 m8 : Nat) : List (List k4 × Bool) := L.flatMap (y5 L n b t' S6 m8)
def d0 (L : List k4) (n b t g5 B4 S6 m8 : Nat) : List (List k4 × Nat × Nat × Bool) :=
  (match t with
    | 0 => []
    | t' + 1 => (r4 L n b t' S6 m8).map (fun c => (c.1, b, t', c.2))) ++
  (match b with
    | 0 => []
    | b' + 1 => (A1 L n b' g5 B4).map (fun c => (c.1, b', t, c.2)))
theorem g2 {α β γ : Type} (F : α → List β) (G : β → γ) (F' : α → List γ)
    (h : ∀ a, (F a).map G = F' a) : ∀ l : List α, (l.flatMap F).map G = l.flatMap F'
  | [] => rfl
  | a :: l => by
    simp only [List.flatMap_cons, List.map_append, h, g2 F G F' h l]
theorem Z81 (L : List k4) (n b' M3 sd : Nat) (a d g : k4) :
  (U0 L n b' M3 sd a d g).map Prod.fst = B2 L a d g := rfl
theorem G47 (L : List k4) (n b' M3 sd : Nat) (a d : k4) (c : Bool) :
  (u5 L n b' M3 sd a d c).map Prod.fst = r6 L a d c := by
 unfold u5 r6
 cases H6 (L.map Prod.fst) (r8 c a.1 d.1)
 ·exact Z81 L n b' M3 sd a d _
 ·rfl
theorem i96 (L : List k4) (n b' g5 B4 : Nat) : (A1 L n b' g5 B4).map Prod.fst = x7 L := by
 unfold A1 x7
 exact g2 _ _ _ (fun p => by rw [X0, List.map_append, G47, G47]) _
theorem V29 (L : List k4) (n b t' S6 m8 : Nat) (a : k4) :
  (y5 L n b t' S6 m8 a).map Prod.fst = O1 L a := by
 unfold y5 O1
 cases H6 (L.map Prod.fst) (a.1 ^^^ R5) <;> rfl
theorem B67 (L : List k4) (n b t' S6 m8 : Nat) : (r4 L n b t' S6 m8).map Prod.fst = Y9 L :=
 g2 _ _ _ (V29 L n b t' S6 m8) L
theorem w35 (L : List k4) (n b t g5 B4 S6 m8 : Nat) :
    (d0 L n b t g5 B4 S6 m8).map (fun k => (k.1, k.2.1, k.2.2.1)) = g9 L b t := by
  unfold d0 g9
  rw [List.map_append]
  congr 1
  · cases t with
    | zero => rfl
    | succ t' =>
      show List.map _ (List.map (fun c => (c.1, b, t', c.2)) (r4 L n b t' S6 m8)) =
        List.map (fun c => (c, b, t')) (Y9 L)
      rw [← B67 L n b t' S6 m8, List.map_map, List.map_map]
      rfl
  · cases b with
    | zero => rfl
    | succ b' =>
      show List.map _ (List.map (fun c => (c.1, b', t, c.2)) (A1 L n b' g5 B4)) =
        List.map (fun c => (c, b', t)) (x7 L)
      rw [← i96 L n b' g5 B4, List.map_map, List.map_map]
      rfl
theorem o66 (w : Nat) : ∀ L : List k4, (L.map Prod.fst).Nodup →
    L.length ≤ (L.filter (fun e => !(Nat.beq e.1 w))).length + 1
  | [], _ => by simp
  | e :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    have Z2 := o66 w l h.2
    rw [List.filter_cons]
    by_cases hw : e.1 = w
    · have l6 : ∀ x ∈ l, (!(Nat.beq x.1 w)) = true := by
        intro x hx
        rw [y2]
        simp only [bne_iff_ne, ne_eq]
        intro j4
        exact h.1 (by rw [hw, ← j4]; exact List.mem_map.2 ⟨x, hx, rfl⟩)
      have hb : ¬ ((!(Nat.beq e.1 w)) = true) := by rw [y2, hw]; simp
      rw [if_neg hb, List.filter_eq_self.2 l6, List.length_cons]
    · have hb : (!(Nat.beq e.1 w)) = true := by rw [y2]; simpa using hw
      rw [if_pos hb, List.length_cons, List.length_cons]
      omega
theorem y6 (k : Bool) (w : Nat) (L : List k4) (h : (L.map Prod.fst).Nodup) :
  L.length ≤ (u8 k w L).length + b0 (!k) := by
 cases k
 ·exact o66 w L h
 ·simp [u8, b0]
theorem i89 (k : Bool) (w : Nat) (L : List k4) (h : (L.map Prod.fst).Nodup) : ((u8 k w L).map Prod.fst).Nodup := by
 rw [I1]
 exact h.sublist (w7 _ _ _)
theorem e35 {w : Nat} {L : List k4} {e : k4} (h : e ∈ u8 false w L) : e ∈ L ∧ e.1 ≠ w := by
 have h' := List.mem_filter.1 h
 refine ⟨h'.1, ?_⟩
 have h2 := h'.2
 rw [y2] at h2
 simpa using h2
theorem V76 (i : Nat) : ∀ l : List k4, (P7 l).testBit i = true → ∃ u ∈ l, u.2.2.2.2.testBit i = true
  | [], h => by simp [P7] at h
  | v :: l, h => by
    rw [P7, L5] at h
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact ⟨v, List.mem_cons_self .., h⟩
    · obtain ⟨u, hu, h2⟩ := V76 i l h
      exact ⟨u, List.mem_cons_of_mem _ hu, h2⟩
theorem B38 {TD : k4} {L s0 : List k4} {a g : k4} {i : Nat} (R0 : (L.map Prod.fst).Nodup) (ha : a ∈ L)
  (hs : (l5 TD.2.2.2.2 (acc L 0 0).2 a).testBit i = true) (hg : g.2.2.2.2.testBit i = false)
  (Q1 : ∀ e ∈ s0, e = g ∨ (e ∈ L ∧ e.1 ≠ a.1)) : j0 TD (P7 s0) = true := by
 unfold l5 at hs
 rw [A3, w3, A3] at hs
 have k9 : TD.2.2.2.2.testBit i = true := by
  revert hs; cases TD.2.2.2.2.testBit i <;> simp
 have u0 : a.2.2.2.2.testBit i = true := by
  revert hs; cases a.2.2.2.2.testBit i <;> simp
 have hC : (acc L 0 0).2.testBit i = false := by
  revert hs; rw [u0]; cases (acc L 0 0).2.testBit i <;> simp
 have Y7 : (P7 s0).testBit i = false := by
  cases Z1 : (P7 s0).testBit i
  ·rfl
  ·obtain ⟨u, hu, x6⟩ := V76 i s0 Z1
   rcases Q1 u hu with rfl | ⟨u7, l9⟩
   ·rw [hg] at x6; exact absurd x6 Bool.noConfusion
   ·have o20 : u ≠ a := fun h => l9 (by rw [h])
    rw [A7 i L 0 0 u a u7 ha o20 x6 u0] at hC
    exact absurd hC Bool.noConfusion
 unfold j0
 cases hb : Nat.beq (Nat.land TD.2.2.2.2 (P7 s0)) TD.2.2.2.2
 ·rfl
 ·have he := Nat.eq_of_beq_eq_true hb
  have d6 : (Nat.land TD.2.2.2.2 (P7 s0)).testBit i = TD.2.2.2.2.testBit i := by rw [he]
  rw [A3, k9, Y7] at d6
  exact absurd d6 (by decide)
theorem f72 {TD : k4} {L : List k4} {a d g : k4} {b' : Nat} (R0 : (L.map Prod.fst).Nodup)
  (ha : a ∈ L) (hd : d ∈ L) {c : List k4 × Bool}
  (hc : c ∈ U0 L L.length b' (l5 TD.2.2.2.2 (acc L 0 0).2 a) (l5 TD.2.2.2.2 (acc L 0 0).2 d) a d g)
  (hf : c.2 = true) : p9 c.1 b' = true ∨ j0 TD (P7 c.1) = true := by
 obtain ⟨a8, -, hc⟩ := List.mem_flatMap.1 hc
 obtain ⟨w1, -, rfl⟩ := List.mem_map.1 hc
 simp only [F1, Bool.or_eq_true] at hf
 rcases hf with hf | hf
 ·left
  show Nat.blt (b' + 1) (u8 a8 d.1 (u8 w1 a.1 L) ++ [g]).length = true
  rw [Nat.blt_eq] at hf ⊢
  have h1 := y6 w1 a.1 L R0
  have h2 := y6 a8 d.1 (u8 w1 a.1 L) (i89 w1 a.1 L R0)
  rw [List.length_append, List.length_singleton]
  omega
 ·right
  rw [Bool.not_eq_true'] at hf
  obtain ⟨i, h1, h2⟩ := m4 hf
  rw [L5] at h1
  rcases Bool.or_eq_true_iff.1 h1 with h1 | h1
  ·cases w1
   ·refine B38 R0 ha h1 h2 ?_
    intro e he
    rcases List.mem_append.1 he with he | he
    ·exact Or.inr (e35 (N5 he))
    ·exact Or.inl (List.mem_singleton.1 he)
   ·simp at h1
  ·cases a8
   ·refine B38 R0 hd h1 h2 ?_
    intro e he
    rcases List.mem_append.1 he with he | he
    ·have := e35 he
     exact Or.inr ⟨N5 this.1, this.2⟩
    ·exact Or.inl (List.mem_singleton.1 he)
   ·simp at h1
theorem r34 {TD : k4} {L : List k4} {b' : Nat} (R0 : (L.map Prod.fst).Nodup) {c : List k4 × Bool}
  (hc : c ∈ A1 L L.length b' TD.2.2.2.2 (acc L 0 0).2) (hf : c.2 = true) :
  p9 c.1 b' = true ∨ j0 TD (P7 c.1) = true := by
 obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
 have h2 := x1 L p hp
 have key : ∀ cc, c ∈ u5 L L.length b' (l5 TD.2.2.2.2 (acc L 0 0).2 p.1) (l5 TD.2.2.2.2 (acc L 0 0).2 p.2)
   p.1 p.2 cc → p9 c.1 b' = true ∨ j0 TD (P7 c.1) = true := by
  intro cc hc
  unfold u5 at hc
  cases hb : H6 (L.map Prod.fst) (r8 cc p.1.1 p.2.1)
  ·rw [hb] at hc
   exact f72 R0 h2.1 h2.2 hc hf
  ·rw [hb] at hc
   simp at hc
 rcases List.mem_append.1 hc with hc | hc
 ·exact key false hc
 ·exact key true hc
theorem R35 (i : Nat) : ∀ (l : List k4) (a : Nat), (nl l a).testBit i = true →
    a.testBit i = true ∨ ∃ u ∈ l, (Nat.land u.2.1 u.2.2.2.2).testBit i = true
  | [], _, h => Or.inl h
  | v :: l, a, h => by
    rcases R35 i l _ h with h | ⟨u, hu, h⟩
    · rw [L5] at h
      rcases Bool.or_eq_true_iff.1 h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨v, List.mem_cons_self .., h⟩
    · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, h⟩
theorem V91 {TD : k4} {L s0 : List k4} {z : k4} {t' : Nat}
  (Q1 : ∀ e ∈ s0, e ∈ L ∨ e = z)
  (h : M0 t' (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0) z = true) : y7 TD s0 t' = true := by
 unfold M0 at h
 rw [Bool.and_eq_true, Bool.not_eq_true'] at h
 obtain ⟨j6, h⟩ := h
 obtain ⟨i, h1, h2⟩ := m4 h
 rw [L5, Bool.or_eq_false_iff] at h2
 have Y7 : (nl s0 0).testBit i = false := by
  cases Z1 : (nl s0 0).testBit i
  ·rfl
  ·rcases R35 i s0 0 Z1 with f6 | ⟨u, hu, x6⟩
   ·simp at f6
   ·rcases Q1 u hu with u7 | rfl
    ·rw [M1 i L 0 u u7 x6] at h2
     exact absurd h2.1 Bool.noConfusion
    ·rw [x6] at h2
     exact absurd h2.2 Bool.noConfusion
 unfold y7 X9
 rw [j6, Bool.true_and]
 cases hb : Nat.beq (Nat.land (Nat.land TD.2.1 TD.2.2.2.2) (nl s0 0)) (Nat.land TD.2.1 TD.2.2.2.2)
 ·rfl
 ·have he := Nat.eq_of_beq_eq_true hb
  have d6 : (Nat.land (Nat.land TD.2.1 TD.2.2.2.2) (nl s0 0)).testBit i =
    (Nat.land TD.2.1 TD.2.2.2.2).testBit i := by rw [he]
  rw [A3 (Nat.land TD.2.1 TD.2.2.2.2), h1, Y7] at d6
  exact absurd d6 (by decide)
theorem I40 {TD : k4} {L : List k4} {b t' : Nat} (R0 : (L.map Prod.fst).Nodup) {c : List k4 × Bool}
  (hc : c ∈ r4 L L.length b t' (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0)) (hf : c.2 = true) :
  p9 c.1 b = true ∨ y7 TD c.1 t' = true := by
 obtain ⟨a, -, hc⟩ := List.mem_flatMap.1 hc
 unfold y5 at hc
 cases hb : H6 (L.map Prod.fst) (a.1 ^^^ R5)
 ·rw [hb] at hc
  simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl
  ·change (Nat.blt (b + 1) L.length || M0 t' _ (nl L 0) (s9 a)) = true at hf
   rw [Bool.or_eq_true] at hf
   rcases hf with hf | hf
   ·left
    show Nat.blt (b + 1) (u8 false a.1 L ++ [s9 a]).length = true
    rw [Nat.blt_eq] at hf ⊢
    have h1 := y6 false a.1 L R0
    simp only [b0, Bool.not_false] at h1
    rw [List.length_append, List.length_singleton]
    omega
   ·right
    refine V91 ?_ hf
    intro e he
    rcases List.mem_append.1 he with he | he
    ·exact Or.inl (N5 he)
    ·exact Or.inr (List.mem_singleton.1 he)
  ·change (Nat.blt (b + 1) (L.length + 1) || M0 t' _ (nl L 0) (s9 a)) = true at hf
   rw [Bool.or_eq_true] at hf
   rcases hf with hf | hf
   ·left
    show Nat.blt (b + 1) (L ++ [s9 a]).length = true
    rw [List.length_append, List.length_singleton]
    exact hf
   ·right
    refine V91 ?_ hf
    intro e he
    rcases List.mem_append.1 he with he | he
    ·exact Or.inl he
    ·exact Or.inr (List.mem_singleton.1 he)
 ·rw [hb] at hc
  simp at hc
theorem E77 {TD : k4} {L : List k4} {b t : Nat} (R0 : (L.map Prod.fst).Nodup)
    {k : List k4 × Nat × Nat × Bool}
    (hk : k ∈ d0 L L.length b t TD.2.2.2.2 (acc L 0 0).2 (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0))
    (hf : k.2.2.2 = true) :
    p9 k.1 k.2.1 = true ∨ j0 TD (P7 k.1) = true ∨ y7 TD k.1 k.2.2.1 = true := by
  unfold d0 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      rcases I40 R0 hc hf with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      rcases r34 R0 hc hf with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
def v3 {α : Type} : List α → Nat → Option α
 | [], _ => none
 | e :: _, 0 => some e
 | _ :: l, n + 1 => v3 l n
theorem K7 {α : Type} : ∀ (l : List α) (n : Nat) (e : α), v3 l n = some e → e ∈ l
  | [], _, _, h => by simp [v3] at h
  | x :: l, 0, e, h => by
      simp only [v3, Option.some.injEq] at h
      subst h; exact List.mem_cons_self ..
  | x :: l, n + 1, e, h => List.mem_cons_of_mem _ (K7 l n e h)
def N3 (J5 : List (List (List j9))) (x : Nat) : Option j9 :=
  match v3 J5 (x / 128) with
  | some D2 =>
    match v3 D2 (x / 8 % 16) with
    | some X1 => v3 X1 (x % 8)
    | none => none
  | none => none
theorem N94 (J5 : List (List (List j9))) (x : Nat) (e : j9) (h : N3 J5 x = some e) :
  ∃ D2 ∈ J5, ∃ X1 ∈ D2, e ∈ X1 := by
 unfold N3 at h
 split at h
 ·rename_i D2 h2
  split at h
  ·rename_i X1 h1
   exact ⟨D2, K7 _ _ _ h2, X1, K7 _ _ _ h1, K7 _ _ _ h⟩
  ·cases h
 ·cases h
def F9 : List Nat → List Nat → Bool
 | [], [] => true
 | a :: l, b :: m => Nat.beq a b && F9 l m
 | _, _ => false
theorem H66 : ∀ (l m : List Nat), F9 l m = true → l = m
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [F9] at h
  | _ :: _, [], h => by simp [F9] at h
  | a :: l, b :: m, h => by
    simp only [F9, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, H66 l m h.2]
def D0 (e k : j9) : Bool := F9 e.1 k.1 && Nat.beq e.2.1 k.2.1 && Nat.beq e.2.2 k.2.2
theorem t45 {e k : j9} (h : D0 e k = true) : e = k := by
 obtain ⟨S, b, t⟩ := e
 obtain ⟨S', b', t'⟩ := k
 simp only [D0, Bool.and_eq_true] at h
 rw [H66 _ _ h.1.1, Nat.eq_of_beq_eq_true h.1.2, Nat.eq_of_beq_eq_true h.2]
def W2 (J5 : List (List (List j9))) (i : Nat) (k : j9) : Bool :=
 match N3 J5 i with
 | some e => D0 e (p6 k.1, k.2.1, k.2.2)
 | none => false
def N6 (TD : k4) (J5 : List (List (List j9))) (L : List k4) (b t c x : Nat) : Bool :=
 match c with
 | 0 => j0 TD (P7 L)
 | 1 => p9 L b
 | 2 => y7 TD L t
 | 3 => Q3 TD L t
 | 4 => M7 TD L b false x
 | 5 => M7 TD L b true x
 | _ => W2 J5 x (L.map Prod.fst, b, t)
def o1 {α : Type} (X : List (List (List α))) : List α := (X.map List.flatten).flatten
def T3 (X : List (List (List (j9 × Nat)))) : List (List (List j9)) := X.map (List.map (List.map Prod.fst))
theorem x11 {α : Type} {X : List (List (List α))} {e : α} : e ∈ o1 X ↔ ∃ B4 ∈ X, ∃ m5 ∈ B4, e ∈ m5 := by
 unfold o1
 rw [List.mem_flatten]
 constructor
 ·rintro ⟨l, z5, he⟩
  obtain ⟨B4, t4, rfl⟩ := List.mem_map.1 z5
  obtain ⟨m5, H7, r75⟩ := List.mem_flatten.1 he
  exact ⟨B4, t4, m5, H7, r75⟩
 ·rintro ⟨B4, t4, m5, H7, he⟩
  exact ⟨B4.flatten, List.mem_map.2 ⟨B4, t4, rfl⟩, List.mem_flatten.2 ⟨m5, H7, he⟩⟩
theorem u12 {X : List (List (List (j9 × Nat)))} {e : j9} (h : ∃ D2 ∈ T3 X, ∃ X1 ∈ D2, e ∈ X1) :
  e ∈ (o1 X).map Prod.fst := by
 obtain ⟨D2, w52, X1, Y68, he⟩ := h
 obtain ⟨B4, t4, rfl⟩ := List.mem_map.1 w52
 obtain ⟨m5, H7, rfl⟩ := List.mem_map.1 Y68
 obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
 exact List.mem_map.2 ⟨p, x11.2 ⟨B4, t4, m5, H7, hp⟩, rfl⟩
theorem H99 {α : Type} (p : α → Bool) (X : List (List (List α)))
  (h : X.all (fun B4 => B4.all (fun m5 => m5.all p)) = true) : (o1 X).all p = true := by
 rw [List.all_eq_true] at h ⊢
 intro e he
 obtain ⟨B4, t4, m5, H7, he⟩ := x11.1 he
 have h2 := List.all_eq_true.1 (h B4 t4) m5 H7
 exact List.all_eq_true.1 h2 e he
def H91 (W : List (List (List Nat))) (i : Nat) : Nat :=
  match v3 W (i / 64) with
  | some a =>
    match v3 a (i / 8 % 8) with
    | some b => (v3 b (i % 8)).getD 0
    | none => 0
  | none => 0
def s5 (W : List (List (List Nat))) (w : Nat) : Nat → Nat → List Nat
 | 0, _ => []
 | n + 1, v => H91 W (v % 2 ^ w) :: s5 W w n (v / 2 ^ w)
def P95 (W : List (List (List Nat))) (w : Nat) (l : List Nat) : List (j9 × Nat) :=
 l.map (fun e => ((s5 W w (e % 16) (e / 4096), e / 16 % 16, e / 256 % 16), e / 2 ^ (12 + w * (e % 16))))
theorem H77 {T : Nat} {TD : k4} {J5 : List (List (List j9))} {L : List k4} {b t c x : Nat} (k9 : TD.1 = T)
    (q6 : Good TD) (hL : ∀ e ∈ L, Good e) (R0 : (L.map Prod.fst).Nodup)
    (hD : ∀ e, (∃ D2 ∈ J5, ∃ X1 ∈ D2, e ∈ X1) → e = (p6 (L.map Prod.fst), b, t) → ¬ w8 T e.1 e.2.1 e.2.2)
    (h : N6 TD J5 L b t c x = true) : ¬ w8 T (L.map Prod.fst) b t := by
  match c, h with
  | 0, h => exact A2 P3 b t k9 q6 hL h
  | 1, h => exact f5 P3 b t R0 h
  | 2, h => exact U6 P3 b t k9 q6 hL h
  | 3, h => exact H12 P3 b t k9 q6 hL h
  | 4, h => exact d9 P3 t k9 q6 hL R0 h
  | 5, h => exact d9 P3 t k9 q6 hL R0 h
  | n + 6, h =>
    change W2 J5 x (L.map Prod.fst, b, t) = true at h
    intro K5
    unfold W2 at h
    cases he : N3 J5 x with
    | none => rw [he] at h; cases h
    | some e =>
      rw [he] at h
      have e1 := t45 h
      apply hD e (N94 J5 _ e he) e1
      rw [e1]
      show N8 J6 P3 T (p6 (L.map Prod.fst)).toFinset b t
      rw [V28]
      exact K5
def R10 (E3 n H : Nat) : Nat :=
 cond (Nat.blt (H % 8) 4) (H / 8) (cond (Nat.blt (H % 8) 6) (H / 2 ^ (3 + n)) (H / 2 ^ (3 + E3)))
end L4
namespace e7
open z6 B9 Y2 U2 L4
def m7 (W : List (List (List Nat))) (w : Nat) : Nat → Nat → List (j9 × Nat)
  | 0, _ => []
  | k + 1, v =>
    (fun e : Nat => ((s5 W w (e % 16) (e / 4096), e / 16 % 16, e / 256 % 16), e / 2 ^ (12 + w * (e % 16))))
      (v / 2 ^ 16 % 2 ^ (v % 2 ^ 16)) :: m7 W w k (v / 2 ^ (16 + v % 2 ^ 16))
def W0 (o : Option Nat) (f : Nat → Option Nat) : Option Nat :=
 match o with
 | none => none
 | some h => f h
theorem T8 {o : Option Nat} {f : Nat → Option Nat} {r : Nat} (h : W0 o f = some r) :
  ∃ x, o = some x ∧ f x = some r := by
 cases o with
 | none => cases h
 | some x => exact ⟨x, rfl, h⟩
def Y8 (TD : k4) (J5 : List (List (List j9))) (E3 m : Nat) (L : List k4) (b t H : Nat) : Bool :=
 N6 TD J5 L b t (H % 8) (cond (Nat.blt (H % 8) 6) (H / 8 % 2 ^ m) (H / 8 % 2 ^ E3))
def o6 (TD : k4) (J5 : List (List (List j9))) (E3 : Nat) (S : List Nat) (g : Nat) (L : List k4) (m b t : Nat)
    (f : Bool) (H : Nat) : Option Nat :=
  cond f (some H) (cond (H6 S g) (some H) (cond (Y8 TD J5 E3 m L b t H) (some (R10 E3 m H)) none))
theorem Y49 {TD : k4} {J5 : List (List (List j9))} {E3 : Nat} {S : List Nat} {g : Nat} {L : List k4}
  {m b t : Nat} {f : Bool} {H r : Nat} (h : o6 TD J5 E3 S g L m b t f H = some r) :
  f = true ∨ H6 S g = true ∨ ∃ c x, N6 TD J5 L b t c x = true := by
 cases f
 ·cases hb : H6 S g
  ·cases hk : Y8 TD J5 E3 m L b t H
   ·unfold o6 at h
    rw [hb, hk] at h
    cases h
   ·exact Or.inr (Or.inr ⟨_, _, hk⟩)
  ·exact Or.inr (Or.inl rfl)
 ·exact Or.inl rfl
theorem l76 {f b : Bool} {P : Prop} (hb : b = false) (e : f = true ∨ b = true ∨ P) : f = true ∨ P := by
 rcases e with e | e | e
 ·exact Or.inl e
 ·rw [hb] at e; cases e
 ·exact Or.inr e
def n0 (L : List k4) (a d g : k4) (w1 a8 : Bool) : List k4 := u8 a8 d.1 (u8 w1 a.1 L) ++ [g]
def z8 (n b' M3 sd : Nat) (g : k4) (w1 a8 : Bool) : Bool :=
 F1 n b' (b0 (!w1) + b0 (!a8)) (Nat.lor (cond w1 0 M3) (cond a8 0 sd)) g.2.2.2.2
def y1 (TD : k4) (J5 : List (List (List j9))) (E3 : Nat) (L : List k4) (n b t' S6 m8 : Nat) :
    List k4 → Nat → Option Nat
  | [], H => some H
  | a :: l, H =>
    W0 (o6 TD J5 E3 (L.map Prod.fst) (a.1 ^^^ R5) (u8 false a.1 L ++ [s9 a]) n b t'
        (Nat.blt (b + 1) n || M0 t' S6 m8 (s9 a)) H) fun H1 =>
    W0 (o6 TD J5 E3 (L.map Prod.fst) (a.1 ^^^ R5) (L ++ [s9 a]) (n + 1) b t'
        (Nat.blt (b + 1) (n + 1) || M0 t' S6 m8 (s9 a)) H1) fun H2 =>
    y1 TD J5 E3 L n b t' S6 m8 l H2
theorem h16 {TD : k4} {J5 : List (List (List j9))} {E3 : Nat} {L : List k4} {n b t' S6 m8 : Nat} :
    ∀ (l : List k4) (H r : Nat), y1 TD J5 E3 L n b t' S6 m8 l H = some r →
    ∀ a ∈ l, ∀ k ∈ y5 L n b t' S6 m8 a, k.2 = true ∨ ∃ cc x, N6 TD J5 k.1 b t' cc x = true
  | [], _, _, _, a, ha, _, _ => by simp at ha
  | a0 :: l, H, r, h, a, ha, k, hk => by
    unfold y1 at h
    obtain ⟨H1, h1, h⟩ := T8 h
    obtain ⟨H2, h2, d6⟩ := T8 h
    rcases List.mem_cons.1 ha with rfl | ha
    · unfold y5 at hk
      cases hb : H6 (L.map Prod.fst) (a.1 ^^^ R5)
      · rw [hb] at hk
        simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hk
        rcases hk with rfl | rfl
        · exact l76 hb (Y49 h1)
        · exact l76 hb (Y49 h2)
      · rw [hb] at hk
        simp at hk
    · exact h16 l H2 r d6 a ha k hk
theorem L12 {o : Option Nat} (h : o.isSome = true) : ∃ r, o = some r := by
 cases o with
 | none => cases h
 | some r => exact ⟨r, rfl⟩
def x4 (x k m : Nat) : Nat := Nat.lor (Nat.land x m) (Nat.shiftLeft (Nat.xor x (Nat.land x m)) k)
theorem l89 (x k m p : Nat) : (x4 x k m).testBit p = true ↔
  (x.testBit p = true ∧ m.testBit p = true) ∨ (k ≤ p ∧ x.testBit (p - k) = true ∧ m.testBit (p - k) = false) := by
 unfold x4
 rw [L5, A3, R1, w3, A3]
 cases x.testBit p <;> cases m.testBit p <;> cases x.testBit (p - k) <;> cases m.testBit (p - k) <;> simp
def j5 (g w x : Nat) : Prop :=
 ∀ p, x.testBit p = true ↔ (p < 4096 ∧ p % (64 * g) < g ∧ w.testBit (g * (p / (64 * g)) + p % (64 * g)) = true)
theorem F8 {g h w x m : Nat} (hx : j5 g w x) (hm : ∀ p, m.testBit p = true ↔ (p < 4096 ∧ p % (64 * g) < h))
    (d54 : h < g)
    (G18 : ∀ p, p < 4096 → p % (64 * g) < h →
      p % (64 * h) < h ∧ h * (p / (64 * h)) + p % (64 * h) = g * (p / (64 * g)) + p % (64 * g))
    (Z74 : ∀ p, p < 4096 → p % (64 * h) < h → ¬ p % (64 * g) < h →
      63 * h ≤ p ∧ (p - 63 * h) % (64 * g) < g ∧ h ≤ (p - 63 * h) % (64 * g) ∧
      g * ((p - 63 * h) / (64 * g)) + (p - 63 * h) % (64 * g) = h * (p / (64 * h)) + p % (64 * h))
    (k75 : ∀ p, 63 * h ≤ p → p - 63 * h < 4096 → (p - 63 * h) % (64 * g) < g → ¬ (p - 63 * h) % (64 * g) < h →
      p < 4096 ∧ p % (64 * h) < h ∧
      g * ((p - 63 * h) / (64 * g)) + (p - 63 * h) % (64 * g) = h * (p / (64 * h)) + p % (64 * h)) :
    j5 h w (x4 x (63 * h) m) := by
  intro p
  have L50 : m.testBit (p - 63 * h) = false ↔ ¬ (p - 63 * h < 4096 ∧ (p - 63 * h) % (64 * g) < h) := by
    rw [← hm]; simp
  rw [l89, hx p, hx (p - 63 * h), hm p, L50]
  constructor
  · rintro (⟨⟨h1, -, d6⟩, -, h5⟩ | ⟨f6, ⟨h1, h2, d6⟩, A5⟩)
    · obtain ⟨e1, e2⟩ := G18 p h1 h5
      exact ⟨h1, e1, by rw [e2]; exact d6⟩
    · have P5 : ¬ (p - 63 * h) % (64 * g) < h := fun d5 => A5 ⟨h1, d5⟩
      obtain ⟨e1, e2, e8⟩ := k75 p f6 h1 h2 P5
      exact ⟨e1, e2, by rw [← e8]; exact d6⟩
  · rintro ⟨h1, h2, d6⟩
    by_cases c : p % (64 * g) < h
    · obtain ⟨-, e2⟩ := G18 p h1 c
      exact Or.inl ⟨⟨h1, by omega, by rw [← e2]; exact d6⟩, h1, c⟩
    · obtain ⟨e1, e2, e8, T0⟩ := Z74 p h1 h2 c
      exact Or.inr ⟨e1, ⟨by omega, e2, by rw [T0]; exact d6⟩, fun d5 => absurd d5.2 (by omega)⟩
def V6 (G h : Nat) : Nat → Nat
 | 0 => 0
 | n + 1 => Nat.lor (2 ^ h - 1) (Nat.shiftLeft (V6 G h n) G)
theorem M4 (G h : Nat) (d5 : h ≤ G) : ∀ n p, (V6 G h n).testBit p = true ↔ (p < G * n ∧ p % G < h)
  | 0, p => by simp [V6]
  | n + 1, p => by
    rw [V6, L5, R1, Nat.testBit_two_pow_sub_one, Nat.mul_succ]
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
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, M4 G h d5 n (p - G)]
      constructor
      · rintro (h1 | ⟨-, h2, d6⟩)
        · omega
        · exact ⟨by omega, d6⟩
      · rintro ⟨h1, h2⟩; exact Or.inr ⟨by omega, by omega, h2⟩
theorem y43 : ∀ p, (V6 4096 32 1).testBit p = true ↔ (p < 4096 ∧ p % (64 * 64) < 32) :=
 M4 4096 32 (by decide) 1
theorem z78 : ∀ p, (V6 2048 16 2).testBit p = true ↔ (p < 4096 ∧ p % (64 * 32) < 16) :=
 M4 2048 16 (by decide) 2
theorem L17 : ∀ p, (V6 1024 8 4).testBit p = true ↔ (p < 4096 ∧ p % (64 * 16) < 8) :=
 M4 1024 8 (by decide) 4
theorem w66 : ∀ p, (V6 512 4 8).testBit p = true ↔ (p < 4096 ∧ p % (64 * 8) < 4) :=
 M4 512 4 (by decide) 8
theorem r92 : ∀ p, (V6 256 2 16).testBit p = true ↔ (p < 4096 ∧ p % (64 * 4) < 2) :=
 M4 256 2 (by decide) 16
theorem F82 : ∀ p, (V6 128 1 32).testBit p = true ↔ (p < 4096 ∧ p % (64 * 2) < 1) :=
 M4 128 1 (by decide) 32
def D5 (w : Nat) : Nat :=
 x4 (x4 (x4 (x4 (x4 (x4 w (63 * 32) (V6 4096 32 1)) (63 * 16) (V6 2048 16 2)) (63 * 8) (V6 1024 8 4))
  (63 * 4) (V6 512 4 8)) (63 * 2) (V6 256 2 16)) (63 * 1) (V6 128 1 32)
theorem m61 {w : Nat} (hw : w < 2 ^ 64) : D5 w = W9 w := by
 have f6 : j5 64 w w := by
  intro p
  by_cases hp : p < 64
  ·rw [show 64 * (p / (64 * 64)) + p % (64 * 64) = p by omega]
   exact ⟨fun h => ⟨by omega, by omega, h⟩, fun h => h.2.2⟩
  ·rw [i68 hw (by omega)]
   simp only [Bool.false_eq_true, false_iff]
   rintro ⟨h1, h2, -⟩
   omega
 have h1 := F8 f6 y43 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have h2 := F8 h1 z78 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have d6 := F8 h2 L17 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have A5 := F8 d6 w66 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have h5 := F8 A5 r92 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have P5 := F8 h5 F82 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 apply Nat.eq_of_testBit_eq
 intro p
 apply Bool.eq_iff_iff.2
 unfold D5
 rw [P5 p, U1]
 simp only [Bool.and_eq_true, decide_eq_true_eq]
 constructor
 ·rintro ⟨p4, t7, A6⟩
  exact ⟨⟨p4, by omega⟩, by rw [show p / 64 = 1 * (p / (64 * 1)) + p % (64 * 1) by omega]; exact A6⟩
 ·rintro ⟨⟨p4, t7⟩, A6⟩
  exact ⟨p4, by omega, by rw [show 1 * (p / (64 * 1)) + p % (64 * 1) = p / 64 by omega]; exact A6⟩
def S29 (w : Nat) : k4 := a5 w (D5 w)
theorem e34 : ∀ (S : List Nat), (∀ w ∈ S, w < 2 ^ 64) → S.map S29 = S.map mkD
  | [], _ => rfl
  | w :: S, h => by
    rw [List.map_cons, List.map_cons, e34 S (fun v hv => h v (List.mem_cons_of_mem _ hv))]
    show a5 w (D5 w) :: _ = a5 w (W9 w) :: _
    rw [m61 (h w (List.mem_cons_self ..))]
end e7
namespace e7
open z6 B9 Y2 U2 L4
def Sub (x y : Nat) : Prop := ∀ i, x.testBit i = true → y.testBit i = true
section y57
variable {T : Nat} {TD : k4} {L : List k4}
theorem I3 (k9 : TD.1 = T) (q6 : Good TD) (hL : ∀ e ∈ L, Good e) {B4 : Nat} (t4 : Sub (acc L 0 0).2 B4)
  {e : k4} (he : e ∈ L) {p : Nat} (h : (m3 TD e B4).testBit p = true) :
  p < 4096 ∧ p % 64 = 0 ∧ ∀ hp : p / 64 < 64, m2 J6 (U9 T) (L.map Prod.fst).toFinset e.1 ⟨p / 64, hp⟩ := by
 unfold m3 y4 at h
 simp only [A3, F0, Bool.and_eq_true, decide_eq_true_eq] at h
 obtain ⟨h1, hp1, hp2⟩ := h
 refine ⟨hp1, hp2, fun hp => ?_⟩
 obtain ⟨j, hj, X4⟩ := (I9 _ _).1 h1
 simp only [w3, A3] at X4
 have e1 : (p + j) / 64 = p / 64 := by omega
 have e2 : (p + j) % 64 = j := by omega
 have hu : TD.2.2.2.2.testBit (p + j) = true ∧ e.2.2.2.2.testBit (p + j) = true ∧
   B4.testBit (p + j) = false := by
  revert X4
  cases TD.2.2.2.2.testBit (p + j) <;> cases e.2.2.2.2.testBit (p + j) <;>
   cases B4.testBit (p + j) <;> simp
 obtain ⟨Y4, G4, g7⟩ := hu
 rw [C6 q6, e1, e2, k9] at Y4
 have F4 := (C6 (hL e he) _).1 G4
 rw [e1, e2] at F4
 refine ⟨⟨j, hj⟩, Y4.2, F4.2, fun v hv Y6 => ?_⟩
 obtain ⟨e', j1, rfl⟩ := q8 hv
 show e'.1.testBit (p / 64) = e'.1.testBit j
 by_contra l9
 have d6 : e'.2.2.2.2.testBit (p + j) = true := by
  rw [C6 (hL e' j1), e1, e2]; exact ⟨Y4.1, l9⟩
 have f4 : e' ≠ e := fun f6 => Y6 (by rw [f6])
 have A5 := t4 _ (A7 (p + j) L 0 0 e' e j1 he f4 d6 G4)
 rw [g7] at A5
 exact Bool.noConfusion A5
theorem d40 (k9 : TD.1 = T) (q6 : Good TD) (hL : ∀ e ∈ L, Good e) {B4 : Nat} (t4 : Sub (acc L 0 0).2 B4)
    {e e' : k4} (he : e ∈ L) (j1 : e' ∈ L)
    (l9 : e.1 ≠ e'.1) (h : pr (e, m3 TD e B4) (e', m3 TD e' B4) = true) :
    H8 J6 (U9 T) (L.map Prod.fst).toFinset e.1 e'.1 := by
  have key : ∀ f : k4, Good f → J7 (Nat.land (m3 TD e B4) (m3 TD e' B4)) f.2.2.2.1 = true →
      ∃ x y : Fin 64, m2 J6 (U9 T) (L.map Prod.fst).toFinset e.1 x ∧
        m2 J6 (U9 T) (L.map Prod.fst).toFinset e'.1 x ∧
        m2 J6 (U9 T) (L.map Prod.fst).toFinset e.1 y ∧
        m2 J6 (U9 T) (L.map Prod.fst).toFinset e'.1 y ∧ f.1.testBit x.val ≠ f.1.testBit y.val := by
    intro f hf hv
    obtain ⟨p, I6, h1, h2, d6, A5⟩ := G5 hv
    rw [A3, Bool.and_eq_true] at h1 h2
    obtain ⟨p4, t7, A6⟩ := I3 k9 q6 hL t4 he h1.1
    obtain ⟨-, -, O8⟩ := I3 k9 q6 hL t4 j1 h1.2
    obtain ⟨n7, t8, w5⟩ := I3 k9 q6 hL t4 he h2.1
    obtain ⟨-, -, Q8⟩ := I3 k9 q6 hL t4 j1 h2.2
    have r1 : p / 64 < 64 := by omega
    have B0 : I6 / 64 < 64 := by omega
    rw [(hf p).2.2.1] at d6
    rw [(hf I6).2.2.1] at A5
    simp only [p4, t7, n7, t8, decide_true, Bool.true_and] at d6 A5
    refine ⟨⟨p / 64, r1⟩, ⟨I6 / 64, B0⟩, A6 r1, O8 r1, w5 B0, Q8 B0, ?_⟩
    show f.1.testBit (p / 64) ≠ f.1.testBit (I6 / 64)
    rw [d6, A5]; exact Bool.noConfusion
  unfold pr j7 at h
  dsimp only at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨x, y, s1, s2, C7, n9, hd⟩ := key e (hL e he) h
    exact ⟨l9, x, y, s1, s2, C7, n9, Or.inl hd⟩
  · obtain ⟨x, y, s1, s2, C7, n9, hd⟩ := key e' (hL e' j1) h
    exact ⟨l9, x, y, s1, s2, C7, n9, Or.inr hd⟩
theorem e58 (k9 : TD.1 = T) (q6 : Good TD) (hL : ∀ e ∈ L, Good e) {B4 : Nat} (t4 : Sub (acc L 0 0).2 B4)
  {e : k4} (he : e ∈ L)
  (h : l8 TD (e, m3 TD e B4) = true) : K3 J6 (U9 T) (L.map Prod.fst).toFinset e.1 := by
 unfold l8 at h
 dsimp only at h
 rw [Bool.or_eq_true] at h
 rcases h with h | h
 ·obtain ⟨p, I6, h1, h2, d6, A5⟩ := G5 h
  rw [A3, Bool.and_eq_true] at h1 h2
  obtain ⟨p4, t7, A6⟩ := I3 k9 q6 hL t4 he h1.1
  obtain ⟨n7, t8, w5⟩ := I3 k9 q6 hL t4 he h2.1
  have r1 : p / 64 < 64 := by omega
  have B0 : I6 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [(q6 p).2.2.1] at t1
  rw [(q6 I6).2.2.1] at t2
  rw [(hL e he p).2.2.1] at d6
  rw [(hL e he I6).2.2.1] at A5
  simp only [p4, t7, n7, t8, decide_true, Bool.true_and, k9] at d6 A5 t1 t2
  refine ⟨⟨p / 64, r1⟩, ⟨I6 / 64, B0⟩, A6 r1, w5 B0, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (I6 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (I6 / 64)
   rw [d6, A5]; exact Bool.noConfusion
 ·obtain ⟨p, I6, h1, h2, d6, A5⟩ := G5 h
  rw [A3, Bool.and_eq_true] at h1 h2
  obtain ⟨p4, t7, A6⟩ := I3 k9 q6 hL t4 he h1.1
  obtain ⟨n7, t8, w5⟩ := I3 k9 q6 hL t4 he h2.1
  have r1 : p / 64 < 64 := by omega
  have B0 : I6 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [w3, (q6 p).2.2.1, F0] at t1
  rw [w3, (q6 I6).2.2.1, F0] at t2
  rw [(hL e he p).2.2.1] at d6
  rw [(hL e he I6).2.2.1] at A5
  simp only [p4, t7, n7, t8, decide_true, Bool.true_and, k9, Bool.xor_true, Bool.not_eq_true'] at d6 A5 t1 t2
  refine ⟨⟨p / 64, r1⟩, ⟨I6 / 64, B0⟩, A6 r1, w5 B0, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (I6 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (I6 / 64)
   rw [d6, A5]; exact Bool.noConfusion
def V5 (TD : k4) (C : List k4) (B4 len b : Nat) (β : Bool) : Bool :=
 Nat.blt (b + 2) (len + C.length + b0 β) && n8 pr (C.map (fun e => (e, m3 TD e B4))) &&
  (!β || (C.map (fun e => (e, m3 TD e B4))).all (l8 TD))
theorem d83 (ok : Nat → Prop) (t : Nat) (k9 : TD.1 = T) (q6 : Good TD) (hL : ∀ e ∈ L, Good e)
  (R0 : (L.map Prod.fst).Nodup) {C : List k4} (w9 : ∀ e ∈ C, e ∈ L) (m6 : (C.map Prod.fst).Nodup)
  {B4 len b : Nat} (t4 : Sub (acc L 0 0).2 B4) (hlen : len ≤ L.length) {β : Bool}
  (h : V5 TD C B4 len b β = true) : ¬ N8 J6 ok T (L.map Prod.fst).toFinset b t := by
 intro K5
 have o5 := n4 J6 (U9 T) ok T (fun _ => rfl) K5
 unfold V5 at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨⟨V3, r3⟩, L9⟩ := h
 have O2 : ∀ i ∈ (C.map Prod.fst).toFinset, ∃ e ∈ C, e.1 = i := by
  intro i hi; rw [List.mem_toFinset, List.mem_map] at hi; exact hi
 have l7 : u9 J6 (U9 T) (L.map Prod.fst).toFinset (C.map Prod.fst).toFinset β := by
  refine ⟨fun w hw => ?_, ?_, ?_⟩
  ·obtain ⟨e, he, rfl⟩ := O2 w hw
   exact List.mem_toFinset.2 (List.mem_map_of_mem (w9 e he))
  ·intro i hi j hj hij
   obtain ⟨Z4, G3, rfl⟩ := O2 i hi
   obtain ⟨D8, W1, rfl⟩ := O2 j hj
   have l9 : (Z4, m3 TD Z4 B4) ≠ (D8, m3 TD D8 B4) :=
    fun f6 => hij (by rw [(Prod.mk.inj f6).1])
   rcases J9 pr _ r3 _ (List.mem_map_of_mem (f := fun e => (e, m3 TD e B4)) G3)
    _ (List.mem_map_of_mem (f := fun e => (e, m3 TD e B4)) W1) l9 with h1 | h1
   ·exact d40 k9 q6 hL t4 (w9 _ G3) (w9 _ W1) hij h1
   ·exact e88 J6 (U9 T) (d40 k9 q6 hL t4 (w9 _ W1) (w9 _ G3) (Ne.symm hij) h1)
  ·intro hb i hi
   obtain ⟨Z4, G3, rfl⟩ := O2 i hi
   rw [hb] at L9
   simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at L9
   exact e58 k9 q6 hL t4 (w9 _ G3)
    (L9 _ (List.mem_map_of_mem (f := fun e => (e, m3 TD e B4)) G3))
 have h1 := o5.2 _ β l7
 rw [List.toFinset_card_of_nodup R0, List.toFinset_card_of_nodup m6] at h1
 simp only [List.length_map] at h1
 have h2 : b + 2 < len + C.length + b0 β := by rw [← Nat.blt_eq]; exact V3
 omega
end y57
theorem T65 (i : Nat) {l₁ l₂ : List k4} (hs : l₁.Sublist l₂) : ∀ (m5 B4 C4 f8 : Nat),
    (m5.testBit i = true → C4.testBit i = true) → (B4.testBit i = true → f8.testBit i = true) →
    ((acc l₁ m5 B4).1.testBit i = true → (acc l₂ C4 f8).1.testBit i = true) ∧
    ((acc l₁ m5 B4).2.testBit i = true → (acc l₂ C4 f8).2.testBit i = true) := by
  induction hs with
  | slnil => intro m5 B4 C4 f8 h1 h2; exact ⟨h1, h2⟩
  | cons a _ Z2 =>
    intro m5 B4 C4 f8 h1 h2
    simp only [acc]
    apply Z2
    · intro h; rw [L5, h1 h]; rfl
    · intro h; rw [L5, h2 h]; rfl
  | cons_cons a _ Z2 =>
    intro m5 B4 C4 f8 h1 h2
    simp only [acc]
    apply Z2
    · intro h
      rw [L5] at h ⊢
      rcases Bool.or_eq_true_iff.1 h with h | h
      · rw [h1 h]; rfl
      · rw [h, Bool.or_true]
    · intro h
      rw [L5, A3] at h ⊢
      rcases Bool.or_eq_true_iff.1 h with h | h
      · rw [h2 h]; rfl
      · rw [Bool.and_eq_true] at h
        rw [h1 h.1, h.2]; simp
theorem N60 (g : k4) : ∀ (l : List k4) (m5 B4 : Nat), acc (l ++ [g]) m5 B4 =
    (Nat.lor (acc l m5 B4).1 g.2.2.2.2, Nat.lor (acc l m5 B4).2 (Nat.land (acc l m5 B4).1 g.2.2.2.2))
  | [], _, _ => rfl
  | e :: l, m5, B4 => by
    rw [List.cons_append]
    simp only [acc]
    exact N60 g l _ _
theorem e10 (k : Bool) (w : Nat) (L : List k4) : (u8 k w L).Sublist L := by
 cases k
 ·exact List.filter_sublist
 ·exact List.Sublist.refl _
theorem U35 {k : Bool} {w : Nat} {L : List k4} {e : k4} (he : e ∈ L) (h : (k || !(Nat.beq e.1 w)) = true) :
  e ∈ u8 k w L := by
 cases k
 ·rw [Bool.false_or] at h
  exact List.mem_filter.2 ⟨he, h⟩
 ·exact he
theorem P45 {S : List Nat} {x : Nat} (h : H6 S x = false) : x ∉ S := by
 intro hx
 have h1 : S.any (fun v => Nat.beq v x) = true := List.any_eq_true.2 ⟨x, hx, Nat.beq_refl x⟩
 unfold H6 at h
 rw [h1] at h
 simp at h
def g8 (TD : k4) (L : List k4) (n m5 B4 b' x : Nat) (a d g : k4) (w1 a8 : Bool) : Bool :=
  (fun C : List k4 => C.all (fun e => (w1 || !(Nat.beq e.1 a.1)) && (a8 || !(Nat.beq e.1 d.1))) &&
    V5 TD C (Nat.lor B4 (Nat.land m5 g.2.2.2.2)) (n + 1 - (b0 (!w1) + b0 (!a8))) b' (Nat.beq (x % 2) 1))
  (q5 (g :: L) (x / 2))
theorem m84 {T : Nat} {TD : k4} {L : List k4} {a d g : k4} {w1 a8 : Bool} {b' t x : Nat}
  (k9 : TD.1 = T) (q6 : Good TD) (R0 : (L.map Prod.fst).Nodup) (I5 : g.1 ∉ L.map Prod.fst)
  (d8 : ∀ e ∈ n0 L a d g w1 a8, Good e) (j32 : ((n0 L a d g w1 a8).map Prod.fst).Nodup)
  (h : g8 TD L L.length (acc L 0 0).1 (acc L 0 0).2 b' x a d g w1 a8 = true) :
  ¬ N8 J6 P3 T ((n0 L a d g w1 a8).map Prod.fst).toFinset b' t := by
 unfold g8 at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨hm, hf⟩ := h
 refine d83 P3 t k9 q6 d8 j32 (C := q5 (g :: L) (x / 2)) ?_ ?_ ?_ ?_ hf
 ·intro e he
  have j1 := (S2 (g :: L) (x / 2)).subset he
  rcases List.mem_cons.1 j1 with rfl | heL
  ·exact List.mem_append_right _ (List.mem_singleton_self _)
  ·have hc := List.all_eq_true.1 hm e he
   rw [Bool.and_eq_true] at hc
   exact List.mem_append_left _ (U35 (U35 heL hc.1) hc.2)
 ·exact (List.nodup_cons.2 ⟨I5, R0⟩).sublist ((S2 (g :: L) (x / 2)).map Prod.fst)
 ·intro i hi
  have hs : (n0 L a d g w1 a8).Sublist (L ++ [g]) :=
   ((e10 a8 d.1 _).trans (e10 w1 a.1 L)).append_right [g]
  have h2 := (T65 i hs 0 0 0 0 id id).2 hi
  rw [N60] at h2
  exact h2
 ·have h1 := y6 w1 a.1 L R0
  have h2 := y6 a8 d.1 (u8 w1 a.1 L) (i89 w1 a.1 L R0)
  show L.length + 1 - (b0 (!w1) + b0 (!a8)) ≤ (u8 a8 d.1 (u8 w1 a.1 L) ++ [g]).length
  rw [List.length_append, List.length_singleton]
  omega
def A9 (TD : k4) (J5 : List (List (List j9))) (E3 : Nat) (L : List k4) (n m5 B4 : Nat) (a d g : k4) (G : Nat)
    (w1 a8 : Bool) (m b' t : Nat) (f : Bool) (H : Nat) : Option Nat :=
  cond f (some H) (cond (H6 (L.map Prod.fst) G) (some H)
    (cond (Nat.beq (H % 8) 7)
      (cond (g8 TD L n m5 B4 b' (H / 8 % 2 ^ (n + 2)) a d g w1 a8) (some (H / 2 ^ (n + 5))) none)
      (cond (Y8 TD J5 E3 m (n0 L a d g w1 a8) b' t H) (some (R10 E3 m H)) none)))
theorem X2 {TD : k4} {J5 : List (List (List j9))} {E3 : Nat} {L : List k4} {n m5 B4 : Nat} {a d g : k4}
    {G : Nat} {w1 a8 : Bool} {m b' t : Nat} {f : Bool} {H r : Nat}
    (h : A9 TD J5 E3 L n m5 B4 a d g G w1 a8 m b' t f H = some r) (hb : H6 (L.map Prod.fst) G = false) :
    f = true ∨ (∃ c x, N6 TD J5 (n0 L a d g w1 a8) b' t c x = true) ∨
      ∃ x, g8 TD L n m5 B4 b' x a d g w1 a8 = true := by
  cases f
  · cases h7 : Nat.beq (H % 8) 7
    · cases hk : Y8 TD J5 E3 m (n0 L a d g w1 a8) b' t H
      · unfold A9 at h
        rw [hb, h7, hk] at h
        cases h
      · exact Or.inr (Or.inl ⟨_, _, hk⟩)
    · cases hc : g8 TD L n m5 B4 b' (H / 8 % 2 ^ (n + 2)) a d g w1 a8
      · unfold A9 at h
        rw [hb, h7, hc] at h
        cases h
      · exact Or.inr (Or.inr ⟨_, hc⟩)
  · exact Or.inl rfl
def g4 (TD : k4) (J5 : List (List (List j9))) (E3 : Nat) (L : List k4) (n m5 B4 b' t M3 sd : Nat) (a d : k4)
    (c : Bool) (H : Nat) : Option Nat :=
  W0 (A9 TD J5 E3 L n m5 B4 a d (K1 c a d) (r8 c a.1 d.1) false false (n - 1) b' t
      (z8 n b' M3 sd (K1 c a d) false false) H) fun H1 =>
  W0 (A9 TD J5 E3 L n m5 B4 a d (K1 c a d) (r8 c a.1 d.1) true false n b' t
      (z8 n b' M3 sd (K1 c a d) true false) H1) fun H2 =>
  W0 (A9 TD J5 E3 L n m5 B4 a d (K1 c a d) (r8 c a.1 d.1) false true n b' t
      (z8 n b' M3 sd (K1 c a d) false true) H2) fun u71 =>
  A9 TD J5 E3 L n m5 B4 a d (K1 c a d) (r8 c a.1 d.1) true true (n + 1) b' t
      (z8 n b' M3 sd (K1 c a d) true true) u71
def H4 (T : Nat) (TD : k4) (J5 : List (List (List j9))) (k : List k4 × Bool) (b t : Nat) : Prop :=
  k.2 = true ∨ (∃ cc x, N6 TD J5 k.1 b t cc x = true) ∨
    ((∀ e ∈ k.1, Good e) → (k.1.map Prod.fst).Nodup → ¬ N8 J6 P3 T (k.1.map Prod.fst).toFinset b t)
theorem B8 {T : Nat} {TD : k4} {J5 : List (List (List j9))} {L : List k4} {a d g : k4} {w1 a8 : Bool}
    {b' t : Nat} {f : Bool} (k9 : TD.1 = T) (q6 : Good TD) (R0 : (L.map Prod.fst).Nodup)
    (I5 : g.1 ∉ L.map Prod.fst)
    (e : f = true ∨ (∃ c x, N6 TD J5 (n0 L a d g w1 a8) b' t c x = true) ∨
      ∃ x, g8 TD L L.length (acc L 0 0).1 (acc L 0 0).2 b' x a d g w1 a8 = true) :
    H4 T TD J5 (n0 L a d g w1 a8, f) b' t := by
  rcases e with e | e | ⟨x, e⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (fun hg k3 => m84 k9 q6 R0 I5 hg k3 e))
theorem h11 {T : Nat} {TD : k4} {J5 : List (List (List j9))} {E3 : Nat} {L : List k4} {b' t M3 sd : Nat}
  {a d : k4} {c : Bool} {H r : Nat} (k9 : TD.1 = T) (q6 : Good TD) (R0 : (L.map Prod.fst).Nodup)
  (h : g4 TD J5 E3 L L.length (acc L 0 0).1 (acc L 0 0).2 b' t M3 sd a d c H = some r) :
  ∀ k ∈ u5 L L.length b' M3 sd a d c, H4 T TD J5 k b' t := by
 intro k hk
 unfold u5 at hk
 cases hb : H6 (L.map Prod.fst) (r8 c a.1 d.1)
 ·rw [hb] at hk
  have I5 : (K1 c a d).1 ∉ L.map Prod.fst := by rw [Z5]; exact P45 hb
  unfold g4 at h
  obtain ⟨H1, h1, h⟩ := T8 h
  obtain ⟨H2, h2, h⟩ := T8 h
  obtain ⟨u71, d6, A5⟩ := T8 h
  have e1 := B8 k9 q6 R0 I5 (X2 h1 hb)
  have e2 := B8 k9 q6 R0 I5 (X2 h2 hb)
  have e8 := B8 k9 q6 R0 I5 (X2 d6 hb)
  have T0 := B8 k9 q6 R0 I5 (X2 A5 hb)
  obtain ⟨a8, -, hk⟩ := List.mem_flatMap.1 hk
  obtain ⟨w1, -, rfl⟩ := List.mem_map.1 hk
  cases a8 <;> cases w1
  ·exact e1
  ·exact e2
  ·exact e8
  ·exact T0
 ·rw [hb] at hk
  simp at hk
def R9 (TD : k4) (J5 : List (List (List j9))) (E3 : Nat) (L : List k4) (n m5 B4 b' t g5 : Nat) :
    List (k4 × k4) → Nat → Option Nat
  | [], H => some H
  | p :: a9, H =>
    W0 (g4 TD J5 E3 L n m5 B4 b' t (l5 g5 B4 p.1) (l5 g5 B4 p.2) p.1 p.2 false H) fun H1 =>
    W0 (g4 TD J5 E3 L n m5 B4 b' t (l5 g5 B4 p.1) (l5 g5 B4 p.2) p.1 p.2 true H1) fun H2 =>
    R9 TD J5 E3 L n m5 B4 b' t g5 a9 H2
theorem y36 {T : Nat} {TD : k4} {J5 : List (List (List j9))} {E3 : Nat} {L : List k4} {b' t g5 : Nat}
    (k9 : TD.1 = T) (q6 : Good TD) (R0 : (L.map Prod.fst).Nodup) :
    ∀ (a9 : List (k4 × k4)) (H r : Nat),
    R9 TD J5 E3 L L.length (acc L 0 0).1 (acc L 0 0).2 b' t g5 a9 H = some r →
    ∀ p ∈ a9, ∀ k ∈ X0 L L.length b' (l5 g5 (acc L 0 0).2 p.1) (l5 g5 (acc L 0 0).2 p.2) p.1 p.2,
      H4 T TD J5 k b' t
  | [], _, _, _, p, hp, _, _ => by simp at hp
  | p0 :: a9, H, r, h, p, hp, k, hk => by
    unfold R9 at h
    obtain ⟨H1, h1, h⟩ := T8 h
    obtain ⟨H2, h2, d6⟩ := T8 h
    rcases List.mem_cons.1 hp with rfl | hp
    · unfold X0 at hk
      rcases List.mem_append.1 hk with hk | hk
      · exact h11 k9 q6 R0 h1 k hk
      · exact h11 k9 q6 R0 h2 k hk
    · exact y36 k9 q6 R0 a9 H2 r d6 p hp k hk
def N7 (TD : k4) (J5 : List (List (List j9))) (E3 : Nat) (L : List k4) (n b t g5 m5 B4 S6 m8 H : Nat) :
    Option Nat :=
  W0 (match t with
      | 0 => some H
      | t' + 1 => y1 TD J5 E3 L n b t' S6 m8 L H) fun H1 =>
  match b with
  | 0 => some H1
  | b' + 1 => R9 TD J5 E3 L n m5 B4 b' t g5 (N4 L) H1
theorem s20 {T : Nat} {TD : k4} {J5 : List (List (List j9))} {E3 : Nat} {L : List k4} {b t g5 S6 m8 H r : Nat}
    (k9 : TD.1 = T) (q6 : Good TD) (R0 : (L.map Prod.fst).Nodup)
    (h : N7 TD J5 E3 L L.length b t g5 (acc L 0 0).1 (acc L 0 0).2 S6 m8 H = some r) :
    ∀ k ∈ d0 L L.length b t g5 (acc L 0 0).2 S6 m8, H4 T TD J5 (k.1, k.2.2.2) k.2.1 k.2.2.1 := by
  intro k hk
  unfold N7 at h
  obtain ⟨H1, h1, h2⟩ := T8 h
  unfold d0 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      unfold r4 at hc
      obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
      rcases h16 L H H1 h1 a ha c hc with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      unfold A1 at hc
      obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
      exact y36 k9 q6 R0 (N4 L) H1 r h2 p hp c hc
def R2 (T : Nat) (J5 : List (List (List j9))) (E3 : Nat) (e : j9 × Nat) : Bool :=
  e.1.1.all (fun w => Nat.ble w R5) && e.1.1.any (fun w => w != T) && N9 e.1.1 &&
    (fun L : List k4 => (N7 (mkD T) J5 E3 L L.length e.1.2.1 e.1.2.2 (mkD T).2.2.2.2 (acc L 0 0).1 (acc L 0 0).2
      (Nat.land (mkD T).2.1 (mkD T).2.2.2.2) (nl L 0) e.2).isSome) (e.1.1.map S29)
theorem W99 (T : Nat) (k9 : T < 2 ^ 64) (X : List (List (List (j9 × Nat)))) (E3 : Nat)
    (l6 : (o1 X).all (R2 T (T3 X) E3) = true) :
    ∀ e ∈ (o1 X).map Prod.fst, ¬ w8 T e.1 e.2.1 e.2.2 := by
  have q6 : Good (mkD T) := o3 k9
  suffices H : ∀ n, ∀ e ∈ (o1 X).map Prod.fst, e.2.1 + e.2.2 < n → ¬ w8 T e.1 e.2.1 e.2.2 from
    fun e he => H _ e he (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro e _ h; omega
  | succ n Z2 =>
    intro e he V3 K5
    obtain ⟨⟨⟨S, b, t⟩, hs⟩, x2, rfl⟩ := List.mem_map.1 he
    have k3 := List.all_eq_true.1 l6 _ x2
    simp only [R2, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, bne_iff_ne, ne_eq] at k3
    obtain ⟨⟨⟨hb, ⟨w, hw, P67⟩⟩, R0⟩, hk⟩ := k3
    have Y0 : ((S.map mkD).map Prod.fst).Nodup := by rw [f9]; exact s83 S R0
    have Z3 : ∀ w ∈ S, w < 2 ^ 64 := by
      intro w hw
      have := Nat.le_of_ble_eq_true (hb w hw)
      rw [K2] at this
      exact Nat.lt_of_le_of_lt this (Nat.sub_lt (Nat.two_pow_pos 64) Nat.one_pos)
    rw [e34 S Z3] at hk
    obtain ⟨E33, hk⟩ := L12 hk
    have hL : ∀ e ∈ S.map mkD, Good e := by
      intro e he
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 he
      exact o3 (Z3 w hw)
    have q19 : ∀ c b' t', (c, b', t') ∈ X7 S b t → b' + t' < b + t → w8 T c b' t' → False := by
      intro c b' t' hc E72 S4
      have t4 : (c, b', t') ∈ (g9 (S.map mkD) b t).map (fun k => (k.1.map Prod.fst, k.2)) := by
        rw [Q10, f9]; exact hc
      obtain ⟨⟨s0, l4, t''⟩, y0, S8⟩ := List.mem_map.1 t4
      simp only [Prod.mk.injEq] at S8
      obtain ⟨rfl, rfl, rfl⟩ := S8
      have d8 := h36 hL y0
      have d7 := h33 Y0 y0
      rw [← w35 (S.map mkD) (S.map mkD).length b t (mkD T).2.2.2.2 (acc (S.map mkD) 0 0).2
        (Nat.land (mkD T).2.1 (mkD T).2.2.2.2) (nl (S.map mkD) 0)] at y0
      obtain ⟨⟨L2, P96, t2, f⟩, c31, n96⟩ := List.mem_map.1 y0
      simp only [Prod.mk.injEq] at n96
      obtain ⟨rfl, rfl, rfl⟩ := n96
      rcases s20 rfl q6 Y0 hk _ c31 with hf | ⟨U86, x0, p3⟩ | hfast
      · rcases E77 (TD := mkD T) Y0 c31 hf with hc | hc | hc
        · exact f5 P3 _ _ d7 hc S4
        · exact A2 P3 _ _ rfl q6 d8 hc S4
        · exact U6 P3 _ _ rfl q6 d8 hc S4
      · refine H77 (T := T) rfl q6 d8 d7 (fun e2 y93 C86 => Z2 e2 (u12 y93) ?_) p3 S4
        rw [C86]
        simp only at V3 ⊢
        omega
      · exact hfast d8 d7 S4
    rcases j19 J6 P3 T K5 with h1 | ⟨t', S', rfl, i2, E4⟩ | ⟨b', S', rfl, i2, E4⟩
    · have : w ∈ S.toFinset := List.mem_toFinset.2 hw
      rw [h1, Finset.mem_singleton] at this
      exact P67 this
    · obtain ⟨c, hc, U5⟩ := X10 Z3 i2
      refine q19 c b t' ?_ (by omega) (by show N8 J6 P3 T c.toFinset b t'; rw [U5]; exact E4)
      unfold X7
      exact List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩)
    · obtain ⟨c, hc, U5⟩ := v36 Z3 i2
      refine q19 c b' t ?_ (by omega) (by show N8 J6 P3 T c.toFinset b' t; rw [U5]; exact E4)
      unfold X7
      exact List.mem_append_right _ (List.mem_map.2 ⟨c, hc, rfl⟩)
theorem L86 (T B : Nat) (k9 : T < 2 ^ 64) (t5 : T ≠ 0 ∧ T ≠ 2 ^ 64 - 1) (v7 : T ∉ l3)
    (X : List (List (List (j9 × Nat)))) (J5 : List (List (List j9))) (G8 : J5 = T3 X) (E3 : Nat)
    (l6 : X.all (fun B4 => B4.all (fun m5 => m5.all (R2 T J5 E3))) = true) (R6 : Nat)
    (z7 : b6 (mkD T) ((o1 X).map Prod.fst) (e6 B) R6 = true) :
    ∀ s, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x => T.testBit (PEqualNP.MetaComplexity.tableIndex x)) s →
      B + 1 ≤ s := by
  subst G8
  have L6 := H99 _ X l6
  intro s hs
  by_contra V3
  obtain ⟨P1, o, hg, A18, a7, E72⟩ := N52 T s k9 hs
  obtain ⟨L, X6, D76, J0, Y3⟩ := I23 T t5.1 P1 o hg a7
  obtain ⟨s0, k3, hle, hlast⟩ := normalize T t5 L X6 J0 Y3
  rcases hlast with ⟨_, T16⟩ | hlast
  · exact v7 T16
  have K5 := i5 T s0 l3 k3 I8 (Or.inr hlast)
  have hsum := I4 s0
  have a4 := Q77 J6 P3 T K5 (B - Y5 s0) (by omega)
  have x2 : ((l3.filter (y8 T s0)), B - Y5 s0, Y5 s0) ∈ l0 B :=
    List.mem_flatMap.2 ⟨_, J3 _ l3, List.mem_map.2 ⟨Y5 s0, List.mem_range.2 (by omega), rfl⟩⟩
  rw [← P69] at x2
  obtain ⟨⟨R, b', t'⟩, hk, S8⟩ := List.mem_map.1 x2
  simp only [Prod.mk.injEq] at S8
  obtain ⟨e1, rfl, rfl⟩ := S8
  obtain ⟨H, p3⟩ := A4 _ _ _ _ z7 _ hk
  have N1 := q12 (T := T) rfl (o3 k9) (n40 hk) (v12 hk)
    (fun e he _ => W99 T k9 X E3 L6 e he) p3
  rw [e1] at N1
  exact N1 a4
end e7
namespace x25
open z6 B9 Y2 U2 L4 e7
open PEqualNP.CircuitLowerBounds in
theorem I38 (g : C8) : (f7 g).1 = g.1 := by
 obtain ⟨o, l⟩ := g
 cases o <;> rfl
theorem a34 (g : C8) : g6 (f7 g) = g6 g := by
 unfold g6
 rw [I38]
theorem H9 (T : Nat) : ∀ (L : List C8) (C : List Nat), Y5 (X5 T C L) ≤ Y5 L
  | [], _ => Nat.le_refl _
  | g :: L, C => by
      rw [n6]
      have h1 := H9 T L C
      have h2 := H9 T L (C ++ [J2 g])
      split
      · show _ ≤ cond (g6 g) 1 0 + Y5 L
        cases g6 g <;> simp only [cond] <;> omega
      · split
        · show cond (g6 (f7 g)) 1 0 + Y5 _ ≤ cond (g6 g) 1 0 + Y5 L
          rw [a34]
          omega
        · show _ ≤ cond (g6 g) 1 0 + Y5 L
          cases g6 g <;> simp only [cond] <;> omega
open PEqualNP.CircuitLowerBounds in
theorem a38 : ∀ (P1 : List Gate) (w : List Nat) (o : Nat),
    Y5 (P2 w P1) = PEqualNP.NotBracket.notCount ⟨P1, o⟩
  | [], _, _ => rfl
  | g :: P1, w, o => by
      have Z2 := a38 P1 (T4 w g) o
      simp only [PEqualNP.NotBracket.notCount, List.filter_cons] at Z2 ⊢
      show cond (g6 (g.op, g.inputs.map fun i => w.getD i 0)) 1 0 + Y5 (P2 (T4 w g) P1) = _
      rw [Z2]
      obtain ⟨op, S7⟩ := g
      cases op <;> simp [g6] <;> omega
open PEqualNP.CircuitLowerBounds in
theorem a21 (T : Nat) (k9 : T < 2 ^ 64) (C : Circuit) (D9 : PEqualNP.MetaComplexity.FanInTwo C)
    (s8 : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = T.testBit (PEqualNP.MetaComplexity.tableIndex x)) :
    (∀ g ∈ C.gates, q9 g.op ∧ g.inputs.length ≤ 2) ∧ (B3 C.gates).getD C.output 0 = T ∧
      ∀ v ∈ B3 C.gates, v < 2 ^ 64 := by
  have V2 : ∀ g ∈ C.gates, q9 g.op := by
    intro g hg
    have := (D9 g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact this
  have V3 := (S3 0 (by decide) C.gates l3 _ V2 rfl I8).2
  refine ⟨fun g hg => ⟨V2 g hg, (D9 g hg).2⟩, ?_, V3⟩
  apply z2 _ _ (k6 _ V3 _) k9
  intro p hp
  have hw := (S3 p hp C.gates l3 (K6 p) V2 (q42 p hp) I8).1
  have he : C.eval (K6 p) = T.testBit (PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => p.testBit i)) :=
    s8 (fun i : Fin 6 => p.testBit i)
  rw [j77 p hp] at he
  rw [← he, L8]
  show _ = (C.wires (K6 p)).getD C.output false
  unfold Circuit.wires
  rw [← hw]
open PEqualNP.CircuitLowerBounds in
theorem n89 (T B z1 : Nat) (k9 : T < 2 ^ 64) (t5 : T ≠ 0 ∧ T ≠ 2 ^ 64 - 1) (v7 : T ∉ l3)
  (X : List (List (List (j9 × Nat)))) (J5 : List (List (List j9))) (G8 : J5 = T3 X) (E3 : Nat)
  (l6 : X.all (fun B4 => B4.all (fun m5 => m5.all (R2 T J5 E3))) = true) (R6 : Nat)
  (z7 : b6 (mkD T) ((o1 X).map Prod.fst) ((e6 B).filter (fun k => Nat.ble k.2.2 z1)) R6 = true)
  (C : Circuit) (D9 : PEqualNP.MetaComplexity.FanInTwo C) (W3 : C.size ≤ B)
  (hnot : PEqualNP.NotBracket.notCount C ≤ z1)
  (s8 : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = T.testBit (PEqualNP.MetaComplexity.tableIndex x)) : False := by
 subst G8
 have L6 := H99 _ X l6
 obtain ⟨hg, a7, _⟩ := a21 T k9 C D9 s8
 obtain ⟨h1, h2, d6, A5⟩ := Q7 C.gates l3
 have J0 : ∀ g ∈ P2 l3 C.gates, q9 g.1 ∧ g.2.length ≤ 2 := by
  intro g hg'
  obtain ⟨x9, I2, e1, e2⟩ := A5 g hg'
  rw [e1, e2]; exact hg x9 I2
 have Y3 : T ∈ l3 ++ L3 (P2 l3 C.gates) := by
  rw [h2]
  rw [B3, List.getD_eq_getElem?_getD] at a7
  cases h : (C.gates.foldl T4 l3)[C.output]? with
  | none => rw [h] at a7; exact absurd a7.symm t5.1
  | some v => rw [h] at a7; subst a7; exact List.mem_of_getElem? h
 have u0 : ∀ x ∈ l3, t3 l3 x := fun x hx => Or.inl hx
 have k3 := x3 T (P2 l3 C.gates) l3 l3 l3 h1 u0 J0 I8 (fun x hx => hx) (fun x hx _ => hx)
 have hle := P4 T (P2 l3 C.gates) l3
 have h8 := H9 T (P2 l3 C.gates) l3
 rw [a38 C.gates l3 C.output] at h8
 have hlast : (L3 (X5 T l3 (P2 l3 C.gates))).getLast? = some T := by
  by_cases he : X5 T l3 (P2 l3 C.gates) = []
  ·exact absurd (z3 T t5.1 t5.2 _ l3 l3 h1 u0 Y3 he) v7
  ·exact M2 T _ l3 he
 have a98 : C.size = C.gates.length := rfl
 have a40 : PEqualNP.NotBracket.notCount ⟨C.gates, C.output⟩ ≤ z1 := hnot
 generalize X5 T l3 (P2 l3 C.gates) = s0 at k3 hle h8 hlast
 have K5 := i5 T s0 l3 k3 I8 (Or.inr hlast)
 have hsum := I4 s0
 have a4 := Q77 J6 P3 T K5 (B - Y5 s0) (by omega)
 have x2 : ((l3.filter (y8 T s0)), B - Y5 s0, Y5 s0) ∈ l0 B :=
  List.mem_flatMap.2 ⟨_, J3 _ l3, List.mem_map.2 ⟨Y5 s0, List.mem_range.2 (by omega), rfl⟩⟩
 rw [← P69] at x2
 obtain ⟨⟨R, b', t'⟩, hk, S8⟩ := List.mem_map.1 x2
 simp only [Prod.mk.injEq] at S8
 obtain ⟨e1, rfl, rfl⟩ := S8
 have a24 : (R, B - Y5 s0, Y5 s0) ∈ (e6 B).filter (fun k => Nat.ble k.2.2 z1) :=
  List.mem_filter.2 ⟨hk, by show Nat.ble (Y5 s0) z1 = true; rw [Nat.ble_eq]; omega⟩
 obtain ⟨H, p3⟩ := A4 _ _ _ _ z7 _ a24
 have N1 := q12 (T := T) rfl (o3 k9) (n40 hk) (v12 hk)
  (fun e he _ => W99 T k9 X E3 L6 e he) p3
 rw [e1] at N1
 exact N1 a4
end x25
namespace U
open z6 B9 Y2 U2 L4 e7 x25
def T : Nat := 722838990306172927
def B : Nat := 11
def z1 : Nat := 2
def E3 : Nat := 9
def W : List (List (List Nat)) := [[[0x33555555ff, 0x33000055ff0000, 0x33003355ff55ff, 0x3300335fff5fff, 0xa080a080a000a000, 0xa0a0a080a0a0a000, 0xa0a0a0a0a000a000, 0xa0a0a0a0a0a0a0a0], [0xaa00aa00aa00aa00, 0xaa88aa8800000000, 0xaa88aa88aa00aa00, 0xaaaaaa00aaaaaa00, 0xaaaaaa88aaaaaa00, 0xaaaaaaaa00000000, 0xaaaaaaaaa0a0a0a0, 0xaaaaaaaaaa00aa00], [0xaaaaaaaaaaaaaaaa, 0xaabbaabbffffffff, 0xcccccccc00000000, 0xcccccccc80808080, 0xcccccccc88008800, 0xcccccccc88888888, 0xccccccccc0c0c0c0, 0xcccccccccc00cc00], [0xcccccccccccccccc, 0xe0e0e0e0a0a0a0a0, 0xeecceeccaa00aa00, 0xeeeeeeeeaaaaaaaa, 0xf0c0f0c0a000a000, 0xf0c0f0c0f000f000, 0xf0f0f0c0f0f0f000, 0xf0f0f0f0a0a0a0a0], [0xf0f0f0f0f0f0f0f0, 0xf0f3f0f3f5fff5ff, 0xfafafafa00000000, 0xfafafafaf0f0f0f0, 0xfafafafafafafafa, 0xff000000ff000000, 0xff00ff0000000000, 0xff00ff00aa00aa00], [0xff00ff00ff00ff00, 0xffa0ffa0ffa0ffa0, 0xffaaffaaaaaaaaaa, 0xffaaffaaff00ff00, 0xffaaffaaffaaffaa, 0xffcc0000ff000000, 0xffccffcc00000000, 0xffccffcca000a000], [0xffccffccaa00aa00, 0xffccffccaa88aa88, 0xffccffccff00ff00, 0xffccffccffccffcc, 0xffecffecffa0ffa0, 0xffeeffeeaaaaaaaa, 0xffeeffeeffaaffaa, 0xffff000000000000], [0xffff0000ffff0000, 0xffffaa88ffffaa00, 0xffffccccffff0000, 0xffffff00ffffff00, 0xffffffcc00000000, 0xffffffccaaaaaa00, 0xffffffccffffaa00, 0xffffffccffffff00]],
 [[0xffffffeeaaaaaaaa, 0xffffffff00000000, 0xffffffffa0a0a0a0, 0xffffffffaa00aa00, 0xffffffffaaaaaa00, 0xffffffffaaaaaaaa, 0xfffffffff0f0f0f0, 0xffffffffff00ff00]]]
def K0 : Nat := 7
def w72 := m7 W K0 8 0x14e29c93c321806c29c53b6db6db6dc270a09100e4cc0159700f14e53b0e63b6db6db709c32201c954021f604cdb864bc8072450046c3864403831450034db6e13f64403922801ed392760e29c63b6db6db6dc170a0c0e0e4cc011d8e18e18e18e18e18e00d0a423863c23a43a4386386386386386db6db6db6e0b852a0c100e4ee02618f1450e31db6db6db6e0bb52608072660081
def v44 := m7 W K0 8 0x538a724f0c8603b0a714edb6db6db705c282434393300565383714e5398e53b6db6db705c321a1c95402276db82fd90d0e48a007b4e29c1789392714e49c9394724edb6db6db705c3350343933006353a4f1853a4e93b6db6db6e17281a1c95402169c29c29c29c29c49c29c49c49c29c29c29c36db6db6db705c2c506080727700f6a70a70a70a70a70a70a70a712712704612712703e3070a70a70a70160a70a78e06386386db6db6db6e14170a0c100e4ee03074e49e1829db6db6db6e0b8504c8072660081
def K22 := m7 W K0 8 0x29c53927864302d9b6db6db6e2b850488072660096ae09e61cc76db6db6e2b86440392a803aec299b70c98100e48a008db70c88070428a0069b6dc57ec8807245003d9391391389389381271271271271272271271271271271272271271272276db6db6db6e0b8506080d0e4ee02af4e29c538a714e10c29c5392707e24e49c938330a714e29c538a714e49c538f0938c718e31c5392724e29c05893b6db6db6dc170a0c0d0e4ec03890c860a718e29db6db6db6e0bb5060687266008d
def h30 := m7 W K0 8 0x2190c0f684f09c0a714e29e138c714e31db6db6db6e3c170cc80726600dea70ee29ca761ca731db6db6db82e19100e4aa0127b6dc17ec8807245003d864303789392784e51ca3b6db6db6dc176cd4100e4cc015f470d60ce51db6db6db76b94100e4aa00f1b6dbb64b8807245003ddb6ddae50243922801ed3853853853853853853893893ab049c49c2f849c29c29c36db6db6db7160b850608072770123
def M62 := m7 W K0 8 0x29d8f29d270de49c4d8498a729ca729ca710629d2751d47a1ca751d276db6db6dc2e504039328097d40d6025c58db6db864b94100e4ac00e5b6db85ca0507245003d8f24e22c93a4e21d83b6db6db6e192e201c954025b6db7ec97100e48a007bb6db864b8507245003ddb6dc325c402122801ed38674614f1943d0edb6db6db85ca0487255008f
def Y28 := m7 W K0 8 0x4585d98761e8761c718761d876db6db6e0b86428392a80586db705fb2141c91400f6c166342c0db6dc170d19100e4ac00dbb6dc17ed0807245003d870ab18ec3b0e6398edb6db6dc170c88042550094db6e0bf64402122801ed38a714e29c51a5827c29c539270fe14e49c398938a714e0cc29c538a714f29c5392724e29ca394714e51f4394724edb6db6db705c335040393b00e8538a714e49c93814e49e190c0f614e29c5382f0a724e29db6db6db6e0b85ca08072660113
def l52 := m7 W K0 8 0x14e1dc5394ec394e63b6db6db705d32201c954024e9ca729ca71261ae1a618629c2d8a707629ca729d8717e29c0d8a731cc716e31c579b6db6db82e19100e4ca02b360341c6db6e0bf70c88072560061cf08f04f0370cb0bb00f0c70b30ab36db6db705fb2201c954030b6db7ef19100e48a007bb6dc17ec8607245003ddb6e0bf64402922801eedb6e0b864b48072560047
def r27 := m7 W K0 8 0x5803b8d1b6db82e9928201c9580196c136ac1ee24e49c93824e49c7989392724e3bc49c9392728e51c93b6db6db6dc170c94100e4cc026b280759b6db82fd928201c958017e9c3583b8a729d8729cc76db6db6e0bb6440392a804fcb87585236db705c325028392b00346db705fa8141c91400f64e38c49c938df12724e49d8392724e49ca394724edb6db6db705c3224403933007fedb6e0bf64488072560047
def J43 := m7 W K0 8 0xdb6dc17ec8c100e4ac008f4e29c538a722e14e44c29c9390f1272161f61ce1b614e29c2f85383f0a714e29c538a724e29c0f8938c718e31c5394724edb6db6db705c282440393b00f1538a744f0c86044e89eb0538c76db6db6db70a1312201c99803069c53907430818798538a714e31db6db6db6e0bb504880726600c6939070ff4306f89392724e49ca3b6db6db6dc174a09100e4cc018f308389840c3fc2c32071b6db705c32504880726700a1ee6db6e0bf50488072560050ee6db6e0bb64488072560050
def o41 := m7 W K0 8 0x14e14e14e14e14e14e20c8278278278278270a70a70a70a70a70c70c70c70c70c76db6db6db6e0bb70a0c100e4ee02d94e29c538a714e4bc44d09e13c270e614e29c538430a714e29c538a784e29c638c718e31c01853c2718edb6db6db705da83040393b00d35385380a70a783209e09e09d5814e14e14e14e18e14edb6db6db6dc170a1298201c9dc04562725e2276089c89c89c89c89c89da844e4ad06123113913913913913913913913913913923913b6db6db6db705c283048807277019e9424e6db6dc176a0c12201c99c019a62501270b0582c1619038db6db82e1928304039338053edb6e0bb646080725600479391f12724e49c9392724e49c93b0724e49c9394724e49db6db6db6e0b864608072660114
def r51 := m7 W K0 8 0xe1920200c51400bb6db84fd9202048a007b51ca98a78a189f89d89ba9393311b527a4f49c53a9386304b047527a4e0adc1e93d2704ea8f51ea3807547a4f51db6db6db6e0b8506080728601c9a70a7014e14e14e24e24e24e24e14e14e14e18e24edb6db6db6dc170dd418201c9dc043a9c29c29c29c05385389389394b093c188607f053853853947053853853863863ab029db6db6db6db8f05c283040393b80bfd38a724e49e190c0f614e29c53b6db6db6dc170a0b900e4cc01854e49e1829c538a714e31db6db6db6e0b8506078726600ada70a7014e14e14ecc0a722722722e22722722756053853853853863853b6db6db6db705c284c608072770150
def E56 := m7 W K0 8 0x63863863863863863863863923c290a17b123863863a43a43a4380c70c72d60c70c70c70c70c72470c76db6db6db6e0b850809100e4ee03658397714728e51ca3b0728e51d83b0760ec1c14728e59c51ca39470e1476db6db6db82e1920201c998050eb61c6db6e0bf6480807256005ac72272272272272270c7227227227227227227044e18e18e031d21d21f48db6db6db6dc170a10181a1c9dc055b3833833833833833833833833833ab019c19c0338938938f049c49cb58c1c19c31c31f4818e18e031c19db6db6db6db8505c284060813b80dde70ce19c93c321859c19c638c70cedb6db6db709c2840488133006658c56c5394e5398ec398e53b6db6db709c32404095402a7657cdb864bd0102450046
def V67 := m7 W K0 8 0x66c64c53b0e6398edb6db6dc570c9220255008bd99736e19304880914011b86491002145002edb6e2bf64910122801ee386386386386398b063863987063d23863d23863d23863f03863d2386392397f123923c23f03863923d23863d23863a43973423b03a43863a43f03f0388472470c72de0c7a470c7a470c7a470c707431e91c91e91c31e91db6db6db6db82e142030403943819463863863863863863c2908f08e18e90e90e90e031c31c31c31c31c31f1818f08e18edb6db6db6dc176a1018201c9dc05d69c29c29c29c29c29c49c49cc1849cc1c29c29c29c05829c31db6db6db6db8d05c283040393b8097d392760e29db6db6db6e0b850588072660083
def O47 := m7 W K0 8 0x44e44e18e44e18e6ec18e44f50e44e6dc44f50e44f50e44f50e18fc0e44e44e44e44e44e18e44e44e6cc44e44e44f50e44e44f50e44f50e44e44e18e69c44e18e18e18e18fc0e88fc0fc0e089c89db6db6db6db82e142440608143816c63863863863863863c2910e18f10e18e18e18e88e88e1b6db6db6db82ed4244060813b808c6391391386391391391391391391391391386386380c70c70c78e113a23a2386db6db6db6e0b85089018204ee02c513863913913913913913863913c29061af1139138638639a3063a23a2380c76db6db6db6e0b85091012204ee02c12735624e49c9392724ec1d8394728e67cc1d83b070db6db6db705c3248808133008164c1b6db82fd924404095801573833833833833c7019c19c053853ad051c51c51cd1851db6db6db6db8b05c284880c13b808fe70ce19c5394786450cf9b6db6db6e2b8509101226600ab
def R52 := m7 W K0 8 0x2190c3b624e49c9392724e51e2394728e49db6db6db6e1b866a101026600e693a4e939d724e74ca3a8e93b673cdb6db70c1420204aa0167b3966dc32608081228023671cdb70c14201448a008dc3961c38e6db70c14202008558019f86480802145002ee1420140851400bb386724f0c18e19db6db6db6e1b85080c0f2660096
def L78 := m7 W K0 8 0x63b03c2830e30e061d81c31c31c063863b038c38c3c71b6db6db6db82e14203034413b808c67067067067067067067067067067067067560338338338938938f019c49c49cfba0c0670c70c78e03386386380c70676db6db6db6e1c170a1018204ee03cd9c3386724f0c861e706718e31c33b6db6db6dc370a1012204cc01999c338670ce19cf78338670cf49c338670ce19c339273d624e49e139df06724e19c338c738684e31c6386718f61c33d2784e49db6db6db6e1b85080c1027601f1cf0c84e31c638676db6db6db86ed4203040998025b38670ce49e190c3ce0ce31c638676db6db6db86e142028409980333ae3c629ca729cc761cc729db6db6db86e1920204aa0153b6dc37ec9010245003d
def Y31 := m7 W K0 8 0xf19b6db82fd9202020958014b38670cec1e83872893819c338c718e31c33b076db6db6db82e1420344099803d21485109891c91c91c91ca1e21ca1ca1c1439239239239df12392392397091c91c91db6db6db6db82e19a84040413b80bbc1e91d23a0f20b28750e143a4748e91d7123a07450ed923a4748edb6db6db6e172840404133009670eb9b6db70c97202020958016631b6db70b9420122095801438983875c59181a0336db860b9420204ac010bc3960c061c2e50808021560059
def Z71 := m7 W K0 8 0xc72272272272272270c72272272272272270c70c72270c70c7d2223a2386db6db6db6e0b8508d018204ee02a74e14e14f14e14e36053c53853c53853853853c53853863a23853853853c53c13c17c17eb029e09c29c29d1b829c29c29e29c29e29c29e29c29c29c29c31c31c29c29c31cac270063a2382b053853b6db6db6db705c2c5080c1028702d9a70a70a736053853853853853c13c13c7029c29c29c29c29d19831c31c31c223b6db6db6db705c2c50809102770168ce19c338670ce0338670ce19e1386784f09d70a3c3183b6db6db6dc170c9620204cc021f8e18e18e18e18e8ac18e18e18e18e18e18e18e18ec0e89d08f08f08e85c18f08e18e18e30e7fc30e30e30e96168061f81c31f81e11e41f81c31cfdb843e60c7e070c7a0fa0f66863f03863f03863f03c23f03f03af031f81db6db6db6db82e142030404143819563c2908e30e30e30e061c31e41c31c31cf7831c31c31e11e11d3818edb6db6db6dc176a101820209dc05171c31e81e14a1111831c61c61c61c0c3863b038638639f70638638638f031c31c31d81d81d0d831db6db6db6db82e14202440413b80d1c1e43e28e51cc3b0730e51ca39473ce28e51ca39e14728e51db6db6db6e0b86480808266011f
def F23 := m7 W K0 8 0x51d2d98398730e183b0760e0ec51ca398728e51ca3b6db6db6dc170c90101a4cc0205b9b6db82fd9202034958013e8e28e94c50e50e28e30e30e061ca1d41d41c19851c51c51c51ca1ca1e3828e28e28edb6db6db6dc170cd42020349dc05e28ea1e2861d43d07a0e0bc51ca394728ea1d43828e51ca3b6db6db6db85ca10101a4cc022b9c19c19c19d25849c49c61c31db6db6db6db8b05c284060693b80676724e61c63b6db6db6dc170a0f981a4cc0105274271271274271872476db6db6db6e2b85080c101a4ee01714e14e14e14e14e14e14f04f04f1c0a70a70a70a70a71e063853863863c7031c31c223b6db6db6db705c2b5080c10277017d
def x50 := m7 W K0 8 0x638c73c24e49c12718e49c638c7031c639276db6db6db82e18a8404099803a64e49c6392724e49e290c4e624e49c93ba0c718e49db6db6db6e2b85ca10102660102a78645139a23c47029c538a718f11c638a76db6db6db8f15c334040998039bae4de29ca761cc729db6db6db8ae1920204aa012bb6dc57ec9010245003d91c91c61c91c61d33861c91c91c91c91c91c61c91c91d31891c91c91d2b891c91c91c61d2792380c38c38c38c39ff123a4397304b0471239239238d848e360c3a4312387848e8fc48ea61238d848e3636db6db6db705c28406080d28702e489224187187030e30e90e90e10c30e30e30e30e30e90e30e1636db6db6db705da8406080d277013091c61c91e248512f861c61c0c3a43a4383f0c39239238c3923923923923923b6db6db6db705c28404880d2770160
def Z67 := m7 W K0 8 0xda9b36e19303a40914011b86474802145002edb6e2bf64748122801ed1e50e61d87a1d8761db6db6db8ae1920144aa012db5166dc3260805122802370c900a0428a005db6dc57ec900a245003d93893893863863a7f063863a7b093893893893a77093893893893b5049c31c31c063863893b6db6db6db7160b866a10102770190
def F14 := m7 W K0 8 0x36db8afd9201848a007b5b836db715c325a80812b002b6db6e182d404091400f6af2a714ec398e53b6db6db715c323e4095402336aacdb864c0f902450046dc323e4010a28018edb715fb23e4091400f69f29714e53b0ec394edb6db6dc570c8e902550096
def g13 := m7 W K0 8 0x2db36dbd70c90102450046e1920200051400bad32cb2a72c32972bf28719304f36db6db715fb2404095402e359e6dbf7ac90102450046fd920200051400bb6b1cdbf64c10102450046c07ec90100428a006fb6dc57ec8f10245003d
def V24 := m7 W K0 8 0x2fb2f728b36db864c1010042ac00cbf32404010a280176e191c200851400c6c735366a2c65c14cbbcd85d66b9c1c32404010aa8051e4808020228a005dc01c32424010a2801d4c0e1920220851400e6df01c346db6e2bf70c90102560066
def b90 := m7 W K0 8 0x3a6480802145002ea729ca762e6165c65ae57629ca756629ca761ca754631cc731d8752631ccf8a70b66db6db6e2b86480813280ace2655e1c346db0f3715c326080812b003c6db715f32404091400f6ab061b8ae192020085580142cb2b730729f3031628f1a28f19b05736daff2f336db864c101025500dadafb36f99304040914011b6bdcdb864c0e102450046
def q57 := m7 W K0 8 0xe999d85236db715c325080512b0034edb715fa8402891400f73332b12724e49c93b2712724e49d8398724e61c93b6db6db6dc570c9012204cc0203919b65e6db864c1012204ac00b98f800e1920244010ab00256db6e2bf64809102560047c8c9bc5394ec398e53b6db6db715d324040954025b6c7cdba64c10102450046
def N98 := m7 W K0 8 0x1181378d1b6db8ae99284040958019e18d5c76cd3c49c93927049c93b4b12724e49c9392767e28e49ca39276db6db6db8ae1928404099804f2634702c3a66da99b6e19305080812b003df1a1870e3830e1928404010ab00324606766db6e2bf64a1010256005fa768e4de29ca761cc729db6db6db8aed920204aa013fb6866ddb2608081228023603b64808021450037
def T62 := m7 W K0 8 0x1bd9b5893b5f4319389398724e49db6db6db6e2ba508091026600c98c6db6dd284e809102560050dccdacd9cd8c1c6be16191b6db715c32508091026700a89875cdb79b6dc3050809102560064e1cb001c28404880215600509bcdb6dc57ea1012204ac00a7d736db6e19274048812b00294de6db6e2bb64809102560053
def c95 := m7 W K0 8 0xe6ce4c49c9392724e49c9398724e49c93b0730e49cc39276db6db6db8ae19203040998045b6e5cdb70c98203040958014386480c10042ac006bb6db8afd9203040958011f38670ce19dc5833b870670ce19dc18338670ce19c93b7f1276ee6b666e6360ce49c338c718e31c338c73460ce17c31c93b6db6db6dc570a1012204ec03c39c338676f6863670863731db0c718e31c33b6db6db6db8509d012204cc01d19c338676d68636334b0c70cedb6db6db715da840488133005d670ce49e190c56618e19db6db6db6e2b8507c91026600ab
def X30 := m7 W K0 8 0x670ce19c93c3218eac19c638c70cedb6db6db705c283e4881330066538a714e29c53bb70a718eebc29c538a775614e29c538c718e0c38c714edb6db6db7160b86480813300a258383838231b6eccdc170c9820204ac00f58620b864808021560041e9c1b6db8b05fb24040958015b1dd38a729ca731d8731ca76db6db6e0b8647c812a8053edb705fb23e4091400f68e28e44e44ec1139139138a3913913913913c490639f0a39138a3913913b6db6db6db715c2840609102770156
def i21 := m7 W K0 8 0x19c3386724e49e190c4e618e19db6db6db6e2b85080b9026600c1ce0ce0ce0ce0ce0ce0ce0cef3c0ce90e90e9c8322470e4870c70c7018e0cedb6db6db6dc582ed42030409dc056b3833833833833833833893893ab049c49dc1861c31c31c063833b6db6db6db7160b8507cc10277013ace19c338670cef3c19c338670ce19c338670ce49ddf89392784f61c339270ce19c63a4b42718e31c338c7b0e19e93c2724edb6db6db705c283e60813b00f2e78642718e31c33b6db6db6dc176a0f98204cc012d9c19c19c19c19c19c19c19c19d5824e24ef1c30e18e18e031c19db6db6db6db8b05c284054813b809d670ce19c93c32189cc31c33b6db6db6dc570a1012204cc016d9c19c19c19c19c19c19c19c19c19c19c19ddf819c19c49e0c831dd831c31c063833b6db6db6db7160b850809102770175
def F19 := m7 W K0 8 0x338cf13b0e33b0edb6db6dc170c900a2550086ce19c338678e471fb8338670ce59c3392724e19c9386724e4bc3392724e51c339470cf11f1819c9394724e1ccdb6db6db705db35080813b00dee74bc6719df986719d270bd2719d2719d4751df786749d4749c379b6db6db76b9420204ca02459c6719c6729e30d0359b6db6db76c9720204aa01319c3838db6dbb5ca1010124ac00c19c3c0670f019c19c19c3c0677ce0677c60670677b60670670f019deb94c7a60670670670670670670670f049de586c5e033893bc33a338f0938938c3a83033893833863a4f24700c70c70c70670c734e0670c60c71276db6db6db6e2c170a10182050e06319c19c033833833833d3019c19c19c780ce0ce0cf06418e2d04f04f04e3c0670c70c70c70670c70676db6db6db6e0b8509d018204ee03519c19e980ce0ce019c19c19c49c49def849e21e21d3b831c31c063833b6db6db6db71e2b85080c102770149
def h28 := m7 W K0 8 0xc718e31ca38c728f148a41b0c790f21dd0638c7031e43b6db6db6db86ab9420204cc021f05c75d43c131a18f43b6db6db6e1ab24040954025f6db7ed59202048a007bb6db86ac8e90245003da3bef450c3987082d41e8388314728e7851c39149c28e51ca3b6db6db6db85ca1010124cc02479c338670ce19c33c723901c19c33c678ce0338670ce29c578a714e19c3386714e2bc338c78e0a74ee84e19c3386788f8c84e29c3f9b6db6db6e3c170cd0102760201ce338ce339ce33c030ce5394e338ce3394f5394e9cc538ce338cec3bff14e5387b36db6db705c324040994055b38ce53c4e9bd19181dcdb6db6dc17ec9010255009a
def l18 := m7 W K0 8 0x338ce338ce339d30cf0ecdb6db6db85ca100a255009edb6dc2e50282122801ee786619c6759c6719c6719ca785e49d2719c6719e15a1394783649d27c1c499b6db6db70c9720204ca028d4e53c64641708f36db6db6fd92e4040954021f38ce338cf1904c21cdb6db6db864b8e902550092c822c3875c21cdb6db864b9010144ac00f79c6719ca719d47a119b6db6db70c9720144aa0129b6db864b8504245003d
def r59 := m7 W K0 8 0x137a2b9b6db82fd9203640958017f1e2b8a729ca731d8731ca76db6db6e0b86464812a8053edb705fb2324091400f79c738e71cf13d3c8961ce39cb3c0b0e72cefec59c57ca794f29c73ca795f29c97a832574678ce39e63e7233a174c7d0e29cdb6db6db705c335080814300f3e71ce19c738671ce19c339672ce0338e70ce59c338678e472038338a715e29c578670ce29c5386724e49d3d853a530670ce31c5386724e29c938a336db6db6dc170b9420204ec0465ced79ceb3bf72cf11d0dc73b4ed395ed3b4e97aceb3c1f40f2ce84ce3f0e27cdb6db6db85ca10102750149ce19d34338670ce19df98338670ce03392724e5a19c938678644343f15033a0f09b36db6db6db864b9420204cc02cf2e1c8c1c2c6db6dc2e508080a2560071
def D79 := m7 W K0 8 0x28f47b30ec3d0ec3b0edb6db6dc370c900a2550096db6e1bf64805122801ee719e2789d8761db6db6db82e5920144aa010d08d1bcc3b0f43b0f43b6db6db705c321410954025f6db82fd90a0848a007b4714714714778e1471471471471471474474478ce307892448c6147147147447660e1b6db6db6db82e14203648813b80bd670ce19c93c321916c19c638c70cedb6db6db705c2832488133006661e2f98398730e9cc61cc398730ec1cc3b0760f16c61cc3b0730ec1db6db6db6e0b86480d902660137
def d51 := m7 W K0 8 0x6719c6719e1786793619ca729c67a9c6729d5198719c6719d8790661ca715e6db6db6e0b86474813280a26719d4ba3230559b6db6db82fd91d204aa010d9c338673c0ce19c338670cf09e13ae42718f0c26050edb6db6db705c3664808133008542b48f30760ec1d49983d0760e1c16060ec1d838bf30760e79cc1e83d076c60ec1d83b0715e6db6db6db82e1920202899806168701763c61566db6e0bf648080a256007ace338ce33c270cf21c33b0ec38ce338cf13c8330f1fcc38cf1dc33b0ec3c7336db6db705c324028994051b38ce33c4f13c7b46f36db6db705fb24028954025338ce33b0e33b0edb6db6dc170c8e8a2550086
def Y59 := m7 W K0 8 0xdb6e03f64808122801ee719e275868c8c18e6db6db6e0bf6478812a804857e032d2cc31cdb6dc17ec9010184ac00f5b6dc47ec9010245003dce3394f13cab464a736db6db705fb24030954024b6db88fd9201848a007bb6dc17ec8605245003dce19c3380ce19e138670ceaed0c0ce19c619b6db6db6e0b864b501026600e8
def m94 := m7 W K0 8 0xa714e49e1392714ecad148a0e345f0a76db6db6db82fd9202440998036b38ce338ce738cf00c3394e538ce338ce53d4e53b2714e338ce33b0f34c5394e37cdb6db6dc174c90102650156a714f09c538a79a614f09c53b0714ec1d838a76db6db6db82e1920242899803cb38cf13b0e33b0edb6db6dc174c900a2550086e739ce739e1ba65a63a518af2bea7a9ea7a9e4f9dd98d92f8e739e4ba49a458d78bd86d9b6db6db82e1920204ea02d79c338673c0ce19c338670ce0338a714eb819c33c275c60cf0c326a0670cf0c1ae6db6db6db82fdc324040998057f38cf30c338cf0cc5394e3394f2ec33c4f26cebcb5c96c33cb74af0cf23d21c6ac5dc34cdb6db6dc17ec9010265016ace53a4f192fd1833cdb6db6dbf78c90102550090
def l25 := m7 W K0 8 0x3386787e0ce19e7d8338670ce0338679ee0cf09c33c279e60ce19cc93acdb6db6db705c325080513300a1e719c6789e778679ce6db6db6e0bf5080512a804a6719c6789d8719d876db6db6e0bb6480512a804874d3bc291b6db86e1928402895801a76db86fd4201448a007b0ed39c291b6db82e1928141095801af6db82fd40a0848a007b4e29c538a734e29e6f85392724e29c538a724f49c539a734f36c29cd3927a4e29cd392766e24e29c538a760f35c49c938e71878c614e69db6db6db6e0b864809102760215
def B33 := m7 W K0 8 0xce19cf0338670ce19c3380ce19e0183386784e19e13b5f430c945c19cc83fcdb6db6db705d325080813300a8d38a714e29e8b8538a77fe60e29c53b0760edb6db6db705c284048513300746719d8719c6761db6db6db82e9420144aa010d9c338670ce3c88ebc0cf43c19c339670ce59cb380ce59cb3d0b0672ce49c938670ce19c9392f0ce4bc9392f24ed6c51c338670cf41d3fc19d19893a2314724e3ecdb6db6db705c325080813b0131670ce19e34338670ce21386784e19e13b4f4321940d3ec19d0f87b9b6db6db6e0bf64a10102660133ce339ce338cefcc33c030ce5394e3394e3394e5794ed2c638ce638cec3cf718e538f336db6db705db24040994058a21a8185119f8070c83bc4c0e070582c6db6dc170c9420202899c03433b01d61c6db6e0bf508080a256006a
def C18 := m7 W K0 8 0x1ce39c738e7a761cf4cc39c3786fa4f49e93d2734f4bc69e95a89a71a67873d2734ef0ce3c98c69cd3a372271b317f11b46b1a76db6db6db82e14202440a1807cf38e70ce19c738670ce19c338670ce19c53aa714e29e392c019c53aa754f7819c9386714e29c5386718f4dc19d1386722e18e29db6db6db6dc284c8091027601f6c718f11cc38c78a4900c718f11db6db6db6dc2a508091026600c4ce19c738670ce39c338670ce19c3386714f49c29c53c7291a858339270ce19dc38638a718e29c338c70ce44c31c53b6db6db6dc176a1012204ec039f4e29c538a734e29e9385392724e29c538a724e29e8fa5936c29c93d2714e49dbf8938a714e29d8392724e43c61c539a76db6db6db82e942024409d8076e9c29c29cd814e14f49c14e14e14e14e6c0a70a7a460a70a782782756053c13853853d1f0538538538f209c29dbb829e143128d829cc421615029db6db6db6db82e19284048813b811dd38a724e29c53c031276d68a1070a76db6db6db82fd420244099803469c538a714f09c538a780614e49c53b634508186829db6db6db6e0bb64809102660106
def g55 := m7 W K0 8 0x24e24e24e24e64e24f56c24e44e44e24e24e24e44e24e64ec093993893993893993893993893993893993893993993b3449cc9c49eaba4ca96127327227a2712732722774622712712712760722722726612732712732730759049cc9db6db6db6db82e14203048814381a5c9c49c49d812712712712712712712712766093893893d530939138938a84bc24e24e1a093b6db6db6db705da84060910277018fa70a70a736053853b3029c29c29c29c053853d53053853c13c13ab029e09c29c29c29c29c29c29c7814e14e3c0a70a71e0538538f029c29ca40a7850c4a9e0a731095829c29db6db6db6db82e19284060813b814ad38a714e29e138a714e29c538a714e29c539922849c29c53b6db6db6dc176c9018204cc02354e29c538a760e29c53b0714edb6db6db705c2840605133005d538a714e29cd38a7a8e14e49c938a714e29c93d2714e69c539a714e69c539a714e69c539a714e69c539a724ee7c49c538a714ec1ea189392724614e69c539a76db6db6db82e192030409d809569c5392784e29c538a714e29c538a714ee4d148a11f0a714edb6db6db705fb240608133008dd38a784e29c538a714e29c538a714ec1c53b0714e29db6db6db6e0b86480c0a2660107
def G45 := m7 W K0 8 0xce1ce0ce1ce0ce1ce0ce1ce0ce0ce0ce1ce1ce019c19c19e49c19e49c19e49c19e49c19c19c19c29e1c0a78a70a78a70a78a70a78a70a78a70670a70670670c70a78a70c751429e29c29e29c29c19c31c19c9f829c29db6db6db6db82edc2840608143818cf38e71ce39c37d27a4f49c3786f1cf56d4cd29e53ca77f61cf29e93bdb2674a7aee94e8ac6ec62c4ed29e53b6db6db6dc176a10182050c036d124838c38c38c38187187a07907187187187187a07a079079076db6db6db6e0bb5080c10164ee02699c19c19c19c19c39c39c033873833873833833833833833833833d13833873833853c3814e14e14f14e0ce14f14f14ebc0670e70a70670670c70a70a70a70670a78a70670e70c706726e0a70a76db6db6db6e0b850950182050e05a19c1bc19c1bc19c19c19c1bc19c1bc19c19c19c1bc19c19c1bc1bc033833833833833837893897897d6b033893897893893893897833893833833837863c1b59d58c0ce24e24e24e18e0ce24e0ce61c24e24edb6db6db6dc682e14203040a1c0bdf38670ce19c338e70ce19c338670ce19c3386714e69c538a714f49c339270ce19c938a714e29c339270ce60c49c53b6db6db6dc170a1016204ec039b87487307607187187187187187187187487487016187307187187187187187187187487487560c3983b6db6db6db705c28406080e27701b1ce19c338670ce1bc338670ce1bc338670ce19c33927a4e49c93927a4e19c938670ce49c9392784e19c9386701624e49db6db6db6e0b85080c0e27601d8
def u16 := m7 W K0 8 0x19c39c39c033833833873833833873833873833833833833833c938338d38338338338538d38538538538d38538d38538d3833853833833893853853863ac814e34e14e0ce24e0ce54c14e14edb6db6db6dc170dd4203040a1c0b1f387383387383383383387387380670e70670670e706706f06f568338338338338338338338738538d38d3d970338538d3853853853c389640b033853833833873863c3964d63c0cef8c18e14e14e14e0ce18e0ce53c14e14edb6db6db6dc782e14203040a1c0cb338670ce19c738671ce19c338670ce19c338670ce29cd38a734e29c53c725901c19c538670cef7c49c538a714e19c9386729614e29db6db6db6e0b85080b902760202c3983c4830e30e061c61c61c61c61c61d21d21ca3861cc1c61c61e9830e30e30e30e30e30e90e90eac1873076db6db6db6e0b85080c101e4ee038f9c338670ce19c738670ce19c338670ce19c338a734e29c538a78e06714e19c339c30c714e29c5386718e19ec58538a76db6db6db82e1420303c9d8075e9c93c30538a714edb6db6db705c28303c3133004be70670670e70e700ce1ce0ce0ce1ce1ceec0670e706706706706706706706706f0670e70670a72a72a7a760a70a70a72a70670a72a72a75e033873853833833913853853853833863d83033873913833943053853b6db6db6db705c284c80c10287030bc70c70c70c70c70c70c70c70c7447447560c38c3d370638c38c3863863863a23b6db6db6db705c2a5080c102770168
def O94 := m7 W K0 1 0x14becfacdac3abfabdab9ab7a97d2fa5f4be97da7abea7eb4f69ed3c535a7b4f4bdf5935ad3da747645e37e31e2aeb4f69db6db6db6e0b85080c1029601e1
def X : List (List (List (j9 × Nat))) := [[w72, v44, K22, h30, M62, Y28, l52, r27, J43, o41, r51, E56, V67, O47, R52, L78],
 [Y31, Z71, F23, x50, Z67, F14, g13, V24, b90, q57, N98, T62, c95, X30, i21, F19],
 [h28, l18, r59, D79, d51, Y59, m94, l25, B33, C18, g55, G45, u16, O94]]
def J5 : List (List (List j9)) := T3 X
def P : j9 × Nat → Bool := R2 T J5 E3
set_option maxHeartbeats 0 in
theorem U86 : w72.all P ∧ v44.all P ∧ K22.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem m5 : h30.all P ∧ M62.all P ∧ Y28.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem B4 : l52.all P ∧ r27.all P ∧ J43.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem B7 : o41.all P ∧ r51.all P ∧ E56.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem f26 : V67.all P ∧ O47.all P ∧ R52.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem u49 : L78.all P ∧ Y31.all P ∧ Z71.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem Z55 : F23.all P ∧ x50.all P ∧ Z67.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem Q28 : F14.all P ∧ g13.all P ∧ V24.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem l14 : b90.all P ∧ q57.all P ∧ N98.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem i71 : T62.all P ∧ c95.all P ∧ X30.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem l78 : i21.all P ∧ F19.all P ∧ h28.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem e67 : l18.all P ∧ r59.all P ∧ D79.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem O64 : d51.all P ∧ Y59.all P ∧ m94.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem E44 : l25.all P ∧ B33.all P ∧ C18.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem Q33 : g55.all P ∧ G45.all P ∧ u16.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem I59 : O94.all P := by decide +kernel
theorem l6 : X.all (fun B4 => B4.all (fun m5 => m5.all P)) = true := by
 simp only [X, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, U86, m5, B4, B7, f26, u49, Z55, Q28, l14, i71, l78, e67, O64, E44, Q33, I59]
def R6 : Nat := 0x168cd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem z7 : b6 (mkD T) ((o1 X).map Prod.fst) ((e6 B).filter (fun k => Nat.ble k.2.2 z1)) R6 = true := by decide +kernel
theorem r23 (C : PEqualNP.CircuitLowerBounds.Circuit) (D9 : PEqualNP.MetaComplexity.FanInTwo C)
  (hs : C.size ≤ 11) (k3 : PEqualNP.NotBracket.notCount C ≤ 2)
  (s8 : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (722838990306172927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) : False :=
 n89 T B z1 (by decide +kernel) (by decide +kernel) (by decide +kernel) X J5 rfl E3 l6 R6 z7
  C D9 hs k3 s8
end U
end PEqualNP.Outside.L_meta_139319_aux
theorem PEqualNP.Outside.L_meta_139319 :
  ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
    C.size = 11 ∧ PEqualNP.NotBracket.notCount C ≤ 2 ∧
    ∀ x : Fin 6 → Bool,
      C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (722838990306172927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x) := by
  rintro ⟨C, D9, _, W3, hnot, s8⟩
  exact PEqualNP.Outside.L_meta_139319_aux.U.r23 C D9 (Nat.le_of_eq W3) hnot s8
