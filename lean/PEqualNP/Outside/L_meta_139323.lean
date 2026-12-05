import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_139323_aux
namespace A5
def G9 (c u v : Bool) : Bool := cond c (u || v) (u && v)
def b0 : Bool → Nat
 | true => 1
 | false => 0
theorem u9 (c u v : Bool) : G9 c u v = G9 c v u := by
 cases c <;> cases u <;> cases v <;> rfl
theorem b95 {c u J3 v : Bool} (h : G9 c u v ≠ G9 c J3 v) :
  G9 c u v = u ∧ G9 c J3 v = J3 ∧ v = !c := by
 cases c <;> cases u <;> cases J3 <;> cases v <;> simp_all [G9]
theorem D26 {c u v J3 F0 : Bool} (h1 : G9 c u v = true) (h2 : G9 c J3 F0 = false) :
  (u = true ∧ J3 = false) ∨ (v = true ∧ F0 = false) := by
 cases c <;> cases u <;> cases v <;> cases J3 <;> cases F0 <;> simp_all [G9]
theorem i5 {u v : Bool} (h : u ≠ v) : (!u) ≠ (!v) := by
 cases u <;> cases v <;> simp_all
def K4 {W : Type} [DecidableEq W] (k : Bool) (w : W) (X : Finset W) : Finset W := cond k X (X.erase w)
theorem b1 {W : Type} [DecidableEq W] {k : Bool} {w v : W} {X : Finset W} :
  v ∈ K4 k w X ↔ v ∈ X ∧ (v = w → k = true) := by
 cases k
 ·simp only [K4, Bool.cond_false, Finset.mem_erase]
  constructor
  ·rintro ⟨h1, h2⟩
   exact ⟨h2, fun h => absurd h h1⟩
  ·rintro ⟨h1, h2⟩
   exact ⟨fun h => Bool.false_ne_true (h2 h), h1⟩
 ·simp [K4]
theorem I5 {W : Type} [DecidableEq W] (k : Bool) {w : W} {X : Finset W} (h : w ∈ X) :
  (K4 k w X).card + 1 = X.card + b0 k := by
 cases k
 ·simp only [K4, Bool.cond_false, b0, Finset.card_erase_add_one h, Nat.add_zero]
 ·simp only [K4, Bool.cond_true, b0]
theorem n4 {W : Type} [DecidableEq W] (X : Finset W) (w : W) : X.card ≤ (X.erase w).card + 1 := by
 by_cases h : w ∈ X
 ·exact (Finset.card_erase_add_one h).ge
 ·rw [Finset.erase_eq_of_notMem h]
  omega
section Y33
variable {W P : Type} [DecidableEq W] (ev : W → P → Bool) (f8 : P → Bool)
def o8 (S : Finset W) (w : W) (x q : P) : Prop :=
 f8 x ≠ f8 q ∧ ev w x ≠ ev w q ∧ ∀ v ∈ S, v ≠ w → ev v x = ev v q
def J0 (S : Finset W) (w : W) (x : P) : Prop := ∃ q, o8 ev f8 S w x q
def F3 (S : Finset W) (i j : W) : Prop :=
  i ≠ j ∧ ∃ x y, J0 ev f8 S i x ∧ J0 ev f8 S j x ∧ J0 ev f8 S i y ∧ J0 ev f8 S j y ∧
    (ev i x ≠ ev i y ∨ ev j x ≠ ev j y)
def S7 (S : Finset W) (w : W) : Prop :=
 ∃ x y, J0 ev f8 S w x ∧ J0 ev f8 S w y ∧ f8 x = f8 y ∧ ev w x ≠ ev w y
def n7 (S C : Finset W) (β : Bool) : Prop :=
 C ⊆ S ∧ (∀ i ∈ C, ∀ j ∈ C, i ≠ j → F3 ev f8 S i j) ∧ (β = true → ∀ i ∈ C, S7 ev f8 S i)
def Sep (S : Finset W) : Prop := ∀ x q, f8 x ≠ f8 q → ∃ w ∈ S, ev w x ≠ ev w q
def L7 (ok : W → Prop) (S S' : Finset W) : Prop :=
 ∃ a z k, a ∈ S ∧ z ∉ S ∧ ok z ∧ (∀ x, ev z x = !ev a x) ∧ S' = insert z (K4 k a S)
def G6 (ok : W → Prop) (S S' : Finset W) : Prop :=
  ∃ a d g c R4 l0, a ∈ S ∧ d ∈ S ∧ a ≠ d ∧ g ∉ S ∧ ok g ∧ (∀ x, ev g x = G9 c (ev a x) (ev d x)) ∧
    S' = insert g (K4 l0 d (K4 R4 a S))
def Closed (ok : W → Prop) (B1 : W) (Q : Finset W → Nat → Nat → Prop) : Prop :=
  (∀ b t, Q {B1} b t) ∧ (∀ S S' b t, L7 ev ok S S' → Q S' b t → Q S b (t + 1)) ∧
    (∀ S S' b t, G6 ev ok S S' → Q S' b t → Q S (b + 1) t)
def i1 (ok : W → Prop) (B1 : W) (S : Finset W) (b t : Nat) : Prop :=
 ∀ Q, Closed ev ok B1 Q → Q S b t
def V2 (S S' : Finset W) (w w' : W) : Prop :=
  (∀ x, J0 ev f8 S w x → J0 ev f8 S' w' x) ∧
    (∀ x y, J0 ev f8 S w x → J0 ev f8 S w y → ev w x ≠ ev w y → ev w' x ≠ ev w' y)
theorem i8 {S S' : Finset W} {i j i' o7 : W} (h : F3 ev f8 S i j) (hi : V2 ev f8 S S' i i')
  (hj : V2 ev f8 S S' j o7) (J9 : i' ≠ o7) : F3 ev f8 S' i' o7 := by
 obtain ⟨-, x, y, h1, h2, U8, k1, h5⟩ := h
 refine ⟨J9, x, y, hi.1 x h1, hj.1 x h2, hi.1 y U8, hj.1 y k1, ?_⟩
 rcases h5 with h5 | h5
 ·exact Or.inl (hi.2 x y h1 U8 h5)
 ·exact Or.inr (hj.2 x y h2 k1 h5)
theorem S66 {S : Finset W} {i j : W} (h : F3 ev f8 S i j) : F3 ev f8 S j i := by
 obtain ⟨J9, x, y, h1, h2, U8, k1, h5⟩ := h
 exact ⟨Ne.symm J9, x, y, h2, h1, k1, U8, h5.symm⟩
theorem E9 {S S' : Finset W} {w w' : W} (h : S7 ev f8 S w) (hw : V2 ev f8 S S' w w') :
  S7 ev f8 S' w' := by
 obtain ⟨x, y, h1, h2, U8, k1⟩ := h
 exact ⟨x, y, hw.1 x h1, hw.1 y h2, U8, hw.2 x y h1 h2 k1⟩
theorem Q2 {S S' C D : Finset W} {β : Bool} (h : n7 ev f8 S C β) (hD : D ⊆ C)
  (r9 : ∀ w ∈ D, w ∈ S' ∧ V2 ev f8 S S' w w) : n7 ev f8 S' D β := by
 refine ⟨fun w hw => (r9 w hw).1, fun i hi j hj hij => ?_, fun hb i hi => ?_⟩
 ·exact i8 ev f8 (h.2.1 i (hD hi) j (hD hj) hij) (r9 i hi).2 (r9 j hj).2 hij
 ·exact E9 ev f8 (h.2.2 hb i (hD hi)) (r9 i hi).2
theorem y2 {S S' C D : Finset W} {β : Bool} {e g : W} (h : n7 ev f8 S C β) (hD : D ⊆ C)
  (r9 : ∀ w ∈ D, w ∈ S' ∧ V2 ev f8 S S' w w) (he : e ∈ C) (h70 : e ∉ D) (hg : g ∈ S')
  (i2 : g ∉ D) (g5 : V2 ev f8 S S' e g) : n7 ev f8 S' (insert g D) β := by
 refine ⟨?_, ?_, ?_⟩
 ·intro w hw
  rcases Finset.mem_insert.1 hw with h1 | hw
  ·exact h1 ▸ hg
  ·exact (r9 w hw).1
 ·intro i B61 j a63 hij
  rcases Finset.mem_insert.1 B61 with h1 | hi <;> rcases Finset.mem_insert.1 a63 with h2 | hj
  ·exact absurd (h1.trans h2.symm) hij
  ·rw [h1] at hij ⊢
   exact i8 ev f8 (h.2.1 e he j (hD hj) (fun U8 => h70 (U8 ▸ hj))) g5 (r9 j hj).2 hij
  ·rw [h2] at hij ⊢
   exact i8 ev f8 (h.2.1 i (hD hi) e he (fun U8 => h70 (U8 ▸ hi))) (r9 i hi).2 g5 hij
  ·exact i8 ev f8 (h.2.1 i (hD hi) j (hD hj) hij) (r9 i hi).2 (r9 j hj).2 hij
 ·intro hb i hi
  rcases Finset.mem_insert.1 hi with h1 | hi
  ·subst h1
   exact E9 ev f8 (h.2.2 hb e he) g5
  ·exact E9 ev f8 (h.2.2 hb i (hD hi)) (r9 i hi).2
theorem Y55 {S S' : Finset W} {a d g u : W} {c : Bool}
  (hg : ∀ x, ev g x = G9 c (ev a x) (ev d x)) (j2 : ∀ v ∈ S', v ≠ g → v ∈ S)
  (ha : a ∈ S) (hd : d ∈ S) (U7 : u ≠ a) (s22 : u ≠ d) : V2 ev f8 S S' u u := by
 refine ⟨fun x ⟨q, h1, h2, U8⟩ => ⟨q, h1, h2, fun v hv U9 => ?_⟩, fun x y _ _ h => h⟩
 by_cases L8 : v = g
 ·subst L8
  rw [hg, hg, U8 a ha (Ne.symm U7), U8 d hd (Ne.symm s22)]
 ·exact U8 v (j2 v hv L8) U9
theorem N2 {S S' : Finset W} {a d g : W} {c : Bool}
  (hg : ∀ x, ev g x = G9 c (ev a x) (ev d x)) (hd : d ∈ S) (Z2 : d ≠ a)
  (j2 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a) (G1 : Sep ev f8 S') :
  ∀ x q, o8 ev f8 S a x q → o8 ev f8 S' g x q ∧ ev g x = ev a x ∧ ev g q = ev a q ∧ ev d x = !c := by
 intro x q ⟨h1, h2, U8⟩
 have P1 : ev d x = ev d q := U8 d hd Z2
 have f0 : ev g x ≠ ev g q := by
  obtain ⟨w, hw, J9⟩ := G1 x q h1
  by_cases w2 : w = g
  ·exact w2 ▸ J9
  ·exact absurd (U8 w (j2 w hw w2).1 (j2 w hw w2).2) J9
 rw [hg, hg, P1] at f0
 obtain ⟨e1, e2, j0⟩ := b95 f0
 refine ⟨⟨h1, ?_, fun v hv L8 => U8 v (j2 v hv L8).1 (j2 v hv L8).2⟩, ?_, ?_, ?_⟩
 ·rw [hg, hg, P1]; exact f0
 ·rw [hg, P1]; exact e1
 ·rw [hg]; exact e2
 ·rw [P1]; exact j0
theorem X1 {S S' : Finset W} {a d g : W} {c : Bool}
  (hg : ∀ x, ev g x = G9 c (ev a x) (ev d x)) (hd : d ∈ S) (Z2 : d ≠ a)
  (j2 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a) (G1 : Sep ev f8 S') : V2 ev f8 S S' a g := by
 have H := N2 ev f8 hg hd Z2 j2 G1
 refine ⟨fun x ⟨q, hq⟩ => ⟨q, (H x q hq).1⟩, fun x y ⟨q, hq⟩ ⟨r, V0⟩ J9 => ?_⟩
 rw [(H x q hq).2.1, (H y r V0).2.1]
 exact J9
theorem p54 {S S' : Finset W} {a d g : W} {c : Bool}
  (hg : ∀ x, ev g x = G9 c (ev a x) (ev d x)) (ha : a ∈ S) (hd : d ∈ S) (j4 : a ≠ d)
  (j2 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a ∧ v ≠ d) (G1 : Sep ev f8 S') : ¬ F3 ev f8 S a d := by
 have Z31 := N2 ev f8 hg hd (Ne.symm j4) (fun v hv L8 => ⟨(j2 v hv L8).1, (j2 v hv L8).2.1⟩) G1
 have hg' : ∀ x, ev g x = G9 c (ev d x) (ev a x) := fun x => by rw [hg, u9]
 have p80 := N2 ev f8 hg' ha j4 (fun v hv L8 => ⟨(j2 v hv L8).1, (j2 v hv L8).2.2⟩) G1
 rintro ⟨-, x, y, ⟨N9, s1⟩, ⟨K6, s2⟩, ⟨d6, k7⟩, ⟨j73, y9⟩, h5⟩
 have e1 := (Z31 x N9 s1).2.2.2
 have e2 := (p80 x K6 s2).2.2.2
 have j0 := (Z31 y d6 k7).2.2.2
 have p6 := (p80 y j73 y9).2.2.2
 rcases h5 with h5 | h5
 ·exact h5 (e2.trans p6.symm)
 ·exact h5 (e1.trans j0.symm)
theorem g62 {S S' : Finset W} {a z u : W} (W8 : ∀ x, ev z x = !ev a x)
  (j2 : ∀ v ∈ S', v ≠ z → v ∈ S) (ha : a ∈ S) (U7 : u ≠ a) : V2 ev f8 S S' u u := by
 refine ⟨fun x ⟨q, h1, h2, U8⟩ => ⟨q, h1, h2, fun v hv U9 => ?_⟩, fun x y _ _ h => h⟩
 by_cases W3 : v = z
 ·subst W3
  rw [W8, W8, U8 a ha (Ne.symm U7)]
 ·exact U8 v (j2 v hv W3) U9
theorem r67 {S S' : Finset W} {a z : W} (W8 : ∀ x, ev z x = !ev a x)
  (j2 : ∀ v ∈ S', v ≠ z → v ∈ S ∧ v ≠ a) : V2 ev f8 S S' a z := by
 refine ⟨fun x ⟨q, h1, h2, U8⟩ => ⟨q, h1, ?_, fun v hv W3 => U8 v (j2 v hv W3).1 (j2 v hv W3).2⟩,
  fun x y _ _ h => ?_⟩
 ·rw [W8, W8]; exact i5 h2
 ·rw [W8, W8]; exact i5 h
theorem m89 {S S' C : Finset W} {a d g : W} {c R4 l0 β : Bool}
  (hg : ∀ x, ev g x = G9 c (ev a x) (ev d x)) (ha : a ∈ S) (hd : d ∈ S) (j4 : a ≠ d) (A6 : g ∉ S)
  (g8 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ (v = a → R4 = true) ∧ (v = d → l0 = true))
  (B4 : ∀ v ∈ S, v ≠ a → v ≠ d → v ∈ S') (Y7 : g ∈ S')
  (G1 : Sep ev f8 S') (hC : n7 ev f8 S C β) :
  ∃ C', n7 ev f8 S' C' β ∧ C.card ≤ C'.card + b0 R4 + b0 l0 := by
 have U2 : (C.erase a).erase d ⊆ C := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
 have i2 : g ∉ (C.erase a).erase d := fun h => A6 (hC.1 (U2 h))
 have tail : ∀ w ∈ (C.erase a).erase d, w ∈ S' ∧ V2 ev f8 S S' w w := by
  intro w hw
  obtain ⟨O65, hw⟩ := Finset.mem_erase.1 hw
  obtain ⟨M2, hw⟩ := Finset.mem_erase.1 hw
  exact ⟨B4 w (hC.1 hw) M2 O65, Y55 ev f8 hg (fun v hv L8 => (g8 v hv L8).1) ha hd M2 O65⟩
 have hg' : ∀ x, ev g x = G9 c (ev d x) (ev a x) := fun x => by rw [hg, u9]
 have Q85 := n4 (C.erase a) d
 have J94 := n4 C a
 have r3 := Finset.card_insert_of_notMem i2
 have f35 : a ∉ (C.erase a).erase d := fun h => Finset.notMem_erase a C (Finset.mem_of_mem_erase h)
 have t12 : d ∉ (C.erase a).erase d := Finset.notMem_erase d _
 cases R4 <;> cases l0
 ·have Z7 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a := fun v hv L8 =>
   ⟨(g8 v hv L8).1, fun h => Bool.false_ne_true ((g8 v hv L8).2.1 h)⟩
  have Y4 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ d := fun v hv L8 =>
   ⟨(g8 v hv L8).1, fun h => Bool.false_ne_true ((g8 v hv L8).2.2 h)⟩
  have n9 := X1 ev f8 hg hd (Ne.symm j4) Z7 G1
  have TD := X1 ev f8 hg' ha j4 Y4 G1
  by_cases a9 : a ∈ C
  ·have O6 : d ∉ C := fun O6 => p54 ev f8 hg ha hd j4
    (fun v hv L8 => ⟨(Z7 v hv L8).1, (Z7 v hv L8).2, (Y4 v hv L8).2⟩) G1 (hC.2.1 a a9 d O6 j4)
   refine ⟨_, y2 ev f8 hC U2 tail a9 f35 Y7 i2 n9, ?_⟩
   rw [Finset.erase_eq_of_notMem (fun h => O6 (Finset.mem_of_mem_erase h))] at r3 ⊢
   simp only [b0]
   omega
  ·by_cases O6 : d ∈ C
   ·refine ⟨_, y2 ev f8 hC U2 tail O6 t12 Y7 i2 TD, ?_⟩
    rw [Finset.erase_eq_of_notMem a9] at r3 Q85 ⊢
    simp only [b0]
    omega
   ·refine ⟨_, Q2 ev f8 hC U2 tail, ?_⟩
    rw [Finset.erase_eq_of_notMem a9, Finset.erase_eq_of_notMem O6]
    simp only [b0]
    omega
 ·have Z7 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a := fun v hv L8 =>
   ⟨(g8 v hv L8).1, fun h => Bool.false_ne_true ((g8 v hv L8).2.1 h)⟩
  have n9 := X1 ev f8 hg hd (Ne.symm j4) Z7 G1
  by_cases a9 : a ∈ C
  ·refine ⟨_, y2 ev f8 hC U2 tail a9 f35 Y7 i2 n9, ?_⟩
   simp only [b0]
   omega
  ·refine ⟨_, Q2 ev f8 hC U2 tail, ?_⟩
   rw [Finset.erase_eq_of_notMem a9] at Q85 ⊢
   simp only [b0]
   omega
 ·have Y4 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ d := fun v hv L8 =>
   ⟨(g8 v hv L8).1, fun h => Bool.false_ne_true ((g8 v hv L8).2.2 h)⟩
  have TD := X1 ev f8 hg' ha j4 Y4 G1
  by_cases O6 : d ∈ C
  ·refine ⟨_, y2 ev f8 hC U2 tail O6 t12 Y7 i2 TD, ?_⟩
   simp only [b0]
   omega
  ·refine ⟨_, Q2 ev f8 hC U2 tail, ?_⟩
   rw [Finset.erase_eq_of_notMem (fun h => O6 (Finset.mem_of_mem_erase h))]
   simp only [b0]
   omega
 ·refine ⟨_, Q2 ev f8 hC U2 tail, ?_⟩
  simp only [b0]
  omega
theorem f46 {S S' C : Finset W} {a z : W} {k β : Bool}
  (W8 : ∀ x, ev z x = !ev a x) (ha : a ∈ S) (B0 : z ∉ S)
  (g8 : ∀ v ∈ S', v ≠ z → v ∈ S ∧ (v = a → k = true))
  (B4 : ∀ v ∈ S, v ≠ a → v ∈ S') (A57 : z ∈ S') (hC : n7 ev f8 S C β) :
  ∃ C', n7 ev f8 S' C' β ∧ C.card ≤ C'.card + b0 k := by
 have U2 : C.erase a ⊆ C := Finset.erase_subset _ _
 have k54 : z ∉ C.erase a := fun h => B0 (hC.1 (U2 h))
 have tail : ∀ w ∈ C.erase a, w ∈ S' ∧ V2 ev f8 S S' w w := by
  intro w hw
  obtain ⟨M2, hw⟩ := Finset.mem_erase.1 hw
  exact ⟨B4 w (hC.1 hw) M2, g62 ev f8 W8 (fun v hv W3 => (g8 v hv W3).1) ha M2⟩
 have J94 := n4 C a
 have r3 := Finset.card_insert_of_notMem k54
 cases k
 ·have Z7 : ∀ v ∈ S', v ≠ z → v ∈ S ∧ v ≠ a := fun v hv W3 =>
   ⟨(g8 v hv W3).1, fun h => Bool.false_ne_true ((g8 v hv W3).2 h)⟩
  by_cases a9 : a ∈ C
  ·refine ⟨_, y2 ev f8 hC U2 tail a9 (Finset.notMem_erase a C) A57 k54
    (r67 ev f8 W8 Z7), ?_⟩
   simp only [b0]
   omega
  ·refine ⟨_, Q2 ev f8 hC U2 tail, ?_⟩
   rw [Finset.erase_eq_of_notMem a9]
   simp only [b0]
   omega
 ·refine ⟨_, Q2 ev f8 hC U2 tail, ?_⟩
  simp only [b0]
  omega
def Bound (S : Finset W) (b : Nat) : Prop :=
 Sep ev f8 S ∧ ∀ C β, n7 ev f8 S C β → S.card + C.card + b0 β ≤ b + 2
theorem C29 (B1 : W) (f1 : ∀ x, ev B1 x = f8 x) (b : Nat) : Bound ev f8 {B1} b := by
 refine ⟨fun x q M7 => ⟨B1, Finset.mem_singleton_self _, by rw [f1, f1]; exact M7⟩, fun C β hC => ?_⟩
 have h1 : C.card ≤ 1 := by
  have := Finset.card_le_card hC.1
  rwa [Finset.card_singleton] at this
 rw [Finset.card_singleton]
 cases β
 ·simp only [b0]
  omega
 ·have T9 : C = ∅ := by
   rw [Finset.eq_empty_iff_forall_notMem]
   intro i hi
   have t36 := Finset.mem_singleton.1 (hC.1 hi)
   obtain ⟨x, y, -, -, L0, J9⟩ := hC.2.2 rfl i hi
   rw [t36, f1, f1] at J9
   exact J9 L0
  subst T9
  simp only [b0, Finset.card_empty]
  omega
theorem H26 (ok : W → Prop) {S S' : Finset W} {b : Nat} (hs : L7 ev ok S S')
    (h : Bound ev f8 S' b) : Bound ev f8 S b := by
  obtain ⟨a, z, k, ha, B0, -, W8, rfl⟩ := hs
  obtain ⟨G1, W2⟩ := h
  have a52 : z ∉ K4 k a S := fun h => B0 (b1.1 h).1
  have x5 := Finset.card_insert_of_notMem a52
  have D0 := I5 k ha
  refine ⟨fun x q M7 => ?_, fun C β hC => ?_⟩
  · obtain ⟨w, hw, J9⟩ := G1 x q M7
    rcases Finset.mem_insert.1 hw with h1 | hw
    · subst h1
      exact ⟨a, ha, fun h2 => J9 (by rw [W8, W8, h2])⟩
    · exact ⟨w, (b1.1 hw).1, J9⟩
  · obtain ⟨C', O7, hle⟩ := f46 ev f8 W8 ha B0
      (fun v hv W3 => by
        rcases Finset.mem_insert.1 hv with h1 | hv
        · exact absurd h1 W3
        · exact b1.1 hv)
      (fun v hv m5 => Finset.mem_insert_of_mem (b1.2 ⟨hv, fun h => absurd h m5⟩))
      (Finset.mem_insert_self _ _) hC
    have := W2 C' β O7
    omega
theorem K13 (ok : W → Prop) {S S' : Finset W} {b : Nat} (hs : G6 ev ok S S')
    (h : Bound ev f8 S' b) : Bound ev f8 S (b + 1) := by
  obtain ⟨a, d, g, c, R4, l0, ha, hd, j4, A6, -, hg, rfl⟩ := hs
  obtain ⟨G1, W2⟩ := h
  have hd' : d ∈ K4 R4 a S := b1.2 ⟨hd, fun h => absurd h (Ne.symm j4)⟩
  have s57 : g ∉ K4 l0 d (K4 R4 a S) := fun h => A6 (b1.1 (b1.1 h).1).1
  have x5 := Finset.card_insert_of_notMem s57
  have D0 := I5 l0 hd'
  have m82 := I5 R4 ha
  refine ⟨fun x q M7 => ?_, fun C β hC => ?_⟩
  · obtain ⟨w, hw, J9⟩ := G1 x q M7
    rcases Finset.mem_insert.1 hw with h1 | hw
    · subst h1
      by_cases e1 : ev a x = ev a q
      · by_cases e2 : ev d x = ev d q
        · exact (J9 (by rw [hg, hg, e1, e2])).elim
        · exact ⟨d, hd, e2⟩
      · exact ⟨a, ha, e1⟩
    · exact ⟨w, (b1.1 (b1.1 hw).1).1, J9⟩
  · obtain ⟨C', O7, hle⟩ := m89 ev f8 hg ha hd j4 A6
      (fun v hv L8 => by
        rcases Finset.mem_insert.1 hv with h1 | hv
        · exact absurd h1 L8
        · have h2 := b1.1 hv
          have U8 := b1.1 h2.1
          exact ⟨U8.1, U8.2, h2.2⟩)
      (fun v hv m5 a20 => Finset.mem_insert_of_mem
        (b1.2 ⟨b1.2 ⟨hv, fun h => absurd h m5⟩, fun h => absurd h a20⟩))
      (Finset.mem_insert_self _ _) G1 hC
    have := W2 C' β O7
    omega
theorem x7 (ok : W → Prop) (B1 : W) (f1 : ∀ x, ev B1 x = f8 x) {S : Finset W} {b t : Nat}
    (h : i1 ev ok B1 S b t) : Bound ev f8 S b :=
  h (fun S b _ => Bound ev f8 S b)
    ⟨fun b _ => C29 ev f8 B1 f1 b, fun _ _ _ _ hs h => H26 ev f8 ok hs h,
      fun _ _ _ _ hs h => K13 ev f8 ok hs h⟩
def C64 (S : Finset W) : Prop := ∀ x q, f8 x = true → f8 q = false → ∃ w ∈ S, ev w x = true ∧ ev w q = false
theorem q25 (ok : W → Prop) (B1 : W) (f1 : ∀ x, ev B1 x = f8 x) {S : Finset W} {b : Nat}
  (h : i1 ev ok B1 S b 0) : C64 ev f8 S := by
 refine h (fun S _ t => t = 0 → C64 ev f8 S) ⟨?_, ?_, ?_⟩ rfl
 ·intro _ _ _ x q hx hq
  exact ⟨B1, Finset.mem_singleton_self _, by rw [f1]; exact hx, by rw [f1]; exact hq⟩
 ·intro _ _ _ t _ _ T9
  exact absurd T9 (Nat.succ_ne_zero t)
 ·intro S S' _ _ hs i3 T9 x q hx hq
  obtain ⟨a, d, g, c, R4, l0, ha, hd, -, -, -, hg, rfl⟩ := hs
  obtain ⟨w, hw, h1, h2⟩ := i3 T9 x q hx hq
  rcases Finset.mem_insert.1 hw with e | hw
  ·rw [e, hg] at h1 h2
   rcases D26 h1 h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
   ·exact ⟨a, ha, e1, e2⟩
   ·exact ⟨d, hd, e1, e2⟩
  ·exact ⟨w, (b1.1 (b1.1 hw).1).1, h1, h2⟩
end Y33
end A5
namespace A5
def k4 : Nat := 18446744073709551615
theorem F5 : k4 = 2 ^ 64 - 1 := by decide
theorem A4 (i : Nat) : k4.testBit i = decide (i < 64) := by
 rw [F5]
 exact Nat.testBit_two_pow_sub_one 64 i
def B3 (v r : Nat) : Nat := if v.testBit r then v ^^^ k4 else v
theorem t6 {v r q : Nat} (hq : q < 64) : (B3 v r).testBit q = true ↔ v.testBit q ≠ v.testBit r := by
 unfold B3
 by_cases h : v.testBit r
 ·simp [h, Nat.testBit_xor, A4, hq]
 ·simp [h]
def notM (c : Nat) : Nat := k4 ^^^ (c &&& k4)
theorem J69 (c q : Nat) : (notM c).testBit q = true ↔ q < 64 ∧ c.testBit q = false := by
 unfold notM
 by_cases hq : q < 64
 ·simp [Nat.testBit_xor, Nat.testBit_and, A4, hq]
 ·simp [Nat.testBit_xor, Nat.testBit_and, A4, hq]
def cc (r : Nat) : List Nat → Nat → Nat → Nat
 | [], _, I7 => I7
 | v :: l, B2, I7 => cc r l (B2 ||| B3 v r) (I7 ||| (B2 &&& B3 v r))
theorem A17 (r q : Nat) : ∀ (l : List Nat) (B2 I7 : Nat), I7.testBit q = true → (cc r l B2 I7).testBit q = true
  | [], _, _, h => h
  | v :: l, B2, I7, h => by
    simp only [cc]
    exact A17 r q l _ _ (by simp [Nat.testBit_or, h])
theorem s9 (r q : Nat) : ∀ (l : List Nat) (B2 I7 u : Nat), B2.testBit q = true → u ∈ l →
    (B3 u r).testBit q = true → (cc r l B2 I7).testBit q = true
  | [], _, _, _, _, hu, _ => by simp at hu
  | v :: l, B2, I7, u, h1, hu, h2 => by
    simp only [cc]
    rcases List.mem_cons.1 hu with rfl | hu
    · exact A17 r q l _ _ (by simp [Nat.testBit_or, Nat.testBit_and, h1, h2])
    · exact s9 r q l _ _ u (by simp [Nat.testBit_or, h1]) hu h2
theorem W48 (r q : Nat) : ∀ (l : List Nat) (B2 I7 u v : Nat), u ∈ l → v ∈ l → u ≠ v →
    (B3 u r).testBit q = true → (B3 v r).testBit q = true → (cc r l B2 I7).testBit q = true
  | [], _, _, _, _, hu, _, _, _, _ => by simp at hu
  | w :: l, B2, I7, u, v, hu, hv, q6, h1, h2 => by
    simp only [cc]
    rcases List.mem_cons.1 hu with rfl | hu'
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact absurd rfl q6
      · exact s9 r q l _ _ v (by simp [Nat.testBit_or, h1]) hv' h2
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact s9 r q l _ _ u (by simp [Nat.testBit_or, h2]) hu' h1
      · exact W48 r q l _ _ u v hu' hv' q6 h1 h2
def I0 (S : List Nat) : Nat → Nat → List Nat
 | _, 0 => []
 | r, n + 1 => cc r S 0 0 :: I0 S (r + 1) n
def X0 (T k c r : Nat) : Bool := (B3 T r &&& B3 k r &&& notM c) != 0
def o1 (T k : Nat) : Nat → List Nat → Nat
 | _, [] => 0
 | r, c :: cs => (if X0 T k c r then 2 ^ r else 0) ||| o1 T k (r + 1) cs
theorem B37 (T k : Nat) (S : List Nat) (p : Nat) : ∀ n r, (o1 T k r (I0 S r n)).testBit p = true →
    r ≤ p ∧ p < r + n ∧ X0 T k (cc p S 0 0) p = true := by
  intro n
  induction n with
  | zero => intro r h; simp [I0, o1] at h
  | succ n h9 =>
    intro r h
    simp only [I0, o1, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · rw [Nat.testBit_two_pow] at h
        have e := of_decide_eq_true h
        subst e
        exact ⟨Nat.le_refl _, by omega, by assumption⟩
      · simp at h
    · obtain ⟨h1, h2, U8⟩ := h9 (r + 1) h
      exact ⟨by omega, by omega, U8⟩
def N4 (w : Nat) (x : Fin 64) : Bool := w.testBit x.val
def q0 (T : Nat) (x : Fin 64) : Bool := T.testBit x.val
theorem y1 {T k p : Nat} {S : List Nat} (hk : k ∈ S) (hp : p < 64)
  (h : X0 T k (cc p S 0 0) p = true) : J0 N4 (q0 T) S.toFinset k ⟨p, hp⟩ := by
 unfold X0 at h
 obtain ⟨q, hq⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.1 h)
 simp only [Nat.testBit_and, Bool.and_eq_true] at hq
 obtain ⟨⟨h1, h2⟩, U8⟩ := hq
 obtain ⟨C4, hc⟩ := (J69 _ _).1 U8
 refine ⟨⟨q, C4⟩, ?_, ?_, ?_⟩
 ·show T.testBit p ≠ T.testBit q
  exact fun e => ((t6 C4).1 h1) e.symm
 ·show k.testBit p ≠ k.testBit q
  exact fun e => ((t6 C4).1 h2) e.symm
 ·intro v hv h89
  show v.testBit p = v.testBit q
  by_contra J9
  have k1 : (B3 v p).testBit q = true := (t6 C4).2 (fun e => J9 e.symm)
  have h5 := W48 p q S 0 0 k v hk (List.mem_toFinset.1 hv) (Ne.symm h89) h2 k1
  rw [hc] at h5
  exact Bool.false_ne_true h5
def Q7 (s w : Nat) : Bool := (s &&& k4 &&& w) != 0 && (s &&& notM w) != 0
theorem L19 {s w : Nat} (h : Q7 s w = true) : ∃ x y, x < 64 ∧ y < 64 ∧ s.testBit x = true ∧
  s.testBit y = true ∧ w.testBit x ≠ w.testBit y := by
 simp only [Q7, Bool.and_eq_true] at h
 obtain ⟨h1, h2⟩ := h
 obtain ⟨x, hx⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.1 h1)
 obtain ⟨y, hy⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.1 h2)
 simp only [Nat.testBit_and, Bool.and_eq_true, A4, decide_eq_true_eq] at hx hy
 obtain ⟨⟨n29, x3⟩, s11⟩ := hx
 obtain ⟨Y46, J31⟩ := hy
 obtain ⟨J42, E60⟩ := (J69 _ _).1 J31
 exact ⟨x, y, x3, J42, n29, Y46, by rw [s11, E60]; decide⟩
def X6 (T : Nat) (S : List Nat) (k : Nat) : Nat := o1 T k 0 (I0 S 0 64)
theorem N3 {T k p : Nat} {S : List Nat} (hk : k ∈ S) (h : (X6 T S k).testBit p = true) :
  ∃ hp : p < 64, J0 N4 (q0 T) S.toFinset k ⟨p, hp⟩ := by
 obtain ⟨-, h2, U8⟩ := B37 T k S p 64 0 h
 have hp : p < 64 := by omega
 exact ⟨hp, y1 hk hp U8⟩
def S30 (w s w' s' : Nat) : Bool := Q7 (s &&& s') w || Q7 (s &&& s') w'
theorem P5 {T : Nat} {S : List Nat} {i j : Nat} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
  (h : S30 i (X6 T S i) j (X6 T S j) = true) : F3 N4 (q0 T) S.toFinset i j := by
 have key : ∀ w, Q7 (X6 T S i &&& X6 T S j) w = true → ∃ x y : Fin 64,
   J0 N4 (q0 T) S.toFinset i x ∧ J0 N4 (q0 T) S.toFinset j x ∧
   J0 N4 (q0 T) S.toFinset i y ∧ J0 N4 (q0 T) S.toFinset j y ∧
   w.testBit x.val ≠ w.testBit y.val := by
  intro w hw
  obtain ⟨x, y, hx, hy, B6, s0, J9⟩ := L19 hw
  simp only [Nat.testBit_and, Bool.and_eq_true] at B6 s0
  obtain ⟨_, s1⟩ := N3 hi B6.1
  obtain ⟨_, s2⟩ := N3 hj B6.2
  obtain ⟨_, k7⟩ := N3 hi s0.1
  obtain ⟨_, y9⟩ := N3 hj s0.2
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩, s1, s2, k7, y9, J9⟩
 simp only [S30, Bool.or_eq_true] at h
 rcases h with h | h
 ·obtain ⟨x, y, s1, s2, k7, y9, J9⟩ := key i h
  exact ⟨hij, x, y, s1, s2, k7, y9, Or.inl J9⟩
 ·obtain ⟨x, y, s1, s2, k7, y9, J9⟩ := key j h
  exact ⟨hij, x, y, s1, s2, k7, y9, Or.inr J9⟩
def e6 : List Nat → Bool
 | [] => true
 | x :: l => l.all (fun y => x != y) && e6 l
theorem O21 : ∀ l : List Nat, e6 l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    simp only [e6, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
    exact List.nodup_cons.2 ⟨fun hx => h.1 x hx rfl, O21 l h.2⟩
end A5
namespace S5
open A5
section T68
variable {W P : Type} [DecidableEq W] (ev : W → P → Bool) (f8 : P → Bool)
def Le (S : Finset W) (p q : P) : Prop := ∀ w ∈ S, ev w p = true → ev w q = true
def U1 (S : Finset W) : Nat → P → Prop
 | 0, _ => True
 | n + 1, r => ∃ p q, U1 S n p ∧ f8 p = true ∧ Le ev S p q ∧ f8 q = false ∧ Le ev S q r
theorem p60 {S : Finset W} {p q r : P} (h1 : Le ev S p q) (h2 : Le ev S q r) : Le ev S p r :=
 fun w hw h => h2 w hw (h1 w hw h)
theorem T22 {S : Finset W} (n : Nat) : ∀ {p r : P}, U1 ev f8 S n p → Le ev S p r → U1 ev f8 S n r := by
  cases n with
  | zero => intro _ _ _ _; exact trivial
  | succ n =>
    intro p r h O88
    obtain ⟨B5, q, h1, h2, U8, k1, h5⟩ := h
    exact ⟨B5, q, h1, h2, U8, k1, p60 ev h5 O88⟩
theorem K5 {S : Finset W} : ∀ (n m : Nat) {r : P}, m ≤ n → U1 ev f8 S n r → U1 ev f8 S m r
  | 0, m, r, hm, _ => by
    have : m = 0 := by omega
    subst this; exact trivial
  | n + 1, m, r, hm, h => by
    by_cases e : m = n + 1
    · subst e; exact h
    · obtain ⟨p, q, h1, h2, U8, k1, h5⟩ := h
      exact K5 n m (by omega) (T22 ev f8 n h1 (p60 ev U8 h5))
theorem a92 {S S' : Finset W} (p5 : ∀ p q, Le ev S p q → Le ev S' p q) :
    ∀ (n : Nat) {r : P}, U1 ev f8 S n r → U1 ev f8 S' n r
  | 0, _, _ => trivial
  | n + 1, _, h => by
    obtain ⟨p, q, h1, h2, U8, k1, h5⟩ := h
    exact ⟨p, q, a92 p5 n h1, h2, p5 _ _ U8, k1, p5 _ _ h5⟩
theorem A1 {S : Finset W} {a z : W} {k : Bool} (W8 : ∀ x, ev z x = !ev a x) {p q : P}
  (h : Le ev S p q) (e : ev a p = ev a q) : Le ev (insert z (K4 k a S)) p q := by
 intro w hw hp
 rcases Finset.mem_insert.1 hw with h1 | hw
 ·subst h1
  rw [W8] at hp ⊢
  rw [← e]; exact hp
 ·exact h w (b1.1 hw).1 hp
theorem z8 {S : Finset W} {a z : W} {k : Bool} (W8 : ∀ x, ev z x = !ev a x) (ha : a ∈ S) :
    ∀ (n : Nat) {r : P}, U1 ev f8 S n r → ev a r = false → U1 ev f8 (insert z (K4 k a S)) n r
  | 0, _, _, _ => trivial
  | n + 1, r, h, V0 => by
    obtain ⟨p, q, h1, h2, U8, k1, h5⟩ := h
    have hq : ev a q = false := by
      cases e : ev a q
      · rfl
      · rw [h5 a ha e] at V0; exact absurd V0 Bool.noConfusion
    have hp : ev a p = false := by
      cases e : ev a p
      · rfl
      · rw [U8 a ha e] at hq; exact absurd hq Bool.noConfusion
    exact ⟨p, q, z8 W8 ha n h1 hp, h2, A1 ev W8 U8 (hp.trans hq.symm),
      k1, A1 ev W8 h5 (hq.trans V0.symm)⟩
theorem i31 {S : Finset W} {a z : W} {k : Bool} (W8 : ∀ x, ev z x = !ev a x) (ha : a ∈ S) :
    ∀ (n : Nat) {r : P}, U1 ev f8 S n r → ev a r = true →
      ∃ i j, n ≤ i + j + 1 ∧ (∃ s, U1 ev f8 (insert z (K4 k a S)) i s) ∧ U1 ev f8 (insert z (K4 k a S)) j r
  | 0, r, _, _ => ⟨0, 0, by omega, ⟨r, trivial⟩, trivial⟩
  | n + 1, r, h, V0 => by
    obtain ⟨p, q, h1, h2, U8, k1, h5⟩ := h
    cases e : ev a p
    · exact ⟨n, 0, by omega, ⟨p, z8 ev f8 W8 ha n h1 e⟩, trivial⟩
    · have eq : ev a q = true := U8 a ha e
      obtain ⟨i, j, hij, hs, hj⟩ := i31 W8 ha n h1 e
      exact ⟨i, j + 1, by omega, hs, ⟨p, q, hj, h2, A1 ev W8 U8 (e.trans eq.symm), k1,
        A1 ev W8 h5 (eq.trans V0.symm)⟩⟩
theorem b35 {c u v J3 F0 : Bool} (h1 : u = true → J3 = true) (h2 : v = true → F0 = true)
  (h : G9 c u v = true) : G9 c J3 F0 = true := by
 cases c <;> cases u <;> cases v <;> cases J3 <;> cases F0 <;> simp_all [G9]
theorem i76 (ok : W → Prop) (B1 : W) (f1 : ∀ x, ev B1 x = f8 x) {S : Finset W} {b t : Nat}
  (h : i1 ev ok B1 S b t) : ∀ r, ¬ U1 ev f8 S (2 ^ t) r := by
 refine h (fun S _ t => ∀ r, ¬ U1 ev f8 S (2 ^ t) r) ⟨?_, ?_, ?_⟩
 ·intro _ t r hd
  have h1 := K5 ev f8 (2 ^ t) 1 (Nat.one_le_two_pow) hd
  obtain ⟨p, q, -, h2, U8, k1, -⟩ := h1
  have := U8 B1 (Finset.mem_singleton_self _) (by rw [f1]; exact h2)
  rw [f1, k1] at this
  exact Bool.noConfusion this
 ·intro S S' _ t hs i3 r hd
  obtain ⟨a, z, k, ha, -, -, W8, rfl⟩ := hs
  cases e : ev a r
  ·exact i3 r (K5 ev f8 _ _ (by rw [Nat.pow_succ]; omega) (z8 ev f8 W8 ha _ hd e))
  ·obtain ⟨i, j, hij, ⟨s, hs⟩, hj⟩ := i31 ev f8 W8 ha _ hd e
   rw [Nat.pow_succ] at hij
   by_cases hi : 2 ^ t ≤ i
   ·exact i3 s (K5 ev f8 _ _ hi hs)
   ·exact i3 r (K5 ev f8 _ _ (by omega) hj)
 ·intro S S' _ t hs i3 r hd
  obtain ⟨a, d, g, c, R4, l0, ha, hd', -, -, -, hg, rfl⟩ := hs
  refine i3 r (a92 ev f8 ?_ _ hd)
  intro p q hpq w hw hp
  rcases Finset.mem_insert.1 hw with e | hw
  ·subst e
   rw [hg] at hp ⊢
   exact b35 (hpq a ha) (hpq d hd') hp
  ·exact hpq w (b1.1 (b1.1 hw).1).1 hp
end T68
abbrev V5 := Nat × Nat × Nat × Nat × Nat
theorem b9 (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or a b i
theorem i9 (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and a b i
theorem y7 (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor a b i
theorem C6 (a m i : Nat) : (Nat.shiftLeft a m).testBit i = (decide (i ≥ m) && a.testBit (i - m)) :=
 Nat.testBit_shiftLeft a
theorem z89 (a m i : Nat) : (Nat.shiftRight a m).testBit i = a.testBit (m + i) := Nat.testBit_shiftRight a
def S9 (Y m : Nat) : Nat := Nat.lor Y (Nat.shiftLeft Y m)
def j8 (Y m : Nat) : Nat := Nat.lor Y (Nat.shiftRight Y m)
def e8 (s : Nat) : Nat → Nat → Nat
 | 0, X => X
 | k + 1, X => S9 (e8 s k X) (s * 2 ^ k)
def p7 (s : Nat) : Nat → Nat → Nat
 | 0, X => X
 | k + 1, X => j8 (p7 s k X) (s * 2 ^ k)
def y8 (X : Nat) : Nat := S9 (S9 (S9 (S9 (S9 (S9 X 1) 2) 4) 8) 16) 32
def M8 (X : Nat) : Nat := S9 (S9 (S9 (S9 (S9 (S9 X 64) 128) 256) 512) 1024) 2048
def D8 (X : Nat) : Nat := j8 (j8 (j8 (j8 (j8 (j8 X 1) 2) 4) 8) 16) 32
def r44 (X : Nat) : Nat := j8 (j8 (j8 (j8 (j8 (j8 X 64) 128) 256) 512) 1024) 2048
theorem t71 (s X : Nat) (k : Nat) : ∀ i, (e8 s k X).testBit i = true ↔
    ∃ j, j < 2 ^ k ∧ s * j ≤ i ∧ X.testBit (i - s * j) = true := by
  induction k with
  | zero =>
    intro i
    simp only [e8, Nat.pow_zero]
    constructor
    · intro h; exact ⟨0, by omega, by simp, by simpa using h⟩
    · rintro ⟨j, hj, -, h⟩
      have : j = 0 := by omega
      subst this; simpa using h
  | succ k h9 =>
    intro i
    simp only [e8, S9, b9, C6, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, h9]
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    constructor
    · rintro (⟨j, hj, h1, h2⟩ | ⟨T9, j, hj, h1, h2⟩)
      · exact ⟨j, by omega, h1, h2⟩
      · refine ⟨j + 2 ^ k, by omega, ?_, ?_⟩
        · rw [Nat.mul_add]; omega
        · rw [Nat.mul_add, show i - (s * j + s * 2 ^ k) = i - s * 2 ^ k - s * j by omega]; exact h2
    · rintro ⟨j, hj, h1, h2⟩
      by_cases d7 : j < 2 ^ k
      · exact Or.inl ⟨j, d7, h1, h2⟩
      · obtain ⟨o7, rfl⟩ : ∃ o7, j = o7 + 2 ^ k := ⟨j - 2 ^ k, by omega⟩
        rw [Nat.mul_add] at h1 h2
        refine Or.inr ⟨by omega, o7, by omega, by omega, ?_⟩
        rw [show i - s * 2 ^ k - s * o7 = i - (s * o7 + s * 2 ^ k) by omega]; exact h2
theorem A35 (s X : Nat) (k : Nat) : ∀ i, (p7 s k X).testBit i = true ↔
    ∃ j, j < 2 ^ k ∧ X.testBit (i + s * j) = true := by
  induction k with
  | zero =>
    intro i
    simp only [p7, Nat.pow_zero]
    constructor
    · intro h; exact ⟨0, by omega, by simpa using h⟩
    · rintro ⟨j, hj, h⟩
      have : j = 0 := by omega
      subst this; simpa using h
  | succ k h9 =>
    intro i
    simp only [p7, j8, b9, z89, Bool.or_eq_true, h9]
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    constructor
    · rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩)
      · exact ⟨j, by omega, h⟩
      · refine ⟨j + 2 ^ k, by omega, ?_⟩
        rw [Nat.mul_add, show i + (s * j + s * 2 ^ k) = s * 2 ^ k + i + s * j by omega]; exact h
    · rintro ⟨j, hj, h⟩
      by_cases d7 : j < 2 ^ k
      · exact Or.inl ⟨j, d7, h⟩
      · obtain ⟨o7, rfl⟩ : ∃ o7, j = o7 + 2 ^ k := ⟨j - 2 ^ k, by omega⟩
        refine Or.inr ⟨o7, by omega, ?_⟩
        rw [Nat.mul_add, show i + (s * o7 + s * 2 ^ k) = s * 2 ^ k + i + s * o7 by omega] at h; exact h
theorem N77 (X i : Nat) : (y8 X).testBit i = true ↔ ∃ j, j < 64 ∧ j ≤ i ∧ X.testBit (i - j) = true := by
 have h := t71 1 X 6 i
 simp only [Nat.one_mul] at h
 exact h
theorem J39 (X i : Nat) : (M8 X).testBit i = true ↔
  ∃ j, j < 64 ∧ 64 * j ≤ i ∧ X.testBit (i - 64 * j) = true := t71 64 X 6 i
theorem H6 (X i : Nat) : (D8 X).testBit i = true ↔ ∃ j, j < 64 ∧ X.testBit (i + j) = true := by
 have h := A35 1 X 6 i
 simp only [Nat.one_mul] at h
 exact h
theorem u37 (X i : Nat) : (r44 X).testBit i = true ↔ ∃ j, j < 64 ∧ X.testBit (i + 64 * j) = true :=
 A35 64 X 6 i
def j1 (w : Nat) : Nat → Nat → Nat
 | _, 0 => 0
 | x, n + 1 => Nat.lor (cond (w.testBit x) (2 ^ (64 * x)) 0) (j1 w (x + 1) n)
def o3 (w : Nat) : Nat := j1 w 0 64
theorem v67 (w : Nat) : ∀ (n x i : Nat), (j1 w x n).testBit i = true ↔
    ∃ y, x ≤ y ∧ y < x + n ∧ i = 64 * y ∧ w.testBit y = true
  | 0, x, i => by
    constructor
    · intro h; simp [j1] at h
    · rintro ⟨y, h1, h2, -, -⟩; exact absurd h2 (by omega)
  | n + 1, x, i => by
    simp only [j1, b9, Bool.or_eq_true, v67 w n (x + 1) i]
    constructor
    · rintro (h | ⟨y, h1, h2, U8, k1⟩)
      · cases hw : w.testBit x
        · rw [hw] at h; simp at h
        · rw [hw] at h
          simp only [Bool.cond_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
          exact ⟨x, by omega, by omega, h.symm, hw⟩
      · exact ⟨y, by omega, by omega, U8, k1⟩
    · rintro ⟨y, h1, h2, U8, k1⟩
      by_cases e : y = x
      · subst e
        left
        rw [k1]
        simp only [Bool.cond_true, Nat.testBit_two_pow, decide_eq_true_eq]
        exact U8.symm
      · exact Or.inr ⟨y, by omega, by omega, U8, k1⟩
theorem y5 (w i : Nat) : (o3 w).testBit i = (decide (i < 4096) && decide (i % 64 = 0) && w.testBit (i / 64)) := by
 apply Bool.eq_iff_iff.2
 rw [o3, v67]
 simp only [Bool.and_eq_true, decide_eq_true_eq]
 constructor
 ·rintro ⟨y, -, h2, rfl, k1⟩
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rwa [show 64 * y / 64 = y by omega]
 ·rintro ⟨⟨h1, h2⟩, U8⟩
  exact ⟨i / 64, by omega, by omega, by omega, U8⟩
def q68 (n : Nat) : Nat := Nat.pow 2 n - 1
theorem w79 (n i : Nat) : (q68 n).testBit i = decide (i < n) := Nat.testBit_two_pow_sub_one n i
def J4 : Nat := q68 4096
theorem A3 (i : Nat) : J4.testBit i = decide (i < 4096) := w79 4096 i
def R0 : Nat := J4 / k4
theorem V56 : R0 = o3 k4 := by decide +kernel
theorem a6 (i : Nat) : R0.testBit i = (decide (i < 4096) && decide (i % 64 = 0)) := by
 rw [V56, y5, A4]
 by_cases h : i < 4096
 ·have : i / 64 < 64 := by omega
  simp [h, this]
 ·simp [h]
def Good (e : V5) : Prop :=
  ∀ i, e.2.1.testBit i = (decide (i < 4096) && e.1.testBit (i / 64)) ∧
    e.2.2.1.testBit i = (decide (i < 4096) && e.1.testBit (i % 64)) ∧
    e.2.2.2.1.testBit i = (decide (i < 4096) && decide (i % 64 = 0) && e.1.testBit (i / 64)) ∧
    e.2.2.2.2.testBit i = (decide (i < 4096) && (e.1.testBit (i / 64) != e.1.testBit (i % 64)))
def J2 (w r c s : Nat) : V5 := (w, r, c, s, Nat.xor r c)
def G5 (w s : Nat) : V5 := J2 w (y8 s) (M8 w) s
def mkD (w : Nat) : V5 := G5 w (o3 w)
theorem b5 {w r c s : Nat}
  (V0 : ∀ i, r.testBit i = (decide (i < 4096) && w.testBit (i / 64)))
  (hc : ∀ i, c.testBit i = (decide (i < 4096) && w.testBit (i % 64)))
  (hs : ∀ i, s.testBit i = (decide (i < 4096) && decide (i % 64 = 0) && w.testBit (i / 64))) :
  Good (J2 w r c s) := by
 intro i
 refine ⟨V0 i, hc i, hs i, ?_⟩
 show (Nat.xor r c).testBit i = (decide (i < 4096) && (w.testBit (i / 64) != w.testBit (i % 64)))
 rw [y7, V0, hc]
 cases decide (i < 4096) <;> cases w.testBit (i / 64) <;> cases w.testBit (i % 64) <;> rfl
theorem g42 {w k : Nat} (hw : w < 2 ^ 64) (hk : 64 ≤ k) : w.testBit k = false :=
 Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) hk))
theorem t5 {w : Nat} (hw : w < 2 ^ 64) : Good (mkD w) := by
 apply b5
 ·intro i
  apply Bool.eq_iff_iff.2
  rw [N77]
  simp only [y5, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  ·rintro ⟨j, hj, L97, ⟨h1, h2⟩, U8⟩
   have e : (i - j) / 64 = i / 64 := by omega
   rw [e] at U8
   exact ⟨by omega, U8⟩
  ·rintro ⟨h1, h2⟩
   refine ⟨i % 64, by omega, by omega, ⟨by omega, by omega⟩, ?_⟩
   rwa [show (i - i % 64) / 64 = i / 64 by omega]
 ·intro i
  apply Bool.eq_iff_iff.2
  rw [J39]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  ·rintro ⟨j, hj, L97, h⟩
   have p5 : i - 64 * j < 64 := by
    by_contra hc
    rw [g42 hw (by omega)] at h
    exact Bool.noConfusion h
   rw [show i - 64 * j = i % 64 by omega] at h
   exact ⟨by omega, h⟩
  ·rintro ⟨h1, h2⟩
   refine ⟨i / 64, by omega, by omega, ?_⟩
   rwa [show i - 64 * (i / 64) = i % 64 by omega]
 ·exact y5 w
def V8 (a : V5) : V5 := J2 (Nat.xor a.1 k4) (Nat.xor a.2.1 J4) (Nat.xor a.2.2.1 J4) (Nat.xor a.2.2.2.1 R0)
def M6 (c : Bool) (a d : V5) : V5 :=
 cond c (J2 (Nat.lor a.1 d.1) (Nat.lor a.2.1 d.2.1) (Nat.lor a.2.2.1 d.2.2.1) (Nat.lor a.2.2.2.1 d.2.2.2.1))
  (J2 (Nat.land a.1 d.1) (Nat.land a.2.1 d.2.1) (Nat.land a.2.2.1 d.2.2.1) (Nat.land a.2.2.2.1 d.2.2.2.1))
theorem R80 {a : V5} (h : Good a) : Good (V8 a) := by
 apply b5
 ·intro i
  simp only [y7, (h i).1, A3, A4]
  by_cases hi : i < 4096
  ·have : i / 64 < 64 := by omega
   simp [hi, this]
  ·simp [hi]
 ·intro i
  simp only [y7, (h i).2.1, A3, A4]
  by_cases hi : i < 4096
  ·have : i % 64 < 64 := by omega
   simp [hi, this]
  ·simp [hi]
 ·intro i
  simp only [y7, (h i).2.2.1, a6, A4]
  by_cases hi : i < 4096
  ·have : i / 64 < 64 := by omega
   by_cases h2 : i % 64 = 0 <;> simp [hi, this, h2]
  ·simp [hi]
theorem C58 (c : Bool) {a d : V5} (ha : Good a) (hd : Good d) : Good (M6 c a d) := by
 cases c
 ·apply b5
  ·intro i; simp only [i9, (ha i).1, (hd i).1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [i9, (ha i).2.1, (hd i).2.1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [i9, (ha i).2.2.1, (hd i).2.2.1]
   cases decide (i < 4096) <;> cases decide (i % 64 = 0) <;> simp
 ·apply b5
  ·intro i; simp only [b9, (ha i).1, (hd i).1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [b9, (ha i).2.1, (hd i).2.1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [b9, (ha i).2.2.1, (hd i).2.2.1]
   cases decide (i < 4096) <;> cases decide (i % 64 = 0) <;> simp
theorem Z0 {e : V5} (h : Good e) (i : Nat) : e.2.2.2.2.testBit i = true ↔
  i < 4096 ∧ e.1.testBit (i / 64) ≠ e.1.testBit (i % 64) := by
 rw [(h i).2.2.2]; simp [bne_iff_ne]
theorem g9 {e : V5} (h : Good e) (i : Nat) : (Nat.land e.2.1 e.2.2.2.2).testBit i = true ↔
  i < 4096 ∧ e.1.testBit (i / 64) = true ∧ e.1.testBit (i % 64) = false := by
 rw [i9, (h i).1, (h i).2.2.2]
 by_cases hi : i < 4096
 ·simp only [hi, decide_true, Bool.true_and, true_and]
  cases e.1.testBit (i / 64) <;> cases e.1.testBit (i % 64) <;> simp
 ·simp [hi]
theorem a47 {e : V5} (h : Good e) (i : Nat) : (Nat.land e.2.2.1 e.2.2.2.2).testBit i = true ↔
  i < 4096 ∧ e.1.testBit (i % 64) = true ∧ e.1.testBit (i / 64) = false := by
 rw [i9, (h i).2.1, (h i).2.2.2]
 by_cases hi : i < 4096
 ·simp only [hi, decide_true, Bool.true_and, true_and]
  cases e.1.testBit (i / 64) <;> cases e.1.testBit (i % 64) <;> simp
 ·simp [hi]
def acc : List V5 → Nat → Nat → Nat × Nat
 | [], B2, I7 => (B2, I7)
 | e :: l, B2, I7 => acc l (Nat.lor B2 e.2.2.2.2) (Nat.lor I7 (Nat.land B2 e.2.2.2.2))
theorem K80 (i : Nat) : ∀ (l : List V5) (B2 I7 : Nat), I7.testBit i = true → (acc l B2 I7).2.testBit i = true
 | [], _, _, h => h
 | _ :: l, _, _, h => K80 i l _ _ (by rw [b9, h]; rfl)
theorem q9 (i : Nat) : ∀ (l : List V5) (B2 I7 : Nat) (u : V5), B2.testBit i = true → u ∈ l →
    u.2.2.2.2.testBit i = true → (acc l B2 I7).2.testBit i = true
  | [], _, _, _, _, hu, _ => by simp at hu
  | v :: l, B2, I7, u, h1, hu, h2 => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact K80 i l _ _ (by rw [b9, i9, h1, h2]; simp)
    · exact q9 i l _ _ u (by rw [b9, h1]; rfl) hu h2
theorem M9 (i : Nat) : ∀ (l : List V5) (B2 I7 : Nat) (u v : V5), u ∈ l → v ∈ l → u ≠ v →
    u.2.2.2.2.testBit i = true → v.2.2.2.2.testBit i = true → (acc l B2 I7).2.testBit i = true
  | [], _, _, _, _, hu, _, _, _, _ => by simp at hu
  | w :: l, B2, I7, u, v, hu, hv, q6, h1, h2 => by
    rcases List.mem_cons.1 hu with rfl | hu'
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact absurd rfl q6
      · exact q9 i l _ _ v (by rw [b9, h1, Bool.or_true]) hv' h2
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact q9 i l _ _ u (by rw [b9, h2, Bool.or_true]) hu' h1
      · exact M9 i l _ _ u v hu' hv' q6 h1 h2
def nl : List V5 → Nat → Nat
 | [], a => a
 | e :: l, a => nl l (Nat.lor a (Nat.land e.2.1 e.2.2.2.2))
def J5 : List V5 → Nat → Nat
 | [], a => a
 | e :: l, a => J5 l (Nat.lor a (Nat.land e.2.2.1 e.2.2.2.2))
theorem u43 (i : Nat) : ∀ (l : List V5) (a : Nat), a.testBit i = true → (nl l a).testBit i = true
 | [], _, h => h
 | _ :: l, _, h => u43 i l _ (by rw [b9, h]; rfl)
theorem W9 (i : Nat) : ∀ (l : List V5) (a : Nat) (u : V5), u ∈ l →
    (Nat.land u.2.1 u.2.2.2.2).testBit i = true → (nl l a).testBit i = true
  | [], _, _, hu, _ => by simp at hu
  | v :: l, a, u, hu, h => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact u43 i l _ (by rw [b9, h, Bool.or_true])
    · exact W9 i l _ u hu h
theorem V15 (i : Nat) : ∀ (l : List V5) (a : Nat), a.testBit i = true → (J5 l a).testBit i = true
 | [], _, h => h
 | _ :: l, _, h => V15 i l _ (by rw [b9, h]; rfl)
theorem f58 (i : Nat) : ∀ (l : List V5) (a : Nat) (u : V5), u ∈ l →
    (Nat.land u.2.2.1 u.2.2.2.2).testBit i = true → (J5 l a).testBit i = true
  | [], _, _, hu, _ => by simp at hu
  | v :: l, a, u, hu, h => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact V15 i l _ (by rw [b9, h, Bool.or_true])
    · exact f58 i l _ u hu h
theorem q79 (i : Nat) (l : List V5) (h : (nl l 0).testBit i = false) (u : V5) (hu : u ∈ l) :
  (Nat.land u.2.1 u.2.2.2.2).testBit i = false := by
 cases e : (Nat.land u.2.1 u.2.2.2.2).testBit i
 ·rfl
 ·rw [W9 i l 0 u hu e] at h; exact absurd h Bool.noConfusion
theorem h39 (i : Nat) (l : List V5) (h : (J5 l 0).testBit i = false) (u : V5) (hu : u ∈ l) :
  (Nat.land u.2.2.1 u.2.2.2.2).testBit i = false := by
 cases e : (Nat.land u.2.2.1 u.2.2.2.2).testBit i
 ·rfl
 ·rw [f58 i l 0 u hu e] at h; exact absurd h Bool.noConfusion
theorem V9 {a b : Nat} (h : Nat.beq (Nat.land a b) a = false) : ∃ i, a.testBit i = true ∧ b.testBit i = false := by
 obtain ⟨i, hi⟩ := Nat.exists_testBit_ne_of_ne (Nat.ne_of_beq_eq_false h)
 refine ⟨i, ?_⟩
 rw [i9] at hi
 revert hi
 cases a.testBit i <;> cases b.testBit i <;> simp
def U72 (sh y : Nat) : Bool := !(Nat.beq y 0) && !(Nat.beq y sh)
def I2 (sh a : Nat) : Bool := U72 sh (Nat.land sh a)
theorem M4 {sh a : Nat} (h : I2 sh a = true) : ∃ p B5, sh.testBit p = true ∧ sh.testBit B5 = true ∧
  a.testBit p = true ∧ a.testBit B5 = false := by
 simp only [I2, U72, Bool.and_eq_true, Bool.not_eq_true'] at h
 obtain ⟨p, hp⟩ := Nat.exists_testBit_of_ne_zero (Nat.ne_of_beq_eq_false h.1)
 obtain ⟨B5, F9⟩ := Nat.exists_testBit_ne_of_ne (Nat.ne_of_beq_eq_false h.2)
 rw [i9] at hp F9
 refine ⟨p, B5, ?_⟩
 revert hp F9
 cases sh.testBit p <;> cases a.testBit p <;> cases sh.testBit B5 <;> cases a.testBit B5 <;> simp
def I9 (u I7 : Nat) : Nat := Nat.land (D8 (Nat.xor u (Nat.land u I7))) R0
def X4 (TD e : V5) (I7 : Nat) : Nat := I9 (Nat.land TD.2.2.2.2 e.2.2.2.2) I7
def P4 (sh a b : Nat) : Bool := I2 sh a || I2 sh b
def pr (p B5 : V5 × Nat) : Bool := P4 (Nat.land p.2 B5.2) p.1.2.2.2.1 B5.1.2.2.2.1
def F2 (TD : V5) (p : V5 × Nat) : Bool :=
 I2 (Nat.land p.2 TD.2.2.2.1) p.1.2.2.2.1 || I2 (Nat.land p.2 (Nat.xor TD.2.2.2.1 R0)) p.1.2.2.2.1
def O4 {α : Type} : List α → Nat → List α
 | [], _ => []
 | w :: l, m => cond (Nat.beq (Nat.land m 1) 1) (w :: O4 l (Nat.shiftRight m 1)) (O4 l (Nat.shiftRight m 1))
theorem G4 {α : Type} : ∀ (l : List α) (m : Nat), (O4 l m).Sublist l
  | [], _ => List.Sublist.slnil
  | w :: l, m => by
    simp only [O4]
    cases Nat.beq (Nat.land m 1) 1
    · exact (G4 l _).cons w
    · exact (G4 l _).cons_cons w
def t8 {α : Type} (f : α → α → Bool) : List α → Bool
 | [] => true
 | p :: l => l.all (f p) && t8 f l
theorem Y0 {α : Type} (f : α → α → Bool) : ∀ (L : List α), t8 f L = true → ∀ p ∈ L, ∀ B5 ∈ L, p ≠ B5 →
    f p B5 = true ∨ f B5 p = true
  | [], _, p, hp, _, _, _ => by simp at hp
  | p0 :: l, h, p, hp, B5, F9, J9 => by
    simp only [t8, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases List.mem_cons.1 hp with e1 | hp1 <;> rcases List.mem_cons.1 F9 with e2 | hp2
    · exact (J9 (by rw [e1, e2])).elim
    · rw [e1]; exact Or.inl (h1 B5 hp2)
    · rw [e2]; exact Or.inr (h1 p hp1)
    · exact Y0 f l h2 p hp1 B5 hp2 J9
def u61 (TD : V5) (L : List V5) (b : Nat) (β : Bool) (C : List (V5 × Nat)) : Bool :=
 Nat.blt (b + 2) (L.length + C.length + b0 β) && t8 pr C && (!β || C.all (F2 TD))
def g7 (TD : V5) (L : List V5) (b : Nat) (β : Bool) (m : Nat) : Bool :=
 u61 TD L b β ((O4 L m).map (fun e => (e, X4 TD e (acc L 0 0).2)))
def V3 (TD : V5) (B2 : Nat) : Bool := !(Nat.beq (Nat.land TD.2.2.2.2 B2) TD.2.2.2.2)
def x4 (I3 m22 : Nat) : Bool := !(Nat.beq (Nat.land I3 m22) I3)
def D6 (TD : V5) (L : List V5) (t : Nat) : Bool :=
 Nat.beq t 0 && x4 (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0)
def X49 (GE X : Nat) : Nat := Nat.land (D8 (Nat.land GE (M8 X))) R0
def K9 (LE Y : Nat) : Nat := Nat.land (r44 (Nat.land LE (y8 Y))) k4
def g3 (LE GE k6 NT E : Nat) : Nat := K9 LE (Nat.land (X49 GE (Nat.land E k6)) NT)
def S3 (LE GE k6 NT : Nat) : Nat → Nat → Nat
 | 0, E => E
 | n + 1, E => S3 LE GE k6 NT n (g3 LE GE k6 NT E)
def i90 (LE GE k6 NT t : Nat) : Bool := !(Nat.beq (S3 LE GE k6 NT (2 ^ t) k4) 0)
def N5 (TD : V5) (L : List V5) (t : Nat) : Bool :=
 i90 (Nat.xor J4 (nl L 0)) (Nat.xor J4 (J5 L 0)) TD.1 (Nat.xor TD.2.2.2.1 R0) t
def G3 (L : List V5) (b : Nat) : Bool := Nat.blt (b + 1) L.length
section g87
variable {T : Nat} {TD : V5} {L : List V5}
theorem t3 {v : Nat} (h : v ∈ (L.map Prod.fst).toFinset) : ∃ e ∈ L, e.1 = v := by
 rw [List.mem_toFinset, List.mem_map] at h; exact h
theorem y1 (r9 : TD.1 = T) (X2 : Good TD) (hL : ∀ e ∈ L, Good e) {e : V5} (he : e ∈ L) {p : Nat}
  (h : (X4 TD e (acc L 0 0).2).testBit p = true) :
  p < 4096 ∧ p % 64 = 0 ∧ ∀ hp : p / 64 < 64, J0 N4 (q0 T) (L.map Prod.fst).toFinset e.1 ⟨p / 64, hp⟩ := by
 unfold X4 I9 at h
 simp only [i9, a6, Bool.and_eq_true, decide_eq_true_eq] at h
 obtain ⟨h1, hp1, hp2⟩ := h
 refine ⟨hp1, hp2, fun hp => ?_⟩
 obtain ⟨j, hj, E4⟩ := (H6 _ _).1 h1
 simp only [y7, i9] at E4
 have e1 : (p + j) / 64 = p / 64 := by omega
 have e2 : (p + j) % 64 = j := by omega
 have hu : TD.2.2.2.2.testBit (p + j) = true ∧ e.2.2.2.2.testBit (p + j) = true ∧
   (acc L 0 0).2.testBit (p + j) = false := by
  revert E4
  cases TD.2.2.2.2.testBit (p + j) <;> cases e.2.2.2.2.testBit (p + j) <;>
   cases (acc L 0 0).2.testBit (p + j) <;> simp
 obtain ⟨w9, s7, d4⟩ := hu
 rw [Z0 X2, e1, e2, r9] at w9
 have z3 := (Z0 (hL e he) _).1 s7
 rw [e1, e2] at z3
 refine ⟨⟨j, hj⟩, w9.2, z3.2, fun v hv f7 => ?_⟩
 obtain ⟨e', A8, rfl⟩ := t3 hv
 show e'.1.testBit (p / 64) = e'.1.testBit j
 by_contra J9
 have U8 : e'.2.2.2.2.testBit (p + j) = true := by
  rw [Z0 (hL e' A8), e1, e2]; exact ⟨w9.1, J9⟩
 have Z9 : e' ≠ e := fun T9 => f7 (by rw [T9])
 rw [M9 (p + j) L 0 0 e' e A8 he Z9 U8 s7] at d4
 exact Bool.noConfusion d4
theorem P5 (r9 : TD.1 = T) (X2 : Good TD) (hL : ∀ e ∈ L, Good e) {e e' : V5} (he : e ∈ L) (A8 : e' ∈ L)
    (J9 : e.1 ≠ e'.1) (h : pr (e, X4 TD e (acc L 0 0).2) (e', X4 TD e' (acc L 0 0).2) = true) :
    F3 N4 (q0 T) (L.map Prod.fst).toFinset e.1 e'.1 := by
  have key : ∀ f : V5, Good f → I2 (Nat.land (X4 TD e (acc L 0 0).2) (X4 TD e' (acc L 0 0).2)) f.2.2.2.1 = true →
      ∃ x y : Fin 64, J0 N4 (q0 T) (L.map Prod.fst).toFinset e.1 x ∧
        J0 N4 (q0 T) (L.map Prod.fst).toFinset e'.1 x ∧
        J0 N4 (q0 T) (L.map Prod.fst).toFinset e.1 y ∧
        J0 N4 (q0 T) (L.map Prod.fst).toFinset e'.1 y ∧ f.1.testBit x.val ≠ f.1.testBit y.val := by
    intro f hf hv
    obtain ⟨p, B5, h1, h2, U8, k1⟩ := M4 hv
    rw [i9, Bool.and_eq_true] at h1 h2
    obtain ⟨B7, S4, A9⟩ := y1 r9 X2 hL he h1.1
    obtain ⟨-, -, m0⟩ := y1 r9 X2 hL A8 h1.2
    obtain ⟨B2, I7, W1⟩ := y1 r9 X2 hL he h2.1
    obtain ⟨-, -, D7⟩ := y1 r9 X2 hL A8 h2.2
    have N9 : p / 64 < 64 := by omega
    have K6 : B5 / 64 < 64 := by omega
    rw [(hf p).2.2.1] at U8
    rw [(hf B5).2.2.1] at k1
    simp only [B7, S4, B2, I7, decide_true, Bool.true_and] at U8 k1
    refine ⟨⟨p / 64, N9⟩, ⟨B5 / 64, K6⟩, A9 N9, m0 N9, W1 K6, D7 K6, ?_⟩
    show f.1.testBit (p / 64) ≠ f.1.testBit (B5 / 64)
    rw [U8, k1]; exact Bool.noConfusion
  unfold pr P4 at h
  dsimp only at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨x, y, s1, s2, k7, y9, hd⟩ := key e (hL e he) h
    exact ⟨J9, x, y, s1, s2, k7, y9, Or.inl hd⟩
  · obtain ⟨x, y, s1, s2, k7, y9, hd⟩ := key e' (hL e' A8) h
    exact ⟨J9, x, y, s1, s2, k7, y9, Or.inr hd⟩
theorem J48 (r9 : TD.1 = T) (X2 : Good TD) (hL : ∀ e ∈ L, Good e) {e : V5} (he : e ∈ L)
  (h : F2 TD (e, X4 TD e (acc L 0 0).2) = true) : S7 N4 (q0 T) (L.map Prod.fst).toFinset e.1 := by
 unfold F2 at h
 dsimp only at h
 rw [Bool.or_eq_true] at h
 rcases h with h | h
 ·obtain ⟨p, B5, h1, h2, U8, k1⟩ := M4 h
  rw [i9, Bool.and_eq_true] at h1 h2
  obtain ⟨B7, S4, A9⟩ := y1 r9 X2 hL he h1.1
  obtain ⟨B2, I7, W1⟩ := y1 r9 X2 hL he h2.1
  have N9 : p / 64 < 64 := by omega
  have K6 : B5 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [(X2 p).2.2.1] at t1
  rw [(X2 B5).2.2.1] at t2
  rw [(hL e he p).2.2.1] at U8
  rw [(hL e he B5).2.2.1] at k1
  simp only [B7, S4, B2, I7, decide_true, Bool.true_and, r9] at U8 k1 t1 t2
  refine ⟨⟨p / 64, N9⟩, ⟨B5 / 64, K6⟩, A9 N9, W1 K6, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (B5 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (B5 / 64)
   rw [U8, k1]; exact Bool.noConfusion
 ·obtain ⟨p, B5, h1, h2, U8, k1⟩ := M4 h
  rw [i9, Bool.and_eq_true] at h1 h2
  obtain ⟨B7, S4, A9⟩ := y1 r9 X2 hL he h1.1
  obtain ⟨B2, I7, W1⟩ := y1 r9 X2 hL he h2.1
  have N9 : p / 64 < 64 := by omega
  have K6 : B5 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [y7, (X2 p).2.2.1, a6] at t1
  rw [y7, (X2 B5).2.2.1, a6] at t2
  rw [(hL e he p).2.2.1] at U8
  rw [(hL e he B5).2.2.1] at k1
  simp only [B7, S4, B2, I7, decide_true, Bool.true_and, r9, Bool.xor_true, Bool.not_eq_true'] at U8 k1 t1 t2
  refine ⟨⟨p / 64, N9⟩, ⟨B5 / 64, K6⟩, A9 N9, W1 K6, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (B5 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (B5 / 64)
   rw [U8, k1]; exact Bool.noConfusion
theorem r5 (ok : Nat → Prop) (t : Nat) (r9 : TD.1 = T) (X2 : Good TD) (hL : ∀ e ∈ L, Good e)
  (M1 : (L.map Prod.fst).Nodup) {b : Nat} {β : Bool} {m : Nat} (h : g7 TD L b β m = true) :
  ¬ i1 N4 ok T (L.map Prod.fst).toFinset b t := by
 intro V0
 have m7 := x7 N4 (q0 T) ok T (fun _ => rfl) V0
 unfold g7 u61 at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨⟨V1, U4⟩, O5⟩ := h
 have T2 := G4 L m
 have Q1 : ((O4 L m).map Prod.fst).Nodup := M1.sublist (T2.map Prod.fst)
 have S8 : ∀ i ∈ ((O4 L m).map Prod.fst).toFinset, ∃ e ∈ O4 L m, e.1 = i := by
  intro i hi; rw [List.mem_toFinset, List.mem_map] at hi; exact hi
 have W2 : n7 N4 (q0 T) (L.map Prod.fst).toFinset ((O4 L m).map Prod.fst).toFinset β := by
  refine ⟨fun w hw => ?_, ?_, ?_⟩
  ·obtain ⟨e, he, rfl⟩ := S8 w hw
   exact List.mem_toFinset.2 (List.mem_map_of_mem (T2.subset he))
  ·intro i hi j hj hij
   obtain ⟨R8, u0, rfl⟩ := S8 i hi
   obtain ⟨b6, X3, rfl⟩ := S8 j hj
   have J9 : (R8, X4 TD R8 (acc L 0 0).2) ≠ (b6, X4 TD b6 (acc L 0 0).2) :=
    fun T9 => hij (by rw [(Prod.mk.inj T9).1])
   rcases Y0 pr _ U4 _ (List.mem_map_of_mem (f := fun e => (e, X4 TD e (acc L 0 0).2)) u0)
    _ (List.mem_map_of_mem (f := fun e => (e, X4 TD e (acc L 0 0).2)) X3) J9 with h1 | h1
   ·exact P5 r9 X2 hL (T2.subset u0) (T2.subset X3) hij h1
   ·exact S66 N4 (q0 T) (P5 r9 X2 hL (T2.subset X3) (T2.subset u0) (Ne.symm hij) h1)
  ·intro hb i hi
   obtain ⟨R8, u0, rfl⟩ := S8 i hi
   rw [hb] at O5
   simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at O5
   exact J48 r9 X2 hL (T2.subset u0)
    (O5 _ (List.mem_map_of_mem (f := fun e => (e, X4 TD e (acc L 0 0).2)) u0))
 have h1 := m7.2 _ β W2
 rw [List.toFinset_card_of_nodup M1, List.toFinset_card_of_nodup Q1, List.length_map, List.length_map] at h1
 have h2 : b + 2 < L.length + ((O4 L m).map (fun e => (e, X4 TD e (acc L 0 0).2))).length + b0 β := by
  rw [← Nat.blt_eq]; exact V1
 rw [List.length_map] at h2
 omega
theorem U5 (ok : Nat → Prop) (b t : Nat) (r9 : TD.1 = T) (X2 : Good TD) (hL : ∀ e ∈ L, Good e)
  (h : D6 TD L t = true) : ¬ i1 N4 ok T (L.map Prod.fst).toFinset b t := by
 intro V0
 unfold D6 x4 at h
 rw [Bool.and_eq_true, Bool.not_eq_true'] at h
 obtain ⟨m8, h⟩ := h
 have Y43 : t = 0 := Nat.eq_of_beq_eq_true m8
 subst Y43
 have hm := q25 N4 (q0 T) ok T (fun _ => rfl) V0
 obtain ⟨i, h1, h2⟩ := V9 h
 obtain ⟨C3, O0, l31⟩ := (g9 X2 i).1 h1
 rw [r9] at O0 l31
 obtain ⟨w, hw, L4, r62⟩ := hm ⟨i / 64, by omega⟩ ⟨i % 64, by omega⟩ O0 l31
 obtain ⟨e, he, rfl⟩ := t3 hw
 have U8 := (g9 (hL e he) i).2 ⟨C3, L4, r62⟩
 rw [W9 i L 0 e he U8] at h2
 exact Bool.noConfusion h2
theorem p36 (hL : ∀ e ∈ L, Good e) {i x y : Nat} (hi : i < 4096) (hx : i / 64 = x) (hy : i % 64 = y)
  (R2 : x < 64) (R3 : y < 64) (h : (Nat.xor J4 (nl L 0)).testBit i = true) :
  Le N4 (L.map Prod.fst).toFinset ⟨x, R2⟩ ⟨y, R3⟩ := by
 subst hx hy
 rw [y7, A3] at h
 simp only [hi, decide_true, Bool.true_xor, Bool.not_eq_true'] at h
 intro w hw h1
 obtain ⟨e, he, rfl⟩ := t3 hw
 have T9 := q79 i L h e he
 show e.1.testBit (i % 64) = true
 cases e2 : e.1.testBit (i % 64)
 ·rw [(g9 (hL e he) i).2 ⟨hi, h1, e2⟩] at T9; exact absurd T9 Bool.noConfusion
 ·rfl
theorem V18 (hL : ∀ e ∈ L, Good e) {i x y : Nat} (hi : i < 4096) (hx : i / 64 = x) (hy : i % 64 = y)
  (R2 : x < 64) (R3 : y < 64) (h : (Nat.xor J4 (J5 L 0)).testBit i = true) :
  Le N4 (L.map Prod.fst).toFinset ⟨y, R3⟩ ⟨x, R2⟩ := by
 subst hx hy
 rw [y7, A3] at h
 simp only [hi, decide_true, Bool.true_xor, Bool.not_eq_true'] at h
 intro w hw h1
 obtain ⟨e, he, rfl⟩ := t3 hw
 have T9 := h39 i L h e he
 show e.1.testBit (i / 64) = true
 cases e2 : e.1.testBit (i / 64)
 ·rw [(a47 (hL e he) i).2 ⟨hi, h1, e2⟩] at T9; exact absurd T9 Bool.noConfusion
 ·rfl
def Inv (L : List V5) (T E j : Nat) : Prop :=
  (∀ i, 64 ≤ i → E.testBit i = false) ∧
    ∀ r (V0 : r < 64), E.testBit r = true → U1 N4 (q0 T) (L.map Prod.fst).toFinset j ⟨r, V0⟩
theorem S39 (r9 : TD.1 = T) (X2 : Good TD) (hL : ∀ e ∈ L, Good e) {E j : Nat} (n58 : Inv L T E j) :
  Inv L T (g3 (Nat.xor J4 (nl L 0)) (Nat.xor J4 (J5 L 0)) TD.1 (Nat.xor TD.2.2.2.1 R0) E) (j + 1) := by
 refine ⟨fun i hi => ?_, fun r V0 h => ?_⟩
 ·unfold g3 K9
  rw [i9, A4]
  simp only [show ¬ i < 64 by omega, decide_false, Bool.and_false]
 unfold g3 K9 at h
 rw [i9, Bool.and_eq_true] at h
 obtain ⟨o6, w6, M17⟩ := (u37 _ _).1 h.1
 rw [i9, Bool.and_eq_true] at M17
 obtain ⟨p28, g12⟩ := M17
 have Z65 : r + 64 * o6 < 4096 := by omega
 have M36 := p36 hL Z65 (show (r + 64 * o6) / 64 = o6 by omega) (show (r + 64 * o6) % 64 = r by omega) w6 V0 p28
 obtain ⟨o7, q19, k80, j71⟩ := (N77 _ _).1 g12
 rw [i9, Bool.and_eq_true] at j71
 obtain ⟨w1, E85⟩ := j71
 rw [y7, (X2 _).2.2.1, a6] at E85
 have x36 : decide (r + 64 * o6 - o7 < 4096) = true ∧ decide ((r + 64 * o6 - o7) % 64 = 0) = true ∧
   TD.1.testBit ((r + 64 * o6 - o7) / 64) = false := by
  revert E85
  cases decide (r + 64 * o6 - o7 < 4096) <;> cases decide ((r + 64 * o6 - o7) % 64 = 0) <;>
   cases TD.1.testBit ((r + 64 * o6 - o7) / 64) <;> simp
 obtain ⟨g48, j30, F8⟩ := x36
 have o51 := of_decide_eq_true g48
 have B20 := of_decide_eq_true j30
 have R8 : r + 64 * o6 - o7 = 64 * o6 := by omega
 rw [R8] at w1 F8
 rw [show 64 * o6 / 64 = o6 by omega, r9] at F8
 unfold X49 at w1
 rw [i9, Bool.and_eq_true] at w1
 obtain ⟨I98, -⟩ := w1
 obtain ⟨p, hp, hP⟩ := (H6 _ _).1 I98
 rw [i9, Bool.and_eq_true] at hP
 obtain ⟨i20, E4⟩ := hP
 have u89 : 64 * o6 + p < 4096 := by omega
 have Q74 := V18 hL u89 (show (64 * o6 + p) / 64 = o6 by omega) (show (64 * o6 + p) % 64 = p by omega) w6 hp i20
 obtain ⟨k, hk, n98, b85⟩ := (J39 _ _).1 E4
 rw [i9, Bool.and_eq_true] at b85
 obtain ⟨Q9, K0⟩ := b85
 have V1 : 64 * o6 + p - 64 * k < 64 := by
  by_contra hc
  rw [n58.1 _ (by omega)] at Q9
  exact Bool.noConfusion Q9
 rw [show 64 * o6 + p - 64 * k = p by omega] at Q9 K0
 rw [r9] at K0
 exact ⟨⟨p, hp⟩, ⟨o6, w6⟩, n58.2 p hp Q9, K0, Q74, F8, M36⟩
theorem v17 (r9 : TD.1 = T) (X2 : Good TD) (hL : ∀ e ∈ L, Good e) :
    ∀ (n : Nat) {E j : Nat}, Inv L T E j →
      Inv L T (S3 (Nat.xor J4 (nl L 0)) (Nat.xor J4 (J5 L 0)) TD.1 (Nat.xor TD.2.2.2.1 R0) n E) (j + n)
  | 0, _, _, h => h
  | n + 1, E, j, h => by
    have := v17 r9 X2 hL n (S39 r9 X2 hL h)
    rw [show j + 1 + n = j + (n + 1) by omega] at this
    exact this
theorem h52 (ok : Nat → Prop) (b t : Nat) (r9 : TD.1 = T) (X2 : Good TD) (hL : ∀ e ∈ L, Good e)
  (h : N5 TD L t = true) : ¬ i1 N4 ok T (L.map Prod.fst).toFinset b t := by
 intro k3
 have hI : Inv L T k4 0 := ⟨fun i hi => by rw [A4]; exact decide_eq_false (by omega), fun _ _ _ => trivial⟩
 have A2 := v17 r9 X2 hL (2 ^ t) hI
 rw [Nat.zero_add] at A2
 unfold N5 i90 at h
 rw [Bool.not_eq_true'] at h
 obtain ⟨r, f9⟩ := Nat.exists_testBit_of_ne_zero (Nat.ne_of_beq_eq_false h)
 have V0 : r < 64 := by
  by_contra hc
  rw [A2.1 r (by omega)] at f9
  exact Bool.noConfusion f9
 exact i76 N4 (q0 T) ok T (fun _ => rfl) k3 ⟨r, V0⟩ (A2.2 r V0 f9)
theorem a4 (ok : Nat → Prop) (b t : Nat) (M1 : (L.map Prod.fst).Nodup)
    (h : G3 L b = true) : ¬ i1 N4 ok T (L.map Prod.fst).toFinset b t := by
  intro V0
  have m7 := x7 N4 (q0 T) ok T (fun _ => rfl) V0
  have W2 : n7 N4 (q0 T) (L.map Prod.fst).toFinset ∅ true :=
    ⟨Finset.empty_subset _, fun i hi => absurd hi (Finset.notMem_empty i),
      fun _ i hi => absurd hi (Finset.notMem_empty i)⟩
  have h1 := m7.2 ∅ true W2
  rw [List.toFinset_card_of_nodup M1, List.length_map, Finset.card_empty] at h1
  unfold G3 at h
  rw [Nat.blt_eq] at h
  simp only [b0] at h1
  omega
end g87
end S5
namespace V7
def q5 : Nat := 2 ^ 64 - 1
theorem g6 (p : Nat) : q5.testBit p = decide (p < 64) := Nat.testBit_two_pow_sub_one 64 p
theorem z1 : q5 < 2 ^ 64 := by unfold q5; omega
theorem V86 (a : Nat) (ha : a < 2 ^ 64) : q5 ^^^ a < 2 ^ 64 := Nat.xor_lt_two_pow z1 ha
theorem G8 (y : Nat) (hy : y < 2 ^ 64) : y &&& q5 = y := by
 unfold q5; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hy]
def bitsOf : List Bool → Nat
 | [] => 0
 | b :: l => cond b 1 0 + 2 * bitsOf l
theorem m61 : ∀ (l : List Bool) (n : Nat), (bitsOf l).testBit n = l.getD n false
  | [], n => by simp [bitsOf]
  | b :: l, 0 => by
      have h : (cond b 1 0 + 2 * bitsOf l) % 2 = cond b 1 0 := by cases b <;> simp only [cond] <;> omega
      simp only [bitsOf, Nat.testBit_zero, h, List.getD_cons_zero]
      cases b <;> rfl
  | b :: l, n + 1 => by
      have h : (cond b 1 0 + 2 * bitsOf l) / 2 = bitsOf l := by cases b <;> simp only [cond] <;> omega
      rw [bitsOf, Nat.testBit_succ, h, List.getD_cons_succ, m61 l n]
theorem p14 : ∀ (l : List Bool), bitsOf l < 2 ^ l.length
  | [] => by simp [bitsOf]
  | b :: l => by
      have := p14 l
      rw [bitsOf, List.length_cons, Nat.pow_succ]
      generalize 2 ^ l.length = m at *
      cases b <;> simp only [cond] <;> omega
theorem getD_eq (l : List Bool) (n : Nat) : l.getD n false = (l[n]?).getD false := by
 rw [List.getD_eq_getElem?_getD]
def X5 (i : Nat) : Nat := ((List.range 64).filter (fun p => p.testBit i)).foldr (fun p acc => acc ||| (1 <<< p)) 0
def Q0 : List Nat := (List.range 6).map X5
theorem Y56 : ∀ i < 6, X5 i = bitsOf ((List.range 64).map (fun p => p.testBit i)) := by
 decide +kernel
theorem H90 (i : Nat) (hi : i < 6) : X5 i < 2 ^ 64 := by
 rw [Y56 i hi]
 have := p14 ((List.range 64).map (fun p => p.testBit i))
 simpa using this
theorem d33 (i : Nat) (hi : i < 6) (p : Nat) (hp : p < 64) : (X5 i).testBit p = p.testBit i := by
 rw [Y56 i hi, m61, getD_eq, List.getElem?_map, List.getElem?_range hp]; rfl
theorem p8 : ∀ v ∈ Q0, v < 2 ^ 64 := by
 intro v hv
 simp only [Q0, List.mem_map, List.mem_range] at hv
 obtain ⟨i, hi, rfl⟩ := hv
 exact H90 i hi
open PEqualNP.CircuitLowerBounds in
def B8 : GateOp → List Nat → Nat
 | GateOp.and, xs => xs.foldr (fun x y => x &&& y) q5
 | GateOp.or, xs => xs.foldr (fun x y => x ||| y) 0
 | GateOp.not, xs => q5 ^^^ xs.headD 0
 | _, _ => 0
open PEqualNP.CircuitLowerBounds in
def S2 (w : List Nat) (g : Gate) : List Nat := w ++ [B8 g.op (g.inputs.map fun i => w.getD i 0)]
open PEqualNP.CircuitLowerBounds in
def S0 (Y6 : List Gate) : List Nat := Y6.foldl S2 Q0
open PEqualNP.CircuitLowerBounds in
def u6 (op : GateOp) : Prop := op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not
def z2 (p : Nat) : List Bool := List.ofFn (fun i : Fin 6 => p.testBit i)
theorem B84 : ∀ p < 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => p.testBit i) = p := by
 simp only [PEqualNP.MetaComplexity.tableIndex, Fin.sum_univ_six]
 decide +kernel
theorem f11 (p : Nat) (hp : p < 64) : ∀ xs : List Nat,
    (xs.foldr (fun x y => x &&& y) q5).testBit p = (xs.map fun v => v.testBit p).all id
  | [] => by simp [g6, hp]
  | x :: xs => by
      rw [List.foldr_cons, Nat.testBit_and, f11 p hp xs]; simp
theorem x25 (p : Nat) : ∀ xs : List Nat,
    (xs.foldr (fun x y => x ||| y) 0).testBit p = (xs.map fun v => v.testBit p).any id
  | [] => by simp
  | x :: xs => by
      rw [List.foldr_cons, Nat.testBit_or, x25 p xs]; simp
open PEqualNP.CircuitLowerBounds in
theorem C86 (op : GateOp) (H7 : u6 op) (xs : List Nat) (p : Nat) (hp : p < 64) :
  (B8 op xs).testBit p = op.eval (xs.map fun v => v.testBit p) := by
 rcases H7 with rfl | rfl | rfl
 ·exact f11 p hp xs
 ·exact x25 p xs
 ·show (q5 ^^^ xs.headD 0).testBit p = !((xs.map fun v => v.testBit p).headD false)
  rw [Nat.testBit_xor, g6, decide_eq_true hp]
  cases xs <;> simp
theorem g13 : ∀ xs : List Nat, xs.foldr (fun x y => x &&& y) q5 < 2 ^ 64
 | [] => z1
 | x :: xs => Nat.and_lt_two_pow x (g13 xs)
theorem G47 : ∀ xs : List Nat, (∀ v ∈ xs, v < 2 ^ 64) → xs.foldr (fun x y => x ||| y) 0 < 2 ^ 64
 | [], _ => by decide
 | x :: xs, h => Nat.or_lt_two_pow (h x (by simp)) (G47 xs (fun v hv => h v (by simp [hv])))
open PEqualNP.CircuitLowerBounds in
theorem p3 (op : GateOp) (xs : List Nat) (h : ∀ v ∈ xs, v < 2 ^ 64) : B8 op xs < 2 ^ 64 := by
  cases op with
  | and => exact g13 xs
  | or => exact G47 xs h
  | not =>
    apply V86
    cases xs with
    | nil => show 0 < 2 ^ 64; decide
    | cons x xs => exact h x (by simp)
  | mod m => show 0 < 2 ^ 64; decide
  | maj => show 0 < 2 ^ 64; decide
theorem T6 (w : List Nat) (p i : Nat) : (w.getD i 0).testBit p = (w.map fun v => v.testBit p).getD i false := by
 rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
 cases w[i]? <;> simp
theorem Y3 (w : List Nat) (hw : ∀ v ∈ w, v < 2 ^ 64) (i : Nat) : w.getD i 0 < 2 ^ 64 := by
 rw [List.getD_eq_getElem?_getD]
 cases h : w[i]? with
 | none => show 0 < 2 ^ 64; decide
 | some v => exact hw v (List.mem_of_getElem? h)
open PEqualNP.CircuitLowerBounds in
theorem d0 (p : Nat) (hp : p < 64) : ∀ (Y6 : List Gate) (w : List Nat) (w' : List Bool),
    (∀ g ∈ Y6, u6 g.op) → w.map (fun v => v.testBit p) = w' → (∀ v ∈ w, v < 2 ^ 64) →
    (Y6.foldl S2 w).map (fun v => v.testBit p) =
      Y6.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w' ∧
    ∀ v ∈ Y6.foldl S2 w, v < 2 ^ 64
  | [], w, w', _, h, p5 => ⟨h, p5⟩
  | g :: Y6, w, w', H7, h, p5 => by
      rw [List.foldl_cons, List.foldl_cons]
      apply d0 p hp Y6
      · exact fun g' hg' => H7 g' (by simp [hg'])
      · rw [S2, List.map_append, h, List.map_cons, List.map_nil,
          C86 g.op (H7 g (by simp)) _ p hp, List.map_map]
        congr 3
        apply List.map_congr_left
        intro i _
        simp only [Function.comp, T6, h]
      · intro v hv
        rw [S2, List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact p5 v hv
        · apply p3
          intro x hx
          simp only [List.mem_map] at hx
          obtain ⟨i, _, rfl⟩ := hx
          exact Y3 w p5 i
theorem C84 (p : Nat) (hp : p < 64) : Q0.map (fun v => v.testBit p) = z2 p := by
 simp only [Q0, List.map_map, z2]
 have : ∀ i ∈ List.range 6, ((fun v : Nat => v.testBit p) ∘ X5) i = p.testBit i := by
  intro i hi; exact d33 i (List.mem_range.mp hi) p hp
 rw [List.map_congr_left this]
 rfl
theorem W4 (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : ∀ p < 64, x.testBit p = y.testBit p) :
  x = y := by
 apply Nat.eq_of_testBit_eq
 intro p
 rcases Nat.lt_or_ge p 64 with hp | hp
 ·exact h p hp
 ·rw [Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hp)),
   Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hp))]
open PEqualNP.CircuitLowerBounds in
theorem U15 (T s : Nat) (r9 : T < 2 ^ 64)
    (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x => T.testBit (PEqualNP.MetaComplexity.tableIndex x)) s) :
    ∃ (Y6 : List Gate) (o : Nat), (∀ g ∈ Y6, u6 g.op ∧ g.inputs.length ≤ 2) ∧ Y6.length ≤ s ∧
      (S0 Y6).getD o 0 = T ∧ ∀ v ∈ S0 Y6, v < 2 ^ 64 := by
  obtain ⟨C, X9, b8, C5⟩ := h
  have H7 : ∀ g ∈ C.gates, u6 g.op := by
    intro g hg
    have := (X9 g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact this
  have V1 := (d0 0 (by decide) C.gates Q0 _ H7 rfl p8).2
  refine ⟨C.gates, C.output, fun g hg => ⟨H7 g hg, (X9 g hg).2⟩, b8, ?_, V1⟩
  apply W4 _ _ (Y3 _ V1 _) r9
  intro p hp
  have hw := (d0 p hp C.gates Q0 (z2 p) H7 (C84 p hp) p8).1
  have he : C.eval (z2 p) = T.testBit (PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => p.testBit i)) :=
    C5 (fun i : Fin 6 => p.testBit i)
  rw [B84 p hp] at he
  rw [← he, T6]
  show _ = (C.wires (z2 p)).getD C.output false
  unfold Circuit.wires
  rw [← hw]
abbrev L5 := PEqualNP.CircuitLowerBounds.GateOp × List Nat
def m2 (g : L5) : Nat := B8 g.1 g.2
def R7 (L : List L5) : List Nat := L.map m2
def U3 : List Nat → List L5 → Prop
 | _, [] => True
 | A, g :: L => (∀ x ∈ g.2, x ∈ A ∨ x = 0 ∨ x = q5) ∧ U3 (A ++ [m2 g]) L
open PEqualNP.CircuitLowerBounds in
def Z4 : List Nat → List Gate → List L5
 | _, [] => []
 | w, g :: Y6 => (g.op, g.inputs.map fun i => w.getD i 0) :: Z4 (S2 w g) Y6
open PEqualNP.CircuitLowerBounds in
theorem O1 : ∀ (Y6 : List Gate) (w : List Nat),
    U3 w (Z4 w Y6) ∧ w ++ R7 (Z4 w Y6) = Y6.foldl S2 w ∧ (Z4 w Y6).length = Y6.length ∧
    ∀ g ∈ Z4 w Y6, ∃ V6 ∈ Y6, g.1 = V6.op ∧ g.2.length = V6.inputs.length
  | [], w => ⟨trivial, by simp [R7, Z4], rfl, by simp [Z4]⟩
  | g :: Y6, w => by
      obtain ⟨h1, h2, U8, k1⟩ := O1 Y6 (S2 w g)
      refine ⟨⟨?_, h1⟩, ?_, by simp [Z4, U8], ?_⟩
      · intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨i, _, rfl⟩ := hx
        rw [List.getD_eq_getElem?_getD]
        cases h : w[i]? with
        | none => exact Or.inr (Or.inl rfl)
        | some v => exact Or.inl (List.mem_of_getElem? h)
      · rw [List.foldl_cons, ← h2, Z4, R7, List.map_cons, S2]
        simp [R7, m2]
      · intro g' hg'
        simp only [Z4, List.mem_cons] at hg'
        rcases hg' with rfl | hg'
        · exact ⟨g, by simp, rfl, by simp⟩
        · obtain ⟨V6, l8, e1, e2⟩ := k1 g' hg'
          exact ⟨V6, by simp [l8], e1, e2⟩
theorem f92 (T : Nat) (l4 : T ≠ 0)
    (Y6 : List PEqualNP.CircuitLowerBounds.Gate) (o : Nat)
    (hg : ∀ g ∈ Y6, u6 g.op ∧ g.inputs.length ≤ 2) (H9 : (S0 Y6).getD o 0 = T) :
    ∃ L : List L5, U3 Q0 L ∧ L.length = Y6.length ∧ (∀ g ∈ L, u6 g.1 ∧ g.2.length ≤ 2) ∧
      T ∈ Q0 ++ R7 L := by
  obtain ⟨h1, h2, U8, k1⟩ := O1 Y6 Q0
  refine ⟨Z4 Q0 Y6, h1, U8, ?_, ?_⟩
  · intro g hg'
    obtain ⟨V6, l8, e1, e2⟩ := k1 g hg'
    rw [e1, e2]; exact hg V6 l8
  · rw [h2]
    rw [S0, List.getD_eq_getElem?_getD] at H9
    cases h : (Y6.foldl S2 Q0)[o]? with
    | none => rw [h] at H9; exact absurd H9.symm l4
    | some v => rw [h] at H9; subst H9; exact List.mem_of_getElem? h
open PEqualNP.CircuitLowerBounds in
def X8 : List Nat → List L5 → Prop
  | _, [] => True
  | A, g :: L => m2 g ∉ A ∧ (m2 g ≠ 0 ∧ m2 g ≠ q5) ∧
      ((∃ x y, (g.1 = GateOp.and ∨ g.1 = GateOp.or) ∧ g.2 = [x, y] ∧ x ∈ A ∧ y ∈ A ∧ x ≠ y ∧ x ≠ q5 ^^^ y) ∨
       (∃ x, g.1 = GateOp.not ∧ g.2 = [x] ∧ x ∈ A)) ∧
      (L = [] ∨ ∃ g' ∈ L, m2 g ∈ g'.2) ∧ X8 (A ++ [m2 g]) L
def d1 (C : List Nat) (u : Nat) : Prop := u ∈ C ∨ u = 0 ∨ u = q5
open PEqualNP.CircuitLowerBounds in
def P6 : L5 → L5
 | (GateOp.not, xs) => (GateOp.not, [xs.headD 0])
 | g => g
def Q4 (C : List Nat) (u : Nat) : Bool := decide (u ∈ C) || u == 0 || u == q5
def z7 (T u : Nat) (R : List L5) : Bool := (R.isEmpty && u == T) || R.any (fun g' => decide (u ∈ g'.2))
def Q6 (T : Nat) : List Nat → List L5 → List L5
  | _, [] => []
  | C, g :: L =>
    if Q4 C (m2 g) then Q6 T C L
    else if z7 T (m2 g) (Q6 T (C ++ [m2 g]) L) then P6 g :: Q6 T (C ++ [m2 g]) L
    else Q6 T (C ++ [m2 g]) L
theorem L6 (T : Nat) (C : List Nat) (g : L5) (L : List L5) : Q6 T C (g :: L) =
  if Q4 C (m2 g) then Q6 T C L
  else if z7 T (m2 g) (Q6 T (C ++ [m2 g]) L) then P6 g :: Q6 T (C ++ [m2 g]) L
  else Q6 T (C ++ [m2 g]) L := rfl
theorem Z3 (C : List Nat) (u : Nat) : Q4 C u = true ↔ d1 C u := by
 simp [Q4, d1, or_assoc]
theorem r7 (T u : Nat) (R : List L5) : z7 T u R = true ↔ (R = [] ∧ u = T) ∨ ∃ g' ∈ R, u ∈ g'.2 := by
 simp [z7, List.any_eq_true]
open PEqualNP.CircuitLowerBounds in
theorem z0 (g : L5) : m2 (P6 g) = m2 g := by
 obtain ⟨o, l⟩ := g
 cases o <;> rfl
theorem w4 (T : Nat) : ∀ (L : List L5) (C : List Nat), (Q6 T C L).length ≤ L.length
  | [], _ => by simp [Q6]
  | g :: L, C => by
      rw [L6]
      have h1 := w4 T L C
      have h2 := w4 T L (C ++ [m2 g])
      split
      · simp; omega
      · split
        · simp; omega
        · simp; omega
theorem p4 (T : Nat) : ∀ (L : List L5) (C : List Nat), Q6 T C L ≠ [] →
    (R7 (Q6 T C L)).getLast? = some T
  | [], _, h => absurd rfl h
  | g :: L, C, h => by
      rw [L6] at h ⊢
      split
      · rw [if_pos (by assumption)] at h; exact p4 T L C h
      · rw [if_neg (by assumption)] at h
        split
        · rename_i hk
          rw [r7] at hk
          cases k3 : Q6 T (C ++ [m2 g]) L with
          | nil =>
            rw [k3] at hk
            rcases hk with ⟨_, hu⟩ | ⟨g', hg', _⟩
            · simp [R7, z0, hu]
            · simp at hg'
          | cons x78 R =>
            have := p4 T L (C ++ [m2 g]) (by rw [k3]; simp)
            rw [k3] at this
            simpa [R7, List.getLast?_cons_cons] using this
        · rw [if_neg (by assumption)] at h; exact p4 T L _ h
theorem f52 {C : List Nat} {x : Nat} (u : Nat) (h : d1 C x) : d1 (C ++ [u]) x := by
 rcases h with h | h | h
 ·exact Or.inl (List.mem_append_left _ h)
 ·exact Or.inr (Or.inl h)
 ·exact Or.inr (Or.inr h)
theorem Q5 {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) {x : Nat} (h : d1 C x) : x < 2 ^ 64 := by
 rcases h with h | rfl | rfl
 ·exact hC x h
 ·exact Nat.two_pow_pos 64
 ·exact z1
theorem u5 (T : Nat) (y0 : T ≠ 0) (Y8 : T ≠ q5) : ∀ (L : List L5) (C D : List Nat), U3 D L →
    (∀ x ∈ D, d1 C x) → T ∈ D ++ R7 L → Q6 T C L = [] → T ∈ C
  | [], C, D, _, hD, r9, _ => by
      simp [R7] at r9
      rcases hD T r9 with h | h | h
      · exact h
      · exact absurd h y0
      · exact absurd h Y8
  | g :: L, C, D, ⟨_, hw⟩, hD, r9, h => by
      have x71 : T ∈ (D ++ [m2 g]) ++ R7 L := by simpa [R7] using r9
      rw [L6] at h
      split at h
      · rename_i hd
        rw [Z3] at hd
        apply u5 T y0 Y8 L C _ hw _ x71 h
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hD x hx
        · rw [List.mem_singleton] at hx; subst hx; exact hd
      · split at h
        · cases h
        · rename_i hk
          have hC := u5 T y0 Y8 L (C ++ [m2 g]) _ hw (fun x hx => by
            rcases List.mem_append.mp hx with hx | hx
            · exact f52 _ (hD x hx)
            · rw [List.mem_singleton] at hx; subst hx; exact Or.inl (List.mem_append_right _ (by simp))) x71 h
          rcases List.mem_append.mp hC with hC | hC
          · exact hC
          · rw [List.mem_singleton] at hC
            exact absurd ((r7 _ _ _).mpr (Or.inl ⟨h, hC.symm⟩)) hk
theorem t7 (y : Nat) (hy : y < 2 ^ 64) (p : Nat) (hp : 64 ≤ p) : y.testBit p = false :=
 Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hp))
theorem t87 (y : Nat) (hy : y < 2 ^ 64) : q5 &&& y = y := by
 rw [Nat.and_comm]; exact G8 y hy
theorem C31 (y : Nat) (hy : y < 2 ^ 64) : q5 ||| y = q5 := by
 apply Nat.eq_of_testBit_eq; intro p
 rw [Nat.testBit_or, g6]
 rcases Nat.lt_or_ge p 64 with h | h
 ·simp [h]
 ·simp [Nat.not_lt.mpr h, t7 y hy p h]
theorem q88 (y : Nat) (hy : y < 2 ^ 64) : (q5 ^^^ y) &&& y = 0 := by
 apply Nat.eq_of_testBit_eq; intro p
 rw [Nat.testBit_and, Nat.testBit_xor, g6, Nat.zero_testBit]
 rcases Nat.lt_or_ge p 64 with h | h
 ·cases y.testBit p <;> simp [h]
 ·simp [Nat.not_lt.mpr h, t7 y hy p h]
theorem m24 (y : Nat) (hy : y < 2 ^ 64) : (q5 ^^^ y) ||| y = q5 := by
 apply Nat.eq_of_testBit_eq; intro p
 rw [Nat.testBit_or, Nat.testBit_xor, g6]
 rcases Nat.lt_or_ge p 64 with h | h
 ·cases y.testBit p <;> simp [h]
 ·simp [Nat.not_lt.mpr h, t7 y hy p h]
theorem w30 {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) (x y : Nat) (hx : d1 C x) (hy : d1 C y)
  (hu : ¬ d1 C (x &&& y)) : x ∈ C ∧ y ∈ C ∧ x ≠ y ∧ x ≠ q5 ^^^ y := by
 have e9 := Q5 hC hx
 have y4 := Q5 hC hy
 refine ⟨?_, ?_, ?_, ?_⟩
 ·rcases hx with h | rfl | rfl
  ·exact h
  ·exact absurd (Or.inr (Or.inl (Nat.zero_and y))) hu
  ·exact absurd (by rw [t87 y y4]; exact hy) hu
 ·rcases hy with h | rfl | rfl
  ·exact h
  ·exact absurd (Or.inr (Or.inl (Nat.and_zero x))) hu
  ·exact absurd (by rw [G8 x e9]; exact hx) hu
 ·rintro rfl; exact hu (by rw [Nat.and_self]; exact hx)
 ·intro e; subst e; exact hu (Or.inr (Or.inl (q88 y y4)))
theorem s14 {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) (x y : Nat) (hx : d1 C x) (hy : d1 C y)
  (hu : ¬ d1 C (x ||| y)) : x ∈ C ∧ y ∈ C ∧ x ≠ y ∧ x ≠ q5 ^^^ y := by
 have e9 := Q5 hC hx
 have y4 := Q5 hC hy
 refine ⟨?_, ?_, ?_, ?_⟩
 ·rcases hx with h | rfl | rfl
  ·exact h
  ·exact absurd (by rw [Nat.zero_or]; exact hy) hu
  ·exact absurd (Or.inr (Or.inr (C31 y y4))) hu
 ·rcases hy with h | rfl | rfl
  ·exact h
  ·exact absurd (by rw [Nat.or_zero]; exact hx) hu
  ·exact absurd (Or.inr (Or.inr (by rw [Nat.or_comm]; exact C31 x e9))) hu
 ·rintro rfl; exact hu (by rw [Nat.or_self]; exact hx)
 ·intro e; subst e; exact hu (Or.inr (Or.inr (m24 y y4)))
theorem N12 {C : List Nat} (x : Nat) (hx : d1 C x) (hu : ¬ d1 C (q5 ^^^ x)) : x ∈ C := by
 rcases hx with h | rfl | rfl
 ·exact h
 ·exact absurd (Or.inr (Or.inr (Nat.xor_zero q5))) hu
 ·exact absurd (Or.inr (Or.inl (Nat.xor_self q5))) hu
open PEqualNP.CircuitLowerBounds in
theorem shape {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) (g : L5) (H7 : u6 g.1) (p5 : g.2.length ≤ 2)
    (B4 : ∀ x ∈ g.2, d1 C x) (hu : ¬ d1 C (m2 g)) :
    (∃ x y, ((P6 g).1 = GateOp.and ∨ (P6 g).1 = GateOp.or) ∧ (P6 g).2 = [x, y] ∧ x ∈ C ∧ y ∈ C ∧
      x ≠ y ∧ x ≠ q5 ^^^ y) ∨ (∃ x, (P6 g).1 = GateOp.not ∧ (P6 g).2 = [x] ∧ x ∈ C) := by
  obtain ⟨o, l⟩ := g
  simp only at H7 p5 B4
  rcases H7 with rfl | rfl | rfl
  · rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
    · exact absurd (Or.inr (Or.inr rfl)) hu
    · exfalso; apply hu
      show d1 C (x &&& q5)
      rw [G8 x (Q5 hC (B4 x (by simp)))]; exact B4 x (by simp)
    · left
      have e : m2 (GateOp.and, [x, y]) = x &&& y := by
        show x &&& (y &&& q5) = x &&& y
        rw [G8 y (Q5 hC (B4 y (by simp)))]
      rw [e] at hu
      exact ⟨x, y, Or.inl rfl, rfl, w30 hC x y (B4 x (by simp)) (B4 y (by simp)) hu⟩
    · simp at p5
  · rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
    · exact absurd (Or.inr (Or.inl rfl)) hu
    · exfalso; apply hu
      show d1 C (x ||| 0)
      rw [Nat.or_zero]; exact B4 x (by simp)
    · left
      have e : m2 (GateOp.or, [x, y]) = x ||| y := by
        show x ||| (y ||| 0) = x ||| y
        rw [Nat.or_zero]
      rw [e] at hu
      exact ⟨x, y, Or.inr rfl, rfl, s14 hC x y (B4 x (by simp)) (B4 y (by simp)) hu⟩
    · simp at p5
  · right
    refine ⟨l.headD 0, rfl, rfl, N12 _ ?_ hu⟩
    cases l with
    | nil => exact Or.inr (Or.inl rfl)
    | cons x l => exact B4 x (by simp)
theorem N1 (T : Nat) : ∀ (L : List L5) (C D B : List Nat), U3 D L → (∀ x ∈ D, d1 C x) →
    (∀ g ∈ L, u6 g.1 ∧ g.2.length ≤ 2) → (∀ v ∈ C, v < 2 ^ 64) → (∀ x ∈ B, x ∈ C) →
    (∀ x ∈ C, (∃ g ∈ Q6 T C L, x ∈ g.2) → x ∈ B) → X8 B (Q6 T C L)
  | [], _, _, _, _, _, _, _, _, _ => trivial
  | g :: L, C, D, B, ⟨L4, hw⟩, hD, hg, hC, F7, m7 => by
      have B4 : ∀ x ∈ g.2, d1 C x := by
        intro x hx
        rcases L4 x hx with h | h | h
        · exact hD x h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have x6 : ∀ g' ∈ L, u6 g'.1 ∧ g'.2.length ≤ 2 := fun g' hg' => hg g' (by simp [hg'])
      rw [L6] at m7 ⊢
      split
      · rename_i hd
        rw [if_pos hd] at m7
        rw [Z3] at hd
        apply N1 T L C _ B hw _ x6 hC F7 m7
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hD x hx
        · rw [List.mem_singleton] at hx; subst hx; exact hd
      · rename_i hd
        rw [if_neg hd] at m7
        have O8 : ¬ d1 C (m2 g) := fun h => hd ((Z3 _ _).mpr h)
        have F85 : ∀ x ∈ D ++ [m2 g], d1 (C ++ [m2 g]) x := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact f52 _ (hD x hx)
          · rw [List.mem_singleton] at hx; subst hx; exact Or.inl (List.mem_append_right _ (by simp))
        have O7 : ∀ v ∈ C ++ [m2 g], v < 2 ^ 64 := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact hC v hv
          · rw [List.mem_singleton] at hv; subst hv
            exact p3 _ _ (fun x hx => Q5 hC (B4 x hx))
        split
        · rename_i hk
          rw [if_pos hk] at m7
          rw [r7] at hk
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [z0]; exact fun h => O8 (Or.inl (F7 _ h))
          · rw [z0]; exact ⟨fun h => O8 (Or.inr (Or.inl h)), fun h => O8 (Or.inr (Or.inr h))⟩
          · have R1 : ∀ x ∈ (P6 g).2, x ∈ C → x ∈ B := fun x hx d67 =>
              m7 x d67 ⟨P6 g, List.mem_cons_self .., hx⟩
            rcases shape hC g (hg g (by simp)).1 (hg g (by simp)).2 B4 O8 with
              ⟨x, y, H7, h2, hx, hy, L0, hc⟩ | ⟨x, H7, h2, hx⟩
            · exact Or.inl ⟨x, y, H7, h2, R1 x (by simp [h2]) hx, R1 y (by simp [h2]) hy, L0, hc⟩
            · exact Or.inr ⟨x, H7, h2, R1 x (by simp [h2]) hx⟩
          · rw [z0]
            rcases hk with ⟨h, _⟩ | h
            · exact Or.inl h
            · exact Or.inr h
          · rw [z0]
            apply N1 T L (C ++ [m2 g]) _ (B ++ [m2 g]) hw F85 x6 O7
            · intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact List.mem_append_left _ (F7 x hx)
              · exact List.mem_append_right _ hx
            · intro x hx V0
              rcases List.mem_append.mp hx with hx | hx
              · obtain ⟨g', hg', I67⟩ := V0
                exact List.mem_append_left _ (m7 x hx ⟨g', List.mem_cons_of_mem _ hg', I67⟩)
              · exact List.mem_append_right _ hx
        · rename_i hk
          rw [if_neg hk] at m7
          apply N1 T L (C ++ [m2 g]) _ B hw F85 x6 O7
          · intro x hx; exact List.mem_append_left _ (F7 x hx)
          · intro x hx V0
            rcases List.mem_append.mp hx with hx | hx
            · exact m7 x hx V0
            · rw [List.mem_singleton] at hx; subst hx
              exact absurd ((r7 _ _ _).mpr (Or.inr V0)) hk
theorem normalize (T : Nat) (l4 : T ≠ 0 ∧ T ≠ 2 ^ 64 - 1) (L : List L5) (j5 : U3 Q0 L)
    (hg : ∀ g ∈ L, u6 g.1 ∧ g.2.length ≤ 2) (r9 : T ∈ Q0 ++ R7 L) :
    ∃ x9 : List L5, X8 Q0 x9 ∧ x9.length ≤ L.length ∧
      ((x9 = [] ∧ T ∈ Q0) ∨ (R7 x9).getLast? = some T) := by
  have z4 : ∀ x ∈ Q0, d1 Q0 x := fun x hx => Or.inl hx
  refine ⟨Q6 T Q0 L, N1 T L Q0 Q0 Q0 j5 z4 hg p8 (fun x hx => hx) (fun x hx _ => hx),
    w4 T L Q0, ?_⟩
  by_cases he : Q6 T Q0 L = []
  · exact Or.inl ⟨he, u5 T l4.1 l4.2 L Q0 Q0 j5 z4 r9 he⟩
  · exact Or.inr (p4 T L Q0 he)
end V7
namespace V7
open A5
def r4 (w : Nat) : Prop := w < 2 ^ 64 ∧ w ≠ 0 ∧ w ≠ k4
abbrev v3 (T : Nat) (S : List Nat) (b t : Nat) : Prop := i1 N4 r4 T S.toFinset b t
section F36
variable {W P : Type} [DecidableEq W] (ev : W → P → Bool) (ok : W → Prop) (B1 : W)
theorem l2 (b t : Nat) : i1 ev ok B1 {B1} b t := fun _ i3 => i3.1 b t
theorem U6 {S S' : Finset W} {b t : Nat} (hs : L7 ev ok S S') (h : i1 ev ok B1 S' b t) :
  i1 ev ok B1 S b (t + 1) := fun Q i3 => i3.2.1 S S' b t hs (h Q i3)
theorem x2 {S S' : Finset W} {b t : Nat} (hs : G6 ev ok S S') (h : i1 ev ok B1 S' b t) :
  i1 ev ok B1 S (b + 1) t := fun Q i3 => i3.2.2 S S' b t hs (h Q i3)
theorem j20 {S : Finset W} {b t : Nat} (h : i1 ev ok B1 S b t) :
  ∀ b', b ≤ b' → i1 ev ok B1 S b' t := by
 refine h (fun S b t => ∀ b', b ≤ b' → i1 ev ok B1 S b' t) ⟨?_, ?_, ?_⟩
 ·intro b t b' _
  exact l2 ev ok B1 b' t
 ·intro S S' b t hs i3 b' hb
  exact U6 ev ok B1 hs (i3 b' hb)
 ·intro S S' b t hs i3 b' hb
  obtain ⟨T7, rfl⟩ : ∃ T7, b' = T7 + 1 := ⟨b' - 1, by omega⟩
  exact x2 ev ok B1 hs (i3 T7 (by omega))
theorem p65 {S : Finset W} {b t : Nat} (h : i1 ev ok B1 S b t) :
    S = {B1} ∨ (∃ t' S', t = t' + 1 ∧ L7 ev ok S S' ∧ i1 ev ok B1 S' b t') ∨
      (∃ b' S', b = b' + 1 ∧ G6 ev ok S S' ∧ i1 ev ok B1 S' b' t) := by
  refine (h (fun S b t => (S = {B1} ∨ (∃ t' S', t = t' + 1 ∧ L7 ev ok S S' ∧ i1 ev ok B1 S' b t') ∨
      (∃ b' S', b = b' + 1 ∧ G6 ev ok S S' ∧ i1 ev ok B1 S' b' t)) ∧ i1 ev ok B1 S b t)
    ⟨?_, ?_, ?_⟩).1
  · intro b t
    exact ⟨Or.inl rfl, l2 ev ok B1 b t⟩
  · intro S S' b t hs i3
    exact ⟨Or.inr (Or.inl ⟨t, S', rfl, hs, i3.2⟩), U6 ev ok B1 hs i3.2⟩
  · intro S S' b t hs i3
    exact ⟨Or.inr (Or.inr ⟨b, S', rfl, hs, i3.2⟩), x2 ev ok B1 hs i3.2⟩
end F36
def w8 (T : Nat) (L : List L5) (v : Nat) : Bool := L.any (fun g => decide (v ∈ g.2)) || v == T
open PEqualNP.CircuitLowerBounds in
def z6 (g : L5) : Bool :=
 match g.1 with
 | GateOp.not => true
 | _ => false
def F6 : List L5 → Nat
 | [] => 0
 | g :: L => cond (z6 g) 1 0 + F6 L
def z9 : List L5 → Nat
 | [] => 0
 | g :: L => cond (z6 g) 0 1 + z9 L
theorem x8 : ∀ L : List L5, z9 L + F6 L = L.length
  | [] => rfl
  | g :: L => by
      have := x8 L
      simp only [z9, F6, List.length_cons]
      cases z6 g <;> simp only [cond] <;> omega
theorem a5 (T : Nat) (g : L5) (L : List L5) (v : Nat) :
  w8 T (g :: L) v = (decide (v ∈ g.2) || w8 T L v) := by
 simp only [w8, List.any_cons, Bool.or_assoc]
theorem D54 : k4 = q5 := by rw [F5]; rfl
theorem H84 (T : Nat) (L : List L5) (A : List Nat) (x y u : Nat) (o : PEqualNP.CircuitLowerBounds.GateOp)
    (hu : w8 T L u = true) :
    ((A ++ [u]).filter (w8 T L)).toFinset =
      insert u (K4 (w8 T L y) y (K4 (w8 T L x) x (A.filter (w8 T ((o, [x, y]) :: L))).toFinset)) := by
  ext v
  simp only [Finset.mem_insert, b1, List.mem_toFinset, List.mem_filter, List.mem_append,
    List.mem_singleton]
  rw [a5]
  constructor
  · rintro ⟨hv | rfl, h⟩
    · exact Or.inr ⟨⟨⟨hv, by rw [h, Bool.or_true]⟩, fun e => e ▸ h⟩, fun e => e ▸ h⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨⟨⟨hv, h1⟩, h2⟩, U8⟩)
    · exact ⟨Or.inr rfl, hu⟩
    · refine ⟨Or.inl hv, ?_⟩
      by_cases ex : v = x
      · subst ex; exact h2 rfl
      · by_cases H71 : v = y
        · subst H71; exact U8 rfl
        · have e : decide (v ∈ [x, y]) = false := by simp [ex, H71]
          rw [e, Bool.false_or] at h1
          exact h1
theorem i16 (T : Nat) (L : List L5) (A : List Nat) (x u : Nat) (o : PEqualNP.CircuitLowerBounds.GateOp)
    (hu : w8 T L u = true) :
    ((A ++ [u]).filter (w8 T L)).toFinset =
      insert u (K4 (w8 T L x) x (A.filter (w8 T ((o, [x]) :: L))).toFinset) := by
  ext v
  simp only [Finset.mem_insert, b1, List.mem_toFinset, List.mem_filter, List.mem_append,
    List.mem_singleton]
  rw [a5]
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
theorem z5 (T : Nat) (L : List L5) (A : List Nat) (o : PEqualNP.CircuitLowerBounds.GateOp) (l : List Nat)
  (x : Nat) (hx : x ∈ A) (e9 : x ∈ l) : x ∈ (A.filter (w8 T ((o, l) :: L))).toFinset := by
 rw [List.mem_toFinset, List.mem_filter, a5]
 exact ⟨hx, by simp [e9]⟩
theorem last_cons (T : Nat) (g : L5) (L : List L5) (h : (R7 (g :: L)).getLast? = some T) :
  (L = [] ∧ m2 g = T) ∨ (R7 L).getLast? = some T := by
 cases L with
 | nil => left; simpa [R7] using h
 | cons g' L => right; simpa [R7, List.getLast?_cons_cons] using h
theorem r6 (T : Nat) : ∀ (L : List L5) (A : List Nat), X8 A L → (∀ v ∈ A, v < 2 ^ 64) →
    ((L = [] ∧ T ∈ A) ∨ (R7 L).getLast? = some T) →
    i1 N4 r4 T (A.filter (w8 T L)).toFinset (z9 L) (F6 L)
  | [], A, _, _, p5 => by
      have r9 : T ∈ A := by
        rcases p5 with ⟨_, h⟩ | h
        · exact h
        · simp [R7] at h
      have e : (A.filter (w8 T [])).toFinset = {T} := by
        ext v
        simp only [List.mem_toFinset, List.mem_filter, Finset.mem_singleton, w8, List.any_nil, Bool.false_or,
          beq_iff_eq]
        constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨r9, rfl⟩
      rw [e]
      exact l2 N4 r4 T _ _
  | g :: L, A, ⟨n25, ⟨T9, hm⟩, z68, w12, M41⟩, z4, p5 => by
      have B75 : (L = [] ∧ m2 g = T) ∨ (R7 L).getLast? = some T := by
        rcases p5 with ⟨h, _⟩ | h
        · exact absurd h (List.cons_ne_nil _ _)
        · exact last_cons T g L h
      have hu : w8 T L (m2 g) = true := by
        rcases w12 with h | ⟨g', hg', hv⟩
        · rcases B75 with ⟨_, e⟩ | h'
          · simp [w8, e]
          · subst h; simp [R7] at h'
        · simp only [w8, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
          exact Or.inl ⟨g', hg', hv⟩
      have hlast : (L = [] ∧ T ∈ A ++ [m2 g]) ∨ (R7 L).getLast? = some T := by
        rcases B75 with ⟨h, e⟩ | h
        · exact Or.inl ⟨h, by rw [e]; simp⟩
        · exact Or.inr h
      obtain ⟨o, l⟩ := g
      have W5 : ∀ (V1 : m2 (o, l) < 2 ^ 64), r4 (m2 (o, l)) := fun V1 =>
        ⟨V1, T9, by rw [D54]; exact hm⟩
      rcases z68 with ⟨x, y, u4, O18, hx, hy, L0, _⟩ | ⟨x, u4, F11, hx⟩
      · simp only at u4 O18
        subst O18
        have V1 : m2 (o, [x, y]) < 2 ^ 64 := p3 _ _ (by
          intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl
          · exact z4 _ hx
          · exact z4 _ hy)
        have T4 : ∀ v ∈ A ++ [m2 (o, [x, y])], v < 2 ^ 64 := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact z4 v hv
          · rw [List.mem_singleton] at hv; rw [hv]; exact V1
        have i4 := r6 T L (A ++ [m2 (o, [x, y])]) M41 T4 hlast
        rw [H84 T L A x y _ o hu] at i4
        have i0 : z9 ((o, [x, y]) :: L) = z9 L + 1 := by
          rcases u4 with rfl | rfl <;> simp only [z9, z6, cond] <;> omega
        have q8 : F6 ((o, [x, y]) :: L) = F6 L := by
          rcases u4 with rfl | rfl <;> simp only [F6, z6, cond] <;> omega
        rw [i0, q8]
        have A6 : m2 (o, [x, y]) ∉ (A.filter (w8 T ((o, [x, y]) :: L))).toFinset := by
          rw [List.mem_toFinset, List.mem_filter]
          exact fun h => n25 h.1
        rcases u4 with rfl | rfl
        · refine x2 N4 r4 T ⟨x, y, _, false, _, _, z5 T L A _ _ x hx (by simp),
            z5 T L A _ _ y hy (by simp), L0, A6, W5 V1, ?_, rfl⟩ i4
          intro i
          show (x &&& (y &&& q5)).testBit i.val = (x.testBit i.val && y.testBit i.val)
          rw [Nat.testBit_and, Nat.testBit_and, g6, decide_eq_true i.isLt, Bool.and_true]
        · refine x2 N4 r4 T ⟨x, y, _, true, _, _, z5 T L A _ _ x hx (by simp),
            z5 T L A _ _ y hy (by simp), L0, A6, W5 V1, ?_, rfl⟩ i4
          intro i
          show (x ||| (y ||| 0)).testBit i.val = (x.testBit i.val || y.testBit i.val)
          rw [Nat.or_zero, Nat.testBit_or]
      · simp only at u4 F11
        subst F11
        subst u4
        have V1 : m2 (PEqualNP.CircuitLowerBounds.GateOp.not, [x]) < 2 ^ 64 := V86 x (z4 x hx)
        have T4 : ∀ v ∈ A ++ [m2 (PEqualNP.CircuitLowerBounds.GateOp.not, [x])], v < 2 ^ 64 := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact z4 v hv
          · rw [List.mem_singleton] at hv; rw [hv]; exact V1
        have i4 := r6 T L _ M41 T4 hlast
        rw [i16 T L A x _ _ hu] at i4
        have i0 : z9 ((PEqualNP.CircuitLowerBounds.GateOp.not, [x]) :: L) = z9 L := by
          simp only [z9, z6, cond]; omega
        have q8 : F6 ((PEqualNP.CircuitLowerBounds.GateOp.not, [x]) :: L) = F6 L + 1 := by
          simp only [F6, z6, cond]; omega
        rw [i0, q8]
        have A6 : m2 (PEqualNP.CircuitLowerBounds.GateOp.not, [x]) ∉
            (A.filter (w8 T ((PEqualNP.CircuitLowerBounds.GateOp.not, [x]) :: L))).toFinset := by
          rw [List.mem_toFinset, List.mem_filter]
          exact fun h => n25 h.1
        refine U6 N4 r4 T ⟨x, _, _, z5 T L A _ _ x hx (by simp), A6, W5 V1, ?_, rfl⟩ i4
        intro i
        show (q5 ^^^ x).testBit i.val = !x.testBit i.val
        rw [Nat.testBit_xor, g6, decide_eq_true i.isLt]
        cases x.testBit i.val <;> rfl
end V7
namespace V7
open A5
def M5 (S : List Nat) (g : Nat) : Bool := S.any (fun v => v == g) || g == 0 || g == k4
def W7 (k : Bool) (w : Nat) (S : List Nat) : List Nat := cond k S (S.filter (fun v => v != w))
def u7 (c : Bool) (a d : Nat) : Nat := cond c (a ||| d) (a &&& d)
def m9 (S : List Nat) (a : Nat) : List (List Nat) :=
 cond (M5 S (a ^^^ k4)) [] [W7 false a S ++ [a ^^^ k4], S ++ [a ^^^ k4]]
def m6 (S : List Nat) : List (List Nat) := S.flatMap (m9 S)
def pairs : List Nat → List (Nat × Nat)
 | [] => []
 | a :: l => l.map (fun d => (a, d)) ++ pairs l
def T8 (S : List Nat) (a d g : Nat) : List (List Nat) :=
 [false, true].flatMap (fun l0 => [false, true].map (fun R4 => W7 l0 d (W7 R4 a S) ++ [g]))
def E5 (S : List Nat) (a d : Nat) (c : Bool) : List (List Nat) :=
 cond (M5 S (u7 c a d)) [] (T8 S a d (u7 c a d))
def K1 (S : List Nat) : List (List Nat) :=
 (pairs S).flatMap (fun p => E5 S p.1 p.2 false ++ E5 S p.1 p.2 true)
def Q8 (S : List Nat) (b t : Nat) : List (List Nat × Nat × Nat) :=
  (match t with
    | 0 => []
    | t' + 1 => (m6 S).map (fun c => (c, b, t'))) ++
  (match b with
    | 0 => []
    | b' + 1 => (K1 S).map (fun c => (c, b', t)))
theorem a79 {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : ∀ i : Fin 64, x.testBit i.val = y.testBit i.val) :
  x = y := W4 x y hx hy (fun p hp => h ⟨p, hp⟩)
theorem i53 : k4 < 2 ^ 64 := by rw [D54]; exact z1
theorem l75 {S : List Nat} {g : Nat} (hg : g ∉ S) (T9 : g ≠ 0) (hm : g ≠ k4) : M5 S g = false := by
 cases hb : M5 S g
 ·rfl
 ·exfalso
  simp only [M5, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hb
  rcases hb with (⟨v, hv, rfl⟩ | h) | h
  ·exact hg hv
  ·exact T9 h
  ·exact hm h
theorem j9 (k : Bool) (w : Nat) (S : List Nat) : (W7 k w S).toFinset = K4 k w S.toFinset := by
 cases k
 ·ext v
  simp only [W7, K4, cond, List.mem_toFinset, List.mem_filter, Finset.mem_erase, bne_iff_ne, ne_eq]
  exact and_comm
 ·rfl
theorem E3 (l : List Nat) (z : Nat) : (l ++ [z]).toFinset = insert z l.toFinset := by
 ext v
 simp [or_comm]
theorem h35 (R4 l0 : Bool) (a d : Nat) (X : Finset Nat) : K4 R4 a (K4 l0 d X) = K4 l0 d (K4 R4 a X) := by
 ext v
 simp only [b1]
 constructor <;> rintro ⟨⟨h1, h2⟩, U8⟩ <;> exact ⟨⟨h1, U8⟩, h2⟩
theorem V99 : ∀ (S : List Nat) (a d : Nat), a ∈ S → d ∈ S → a ≠ d → (a, d) ∈ pairs S ∨ (d, a) ∈ pairs S
  | [], _, _, ha, _, _ => by simp at ha
  | x :: l, a, d, ha, hd, j4 => by
      simp only [pairs, List.mem_append, List.mem_map, Prod.mk.injEq]
      rcases List.mem_cons.1 ha with rfl | ha'
      · rcases List.mem_cons.1 hd with rfl | hd'
        · exact absurd rfl j4
        · exact Or.inl (Or.inl ⟨d, hd', rfl, rfl⟩)
      · rcases List.mem_cons.1 hd with rfl | hd'
        · exact Or.inr (Or.inl ⟨a, ha', rfl, rfl⟩)
        · rcases V99 l a d ha' hd' j4 with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h)
theorem U77 (c : Bool) (a d i : Nat) : (u7 c a d).testBit i = G9 c (a.testBit i) (d.testBit i) := by
 cases c
 ·simp only [u7, G9, cond, Nat.testBit_and]
 ·simp only [u7, G9, cond, Nat.testBit_or]
theorem G65 (c : Bool) {a d : Nat} (ha : a < 2 ^ 64) (hd : d < 2 ^ 64) : u7 c a d < 2 ^ 64 := by
 cases c
 ·exact Nat.and_lt_two_pow a hd
 ·exact Nat.or_lt_two_pow ha hd
theorem e51 (c : Bool) (a d : Nat) : u7 c a d = u7 c d a := by
 cases c
 ·exact Nat.and_comm a d
 ·exact Nat.or_comm a d
theorem A72 (S : List Nat) (a d g : Nat) (R4 l0 : Bool) : W7 l0 d (W7 R4 a S) ++ [g] ∈ T8 S a d g := by
 cases R4 <;> cases l0 <;> simp [T8]
theorem y92 {S : List Nat} (u8 : ∀ w ∈ S, w < 2 ^ 64) {S' : Finset Nat}
  (h : L7 N4 r4 S.toFinset S') : ∃ c ∈ m6 S, c.toFinset = S' := by
 obtain ⟨a, z, k, ha, W8, W5, C5, rfl⟩ := h
 have ha' := List.mem_toFinset.1 ha
 have N81 := u8 a ha'
 have j82 : z = a ^^^ k4 := by
  apply a79 W5.1 (Nat.xor_lt_two_pow N81 i53)
  intro i
  have := C5 i
  simp only [N4] at this
  rw [this, Nat.testBit_xor, A4, decide_eq_true i.isLt]
  cases a.testBit i.val <;> rfl
 subst j82
 have hb := l75 (S := S) (fun h => W8 (List.mem_toFinset.2 h)) W5.2.1 W5.2.2
 refine ⟨W7 k a S ++ [a ^^^ k4], List.mem_flatMap.2 ⟨a, ha', ?_⟩, ?_⟩
 ·unfold m9
  rw [hb]
  cases k <;> simp [W7]
 ·rw [E3, j9]
theorem l71 {S : List Nat} (u8 : ∀ w ∈ S, w < 2 ^ 64) {S' : Finset Nat}
  (h : G6 N4 r4 S.toFinset S') : ∃ c ∈ K1 S, c.toFinset = S' := by
 obtain ⟨a, d, g, c, R4, l0, ha, hd, j4, hg, W5, C5, rfl⟩ := h
 have ha' := List.mem_toFinset.1 ha
 have hd' := List.mem_toFinset.1 hd
 have K81 : g = u7 c a d := by
  apply a79 W5.1 (G65 c (u8 a ha') (u8 d hd'))
  intro i
  have := C5 i
  simp only [N4] at this
  rw [this, U77]
 subst K81
 have hb := l75 (S := S) (fun h => hg (List.mem_toFinset.2 h)) W5.2.1 W5.2.2
 have hc : ∀ (x y : Nat), u7 c x y = u7 c a d → M5 S (u7 c x y) = false →
   ∀ R4 l0, W7 l0 y (W7 R4 x S) ++ [u7 c a d] ∈ E5 S x y false ++ E5 S x y true := by
  intro x y e s80 R4 l0
  cases c
  ·apply List.mem_append_left
   unfold E5
   rw [s80, ← e]
   exact A72 S x y _ R4 l0
  ·apply List.mem_append_right
   unfold E5
   rw [s80, ← e]
   exact A72 S x y _ R4 l0
 rcases V99 S a d ha' hd' j4 with hp | hp
 ·refine ⟨W7 l0 d (W7 R4 a S) ++ [u7 c a d], List.mem_flatMap.2 ⟨(a, d), hp, hc a d rfl hb R4 l0⟩, ?_⟩
  rw [E3, j9, j9]
 ·have e := e51 c d a
  refine ⟨W7 R4 a (W7 l0 d S) ++ [u7 c a d], List.mem_flatMap.2 ⟨(d, a), hp, hc d a e (by rw [e]; exact hb) l0 R4⟩, ?_⟩
  rw [E3, j9, j9, h35]
def i6 (x : Nat) : List Nat → List Nat
 | [] => [x]
 | y :: l => cond (Nat.ble x y) (x :: y :: l) (y :: i6 x l)
def H5 : List Nat → List Nat
 | [] => []
 | x :: l => i6 x (H5 l)
theorem d45 (x v : Nat) : ∀ l : List Nat, v ∈ i6 x l ↔ v = x ∨ v ∈ l
  | [] => by simp [i6]
  | y :: l => by
      unfold i6
      cases Nat.ble x y
      · simp only [cond, List.mem_cons, d45 x v l]
        tauto
      · simp only [cond, List.mem_cons]
theorem q50 (v : Nat) : ∀ l : List Nat, v ∈ H5 l ↔ v ∈ l
  | [] => Iff.rfl
  | x :: l => by
      simp only [H5, d45, q50 v l, List.mem_cons]
theorem p11 (l : List Nat) : (H5 l).toFinset = l.toFinset := by
 ext v
 simp only [List.mem_toFinset, q50]
abbrev N8 := List Nat × Nat × Nat
def nth : List N8 → Nat → Option N8
 | [], _ => none
 | e :: _, 0 => some e
 | _ :: l, n + 1 => nth l n
theorem nth_mem : ∀ (l : List N8) (n : Nat) (e : N8), nth l n = some e → e ∈ l
  | [], _, _, h => by simp [nth] at h
  | x :: l, 0, e, h => by
      simp only [nth, Option.some.injEq] at h
      subst h; exact List.mem_cons_self ..
  | x :: l, n + 1, e, h => List.mem_cons_of_mem _ (nth_mem l n e h)
def k8 (D : List N8) (i : Nat) (k : N8) : Bool :=
 match nth D i with
 | some e => decide (e = (H5 k.1, k.2.1, k.2.2))
 | none => false
def x1 : List Nat → List (List Nat)
 | [] => [[]]
 | a :: l => x1 l ++ (x1 l).map (fun s => a :: s)
theorem Q3 (p : Nat → Bool) : ∀ l : List Nat, l.filter p ∈ x1 l
  | [] => by simp [x1]
  | a :: l => by
      rw [List.filter_cons]
      cases p a
      · exact List.mem_append_left _ (Q3 p l)
      · exact List.mem_append_right _ (List.mem_map.2 ⟨_, Q3 p l, rfl⟩)
def f2 (B : Nat) : List N8 := (x1 Q0).flatMap (fun R => (List.range (B + 1)).map (fun t => (R, B - t, t)))
end V7
namespace v8
open A5 S5 V7
def f3 (k : Bool) (w : Nat) (L : List V5) : List V5 := cond k L (L.filter (fun e => !(Nat.beq e.1 w)))
theorem s5 (a w : Nat) : (!(Nat.beq a w)) = (a != w) := by
 cases h : Nat.beq a w
 ·have h' := Nat.ne_of_beq_eq_false h
  simp [h']
 ·have h' := Nat.eq_of_beq_eq_true h
  subst h'
  simp
theorem Y9 (k : Bool) (w : Nat) (L : List V5) : (f3 k w L).map Prod.fst = W7 k w (L.map Prod.fst) := by
 cases k
 ·show (L.filter _).map Prod.fst = (L.map Prod.fst).filter _
  rw [List.filter_map]
  exact congrArg (List.map Prod.fst) (List.filter_congr (fun e _ => s5 e.1 w))
 ·rfl
def M0 (S : List Nat) (g : Nat) : Bool := S.any (fun v => Nat.beq v g) || Nat.beq g 0 || Nat.beq g k4
theorem r59 (a b : Nat) : Nat.beq a b = (a == b) := by
 cases h : Nat.beq a b
 ·have h' := Nat.ne_of_beq_eq_false h
  simp [h']
 ·have h' := Nat.eq_of_beq_eq_true h
  subst h'
  simp
theorem J6 (S : List Nat) (g : Nat) : M0 S g = M5 S g := by
 simp only [M0, M5, r59]
theorem e5 {k : Bool} {w : Nat} {L : List V5} {e : V5} (h : e ∈ f3 k w L) : e ∈ L := by
 cases k
 ·exact (List.mem_filter.1 h).1
 ·exact h
theorem C7 {α β γ δ : Type} (F : α → List β) (G : β → γ) (f : α → δ) (F' : δ → List γ)
    (h : ∀ a, (F a).map G = F' (f a)) : ∀ l : List α, (l.flatMap F).map G = (l.map f).flatMap F'
  | [] => rfl
  | a :: l => by
    simp only [List.flatMap_cons, List.map_append, List.map_cons, h, C7 F G f F' h l]
def Z8 (L : List V5) (a : V5) : List (List V5) :=
 cond (M0 (L.map Prod.fst) (a.1 ^^^ k4)) [] [f3 false a.1 L ++ [V8 a], L ++ [V8 a]]
def a8 (L : List V5) : List (List V5) := L.flatMap (Z8 L)
theorem J55 (L : List V5) (a : V5) : (Z8 L a).map (List.map Prod.fst) = m9 (L.map Prod.fst) a.1 := by
 unfold Z8 m9
 rw [J6]
 cases M5 (L.map Prod.fst) (a.1 ^^^ k4)
 ·simp only [Bool.cond_false, List.map_cons, List.map_nil, List.map_append, Y9]
  rfl
 ·rfl
theorem n27 (L : List V5) : (a8 L).map (List.map Prod.fst) = m6 (L.map Prod.fst) :=
 C7 _ _ _ _ (J55 L) L
def K3 : List V5 → List (V5 × V5)
 | [] => []
 | a :: l => l.map (fun d => (a, d)) ++ K3 l
theorem w22 : ∀ L : List V5, (K3 L).map (fun p => (p.1.1, p.2.1)) = pairs (L.map Prod.fst)
  | [] => rfl
  | a :: l => by
    simp only [K3, pairs, List.map_append, List.map_map, List.map_cons, w22 l]
    rfl
theorem j7 : ∀ (L : List V5) (p : V5 × V5), p ∈ K3 L → p.1 ∈ L ∧ p.2 ∈ L
  | [], _, h => by simp [K3] at h
  | a :: l, p, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
      exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hd⟩
    · have := j7 l p h
      exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩
def K8 (L : List V5) (a d g : V5) : List (List V5) :=
 [false, true].flatMap (fun l0 => [false, true].map (fun R4 => f3 l0 d.1 (f3 R4 a.1 L) ++ [g]))
def U0 (L : List V5) (a d : V5) (c : Bool) : List (List V5) :=
 cond (M0 (L.map Prod.fst) (u7 c a.1 d.1)) [] (K8 L a d (M6 c a d))
def D5 (L : List V5) : List (List V5) :=
 (K3 L).flatMap (fun p => U0 L p.1 p.2 false ++ U0 L p.1 p.2 true)
theorem E0 (c : Bool) (a d : V5) : (M6 c a d).1 = u7 c a.1 d.1 := by
 cases c <;> rfl
theorem y62 (L : List V5) (a d g : V5) : (K8 L a d g).map (List.map Prod.fst) = T8 (L.map Prod.fst) a.1 d.1 g.1 := by
 simp only [K8, T8, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.map_append,
  List.append_nil, Y9]
theorem l96 (L : List V5) (a d : V5) (c : Bool) :
  (U0 L a d c).map (List.map Prod.fst) = E5 (L.map Prod.fst) a.1 d.1 c := by
 unfold U0 E5
 rw [J6]
 cases M5 (L.map Prod.fst) (u7 c a.1 d.1)
 ·simp only [Bool.cond_false]
  rw [y62, E0]
 ·rfl
theorem p95 (L : List V5) : (D5 L).map (List.map Prod.fst) = K1 (L.map Prod.fst) := by
 unfold D5 K1
 rw [← w22]
 exact C7 (fun p : V5 × V5 => U0 L p.1 p.2 false ++ U0 L p.1 p.2 true) (List.map Prod.fst)
  (fun p : V5 × V5 => (p.1.1, p.2.1))
  (fun p : Nat × Nat => E5 (L.map Prod.fst) p.1 p.2 false ++ E5 (L.map Prod.fst) p.1 p.2 true)
  (fun p => by rw [List.map_append, l96, l96]) _
def n5 (L : List V5) (b t : Nat) : List (List V5 × Nat × Nat) :=
  (match t with
    | 0 => []
    | t' + 1 => (a8 L).map (fun c => (c, b, t'))) ++
  (match b with
    | 0 => []
    | b' + 1 => (D5 L).map (fun c => (c, b', t)))
theorem y35 (L : List V5) (b t : Nat) :
    (n5 L b t).map (fun k => (k.1.map Prod.fst, k.2)) = Q8 (L.map Prod.fst) b t := by
  unfold n5 Q8
  rw [List.map_append]
  congr 1
  · cases t with
    | zero => rfl
    | succ t' =>
      show List.map _ (List.map (fun c => (c, b, t')) (a8 L)) =
        List.map (fun c => (c, b, t')) (m6 (L.map Prod.fst))
      rw [← n27, List.map_map, List.map_map]
      rfl
  · cases b with
    | zero => rfl
    | succ b' =>
      show List.map _ (List.map (fun c => (c, b', t)) (D5 L)) =
        List.map (fun c => (c, b', t)) (K1 (L.map Prod.fst))
      rw [← p95, List.map_map, List.map_map]
      rfl
theorem f23 {L : List V5} (hL : ∀ e ∈ L, Good e) {c : List V5} (hc : c ∈ a8 L) :
  ∀ e ∈ c, Good e := by
 obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
 unfold Z8 at hc
 rw [J6] at hc
 cases hb : M5 (L.map Prod.fst) (a.1 ^^^ k4)
 ·rw [hb] at hc
  simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hc
  intro e he
  rcases hc with rfl | rfl <;> rcases List.mem_append.1 he with he | he
  ·exact hL e (e5 he)
  ·rw [List.mem_singleton.1 he]; exact R80 (hL a ha)
  ·exact hL e he
  ·rw [List.mem_singleton.1 he]; exact R80 (hL a ha)
 ·rw [hb] at hc
  simp at hc
theorem e22 {L : List V5} (hL : ∀ e ∈ L, Good e) {a d g : V5} (hg : Good g) {c : List V5}
  (hc : c ∈ K8 L a d g) : ∀ e ∈ c, Good e := by
 obtain ⟨l0, -, hc⟩ := List.mem_flatMap.1 hc
 obtain ⟨R4, -, rfl⟩ := List.mem_map.1 hc
 intro e he
 rcases List.mem_append.1 he with he | he
 ·exact hL e (e5 (e5 he))
 ·rw [List.mem_singleton.1 he]; exact hg
theorem m46 {L : List V5} (hL : ∀ e ∈ L, Good e) {a d : V5} (ha : a ∈ L) (hd : d ∈ L) (cc : Bool)
  {c : List V5} (hc : c ∈ U0 L a d cc) : ∀ e ∈ c, Good e := by
 unfold U0 at hc
 rw [J6] at hc
 cases hb : M5 (L.map Prod.fst) (u7 cc a.1 d.1)
 ·rw [hb] at hc
  exact e22 hL (C58 cc (hL a ha) (hL d hd)) hc
 ·rw [hb] at hc
  simp at hc
theorem h81 {L : List V5} (hL : ∀ e ∈ L, Good e) {c : List V5} (hc : c ∈ D5 L) :
  ∀ e ∈ c, Good e := by
 obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
 have h2 := j7 L p hp
 rcases List.mem_append.1 hc with hc | hc
 ·exact m46 hL h2.1 h2.2 false hc
 ·exact m46 hL h2.1 h2.2 true hc
theorem d48 {L : List V5} (hL : ∀ e ∈ L, Good e) {b t : Nat} {k : List V5 × Nat × Nat}
    (hk : k ∈ n5 L b t) : ∀ e ∈ k.1, Good e := by
  unfold n5 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      exact f23 hL hc
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      exact h81 hL hc
theorem C99 {S : List Nat} {g : Nat} (h : M5 S g = false) : g ∉ S := by
 intro hg
 have : S.any (fun v => v == g) = true := List.any_eq_true.2 ⟨g, hg, beq_self_eq_true g⟩
 simp only [M5, this, Bool.true_or] at h
 exact Bool.noConfusion h
theorem G7 : ∀ (l : List Nat) (g : Nat), l.Nodup → g ∉ l → (l ++ [g]).Nodup
  | [], g, _, _ => List.nodup_singleton g
  | x :: l, g, h, hg => by
    rw [List.cons_append]
    have h' := List.nodup_cons.1 h
    refine List.nodup_cons.2 ⟨?_, G7 l g h'.2 (fun hm => hg (List.mem_cons_of_mem _ hm))⟩
    intro hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h'.1 hx
    · exact hg (by rw [← List.mem_singleton.1 hx]; exact List.mem_cons_self ..)
theorem y3 (k : Bool) (w : Nat) (S : List Nat) : (W7 k w S).Sublist S := by
 cases k
 ·exact List.filter_sublist ..
 ·exact List.Sublist.refl _
theorem M96 {L : List V5} (hL : (L.map Prod.fst).Nodup) {b t : Nat} {k : List V5 × Nat × Nat}
    (hk : k ∈ n5 L b t) : (k.1.map Prod.fst).Nodup := by
  unfold n5 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
      unfold Z8 at hc
      rw [J6] at hc
      cases hb : M5 (L.map Prod.fst) (a.1 ^^^ k4)
      · rw [hb] at hc
        simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hc
        have hg := C99 hb
        rcases hc with rfl | rfl
        · show ((f3 false a.1 L ++ [V8 a]).map Prod.fst).Nodup
          rw [List.map_append, Y9]
          exact G7 _ _ (hL.sublist (y3 _ _ _)) (fun h => hg ((y3 _ _ _).subset h))
        · show ((L ++ [V8 a]).map Prod.fst).Nodup
          rw [List.map_append]
          exact G7 _ _ hL hg
      · rw [hb] at hc
        simp at hc
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      obtain ⟨p, -, hc⟩ := List.mem_flatMap.1 hc
      have key : ∀ cc, c ∈ U0 L p.1 p.2 cc → (c.map Prod.fst).Nodup := by
        intro cc hc
        unfold U0 at hc
        rw [J6] at hc
        cases hb : M5 (L.map Prod.fst) (u7 cc p.1.1 p.2.1)
        · rw [hb] at hc
          have hg := C99 hb
          obtain ⟨l0, -, hc⟩ := List.mem_flatMap.1 hc
          obtain ⟨R4, -, rfl⟩ := List.mem_map.1 hc
          rw [List.map_append, Y9, Y9]
          have hs := (y3 l0 p.2.1 _).trans (y3 R4 p.1.1 (L.map Prod.fst))
          refine G7 _ (M6 cc p.1 p.2).1 (hL.sublist hs) ?_
          rw [E0]
          exact fun h => hg (hs.subset h)
        · rw [hb] at hc
          simp at hc
      rcases List.mem_append.1 hc with hc | hc
      · exact key false hc
      · exact key true hc
def j6 : List V5 → Nat
 | [] => 0
 | e :: l => Nat.lor e.2.2.2.2 (j6 l)
theorem T91 (i : Nat) : ∀ (l : List V5) (u : V5), u ∈ l → u.2.2.2.2.testBit i = true → (j6 l).testBit i = true
  | [], _, hu, _ => by simp at hu
  | v :: l, u, hu, h => by
    rw [j6, b9]
    rcases List.mem_cons.1 hu with rfl | hu
    · rw [h, Bool.true_or]
    · rw [T91 i l u hu h, Bool.or_true]
theorem X7 {T : Nat} {TD : V5} {L : List V5} (ok : Nat → Prop) (b t : Nat) (r9 : TD.1 = T) (X2 : Good TD)
  (hL : ∀ e ∈ L, Good e) (h : V3 TD (j6 L) = true) : ¬ i1 N4 ok T (L.map Prod.fst).toFinset b t := by
 intro V0
 have G1 := (x7 N4 (q0 T) ok T (fun _ => rfl) V0).1
 unfold V3 at h
 rw [Bool.not_eq_true'] at h
 obtain ⟨i, h1, h2⟩ := V9 h
 obtain ⟨C3, O0⟩ := (Z0 X2 i).1 h1
 rw [r9] at O0
 obtain ⟨w, hw, J9⟩ := G1 ⟨i / 64, by omega⟩ ⟨i % 64, by omega⟩ O0
 obtain ⟨e, he, rfl⟩ := t3 hw
 have U8 : e.2.2.2.2.testBit i = true := (Z0 (hL e he) i).2 ⟨C3, J9⟩
 rw [T91 i L e he U8] at h2
 exact Bool.noConfusion h2
def M84 (TD : V5) (D : List N8) (L : List V5) (b t c x : Nat) : Bool :=
 match c with
 | 0 => V3 TD (j6 L)
 | 1 => G3 L b
 | 2 => D6 TD L t
 | 3 => N5 TD L t
 | 4 => g7 TD L b false x
 | 5 => g7 TD L b true x
 | _ => k8 D x (L.map Prod.fst, b, t)
def R5 (TD : V5) (D : List N8) (L : List V5) (b t H : Nat) : Bool := M84 TD D L b t (H % 8) (H / 8 % 65536)
theorem g54 {T : Nat} {TD : V5} {D : List N8} {L : List V5} {b t H : Nat} (r9 : TD.1 = T)
    (X2 : Good TD) (hL : ∀ e ∈ L, Good e) (M1 : (L.map Prod.fst).Nodup)
    (hD : ∀ e ∈ D, e = (H5 (L.map Prod.fst), b, t) → ¬ v3 T e.1 e.2.1 e.2.2)
    (h : R5 TD D L b t H = true) : ¬ v3 T (L.map Prod.fst) b t := by
  unfold R5 at h
  generalize H % 8 = c at h
  generalize H / 8 % 65536 = x at h
  match c, h with
  | 0, h => exact X7 r4 b t r9 X2 hL h
  | 1, h => exact a4 r4 b t M1 h
  | 2, h => exact U5 r4 b t r9 X2 hL h
  | 3, h => exact h52 r4 b t r9 X2 hL h
  | 4, h => exact r5 r4 t r9 X2 hL M1 h
  | 5, h => exact r5 r4 t r9 X2 hL M1 h
  | n + 6, h =>
    change k8 D x (L.map Prod.fst, b, t) = true at h
    intro V0
    unfold k8 at h
    cases he : nth D x with
    | none => rw [he] at h; cases h
    | some e =>
      rw [he] at h
      have e1 := of_decide_eq_true h
      apply hD e (nth_mem D _ e he) e1
      rw [e1]
      show i1 N4 r4 T (H5 (L.map Prod.fst)).toFinset b t
      rw [p11]
      exact V0
def v35 (H : Nat) : Nat := cond (Nat.blt (H % 8) 4) (H / 8) (H / 524288)
def N7 (TD : V5) (D : List N8) : List (List V5 × Nat × Nat) → Nat → Bool
 | [], _ => true
 | k :: b4, H => R5 TD D k.1 k.2.1 k.2.2 H && N7 TD D b4 (v35 H)
theorem q7 (TD : V5) (D : List N8) : ∀ (b4 : List (List V5 × Nat × Nat)) (H : Nat), N7 TD D b4 H = true →
    ∀ k ∈ b4, ∃ H', R5 TD D k.1 k.2.1 k.2.2 H' = true
  | [], _, _, k, hk => by simp at hk
  | k0 :: b4, H, h, k, hk => by
    simp only [N7, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hk with rfl | hk
    · exact ⟨_, h.1⟩
    · exact q7 TD D b4 _ h.2 k hk
theorem n6 : ∀ S : List Nat, (S.map mkD).map Prod.fst = S
 | [] => rfl
 | a :: l => congrArg (List.cons a) (n6 l)
def O3 : List V5 → List (List V5)
 | [] => [[]]
 | a :: l => O3 l ++ (O3 l).map (fun s => a :: s)
theorem G97 : ∀ L : List V5, (O3 L).map (List.map Prod.fst) = x1 (L.map Prod.fst)
  | [] => rfl
  | a :: l => by
    rw [List.map_cons]
    unfold O3 x1
    rw [← G97 l, List.map_append, List.map_map, List.map_map]
    rfl
theorem r8 : ∀ (L R : List V5), R ∈ O3 L → ∀ e ∈ R, e ∈ L
  | [], R, h, e, he => by
    simp only [O3, List.mem_singleton] at h
    subst h; simp at he
  | a :: l, R, h, e, he => by
    rcases List.mem_append.1 h with h | h
    · exact List.mem_cons_of_mem _ (r8 l R h e he)
    · obtain ⟨o9, R6, rfl⟩ := List.mem_map.1 h
      rcases List.mem_cons.1 he with rfl | he
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (r8 l o9 R6 e he)
def a7 : List V5 := Q0.map mkD
def N6 (B : Nat) : List (List V5 × Nat × Nat) :=
 (O3 a7).flatMap (fun R => (List.range (B + 1)).map (fun t => (R, B - t, t)))
theorem L27 (B : Nat) : (N6 B).map (fun k => (k.1.map Prod.fst, k.2)) = f2 B := by
 unfold N6 f2
 rw [C7 _ _ (List.map Prod.fst) (fun R => (List.range (B + 1)).map (fun t => (R, B - t, t)))
  (fun R => by rw [List.map_map]; rfl), G97, a7, n6]
theorem r79 {B : Nat} {k : List V5 × Nat × Nat} (hk : k ∈ N6 B) : ∀ e ∈ k.1, Good e := by
 obtain ⟨R, k3, hk⟩ := List.mem_flatMap.1 hk
 obtain ⟨t, -, rfl⟩ := List.mem_map.1 hk
 intro e he
 obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (r8 _ R k3 e he)
 exact t5 (p8 w hw)
theorem T0 : ∀ (L R : List V5), R ∈ O3 L → R.Sublist L
  | [], R, h => by
    simp only [O3, List.mem_singleton] at h
    subst h; exact List.Sublist.slnil
  | a :: l, R, h => by
    rcases List.mem_append.1 h with h | h
    · exact (T0 l R h).cons a
    · obtain ⟨o9, R6, rfl⟩ := List.mem_map.1 h
      exact (T0 l o9 R6).cons_cons a
theorem v29 : Q0.Nodup := by decide +kernel
theorem j94 {B : Nat} {k : List V5 × Nat × Nat} (hk : k ∈ N6 B) : (k.1.map Prod.fst).Nodup := by
 obtain ⟨R, k3, hk⟩ := List.mem_flatMap.1 hk
 obtain ⟨t, -, rfl⟩ := List.mem_map.1 hk
 have := (T0 _ R k3).map Prod.fst
 rw [a7, n6] at this
 exact v29.sublist this
end v8
namespace P3
open A5 S5 V7 v8
def P9 (E1 I7 : Nat) (e : V5) : Nat := Nat.land E1 (Nat.xor e.2.2.2.2 (Nat.land e.2.2.2.2 I7))
def F1 (n b' Y89 R61 w88 : Nat) : Bool := Nat.blt (b' + 1) (n + 1 - Y89) || !(Nat.beq (Nat.land R61 w88) R61)
def H4 (L : List V5) (n b' B9 sd : Nat) (a d g : V5) : List (List V5 × Bool) :=
  [false, true].flatMap (fun l0 => [false, true].map (fun R4 =>
    (f3 l0 d.1 (f3 R4 a.1 L) ++ [g],
      F1 n b' (b0 (!R4) + b0 (!l0)) (Nat.lor (cond R4 0 B9) (cond l0 0 sd)) g.2.2.2.2)))
def l7 (L : List V5) (n b' B9 sd : Nat) (a d : V5) (c : Bool) : List (List V5 × Bool) :=
 cond (M0 (L.map Prod.fst) (u7 c a.1 d.1)) [] (H4 L n b' B9 sd a d (M6 c a d))
def n8 (L : List V5) (n b' B9 sd : Nat) (a d : V5) : List (List V5 × Bool) :=
 l7 L n b' B9 sd a d false ++ l7 L n b' B9 sd a d true
def C8 (L : List V5) (n b' E1 I7 : Nat) : List (List V5 × Bool) :=
 (K3 L).flatMap (fun p => n8 L n b' (P9 E1 I7 p.1) (P9 E1 I7 p.2) p.1 p.2)
def w7 (t' I3 w5 : Nat) (z : V5) : Bool :=
 Nat.beq t' 0 && !(Nat.beq (Nat.land I3 (Nat.lor w5 (Nat.land z.2.1 z.2.2.2.2))) I3)
def D4 (L : List V5) (n b t' I3 w5 : Nat) (a : V5) : List (List V5 × Bool) :=
  cond (M0 (L.map Prod.fst) (a.1 ^^^ k4)) []
    [(f3 false a.1 L ++ [V8 a], Nat.blt (b + 1) n || w7 t' I3 w5 (V8 a)),
     (L ++ [V8 a], Nat.blt (b + 1) (n + 1) || w7 t' I3 w5 (V8 a))]
def m4 (L : List V5) (n b t' I3 w5 : Nat) : List (List V5 × Bool) := L.flatMap (D4 L n b t' I3 w5)
def l5 (L : List V5) (n b t E1 I7 I3 w5 : Nat) : List (List V5 × Nat × Nat × Bool) :=
  (match t with
    | 0 => []
    | t' + 1 => (m4 L n b t' I3 w5).map (fun c => (c.1, b, t', c.2))) ++
  (match b with
    | 0 => []
    | b' + 1 => (C8 L n b' E1 I7).map (fun c => (c.1, b', t, c.2)))
theorem I6 {α β γ : Type} (F : α → List β) (G : β → γ) (F' : α → List γ)
    (h : ∀ a, (F a).map G = F' a) : ∀ l : List α, (l.flatMap F).map G = l.flatMap F'
  | [] => rfl
  | a :: l => by
    simp only [List.flatMap_cons, List.map_append, h, I6 F G F' h l]
theorem w57 (L : List V5) (n b' B9 sd : Nat) (a d g : V5) :
  (H4 L n b' B9 sd a d g).map Prod.fst = K8 L a d g := rfl
theorem V80 (L : List V5) (n b' B9 sd : Nat) (a d : V5) (c : Bool) :
  (l7 L n b' B9 sd a d c).map Prod.fst = U0 L a d c := by
 unfold l7 U0
 cases M0 (L.map Prod.fst) (u7 c a.1 d.1)
 ·exact w57 L n b' B9 sd a d _
 ·rfl
theorem V54 (L : List V5) (n b' E1 I7 : Nat) : (C8 L n b' E1 I7).map Prod.fst = D5 L := by
 unfold C8 D5
 exact I6 _ _ _ (fun p => by rw [n8, List.map_append, V80, V80]) _
theorem N90 (L : List V5) (n b t' I3 w5 : Nat) (a : V5) :
  (D4 L n b t' I3 w5 a).map Prod.fst = Z8 L a := by
 unfold D4 Z8
 cases M0 (L.map Prod.fst) (a.1 ^^^ k4) <;> rfl
theorem I84 (L : List V5) (n b t' I3 w5 : Nat) : (m4 L n b t' I3 w5).map Prod.fst = a8 L :=
 I6 _ _ _ (N90 L n b t' I3 w5) L
theorem V20 (L : List V5) (n b t E1 I7 I3 w5 : Nat) :
    (l5 L n b t E1 I7 I3 w5).map (fun k => (k.1, k.2.1, k.2.2.1)) = n5 L b t := by
  unfold l5 n5
  rw [List.map_append]
  congr 1
  · cases t with
    | zero => rfl
    | succ t' =>
      show List.map _ (List.map (fun c => (c.1, b, t', c.2)) (m4 L n b t' I3 w5)) =
        List.map (fun c => (c, b, t')) (a8 L)
      rw [← I84 L n b t' I3 w5, List.map_map, List.map_map]
      rfl
  · cases b with
    | zero => rfl
    | succ b' =>
      show List.map _ (List.map (fun c => (c.1, b', t, c.2)) (C8 L n b' E1 I7)) =
        List.map (fun c => (c, b', t)) (D5 L)
      rw [← V54 L n b' E1 I7, List.map_map, List.map_map]
      rfl
theorem p83 (w : Nat) : ∀ L : List V5, (L.map Prod.fst).Nodup →
    L.length ≤ (L.filter (fun e => !(Nat.beq e.1 w))).length + 1
  | [], _ => by simp
  | e :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    have h9 := p83 w l h.2
    rw [List.filter_cons]
    by_cases hw : e.1 = w
    · have g2 : ∀ x ∈ l, (!(Nat.beq x.1 w)) = true := by
        intro x hx
        rw [s5]
        simp only [bne_iff_ne, ne_eq]
        intro x3
        exact h.1 (by rw [hw, ← x3]; exact List.mem_map.2 ⟨x, hx, rfl⟩)
      have hb : ¬ ((!(Nat.beq e.1 w)) = true) := by rw [s5, hw]; simp
      rw [if_neg hb, List.filter_eq_self.2 g2, List.length_cons]
    · have hb : (!(Nat.beq e.1 w)) = true := by rw [s5]; simpa using hw
      rw [if_pos hb, List.length_cons, List.length_cons]
      omega
theorem T3 (k : Bool) (w : Nat) (L : List V5) (h : (L.map Prod.fst).Nodup) :
  L.length ≤ (f3 k w L).length + b0 (!k) := by
 cases k
 ·exact p83 w L h
 ·simp [f3, b0]
theorem e99 (k : Bool) (w : Nat) (L : List V5) (h : (L.map Prod.fst).Nodup) : ((f3 k w L).map Prod.fst).Nodup := by
 rw [Y9]
 exact h.sublist (y3 _ _ _)
theorem O97 {w : Nat} {L : List V5} {e : V5} (h : e ∈ f3 false w L) : e ∈ L ∧ e.1 ≠ w := by
 have h' := List.mem_filter.1 h
 refine ⟨h'.1, ?_⟩
 have h2 := h'.2
 rw [s5] at h2
 simpa using h2
theorem H53 (i : Nat) : ∀ l : List V5, (j6 l).testBit i = true → ∃ u ∈ l, u.2.2.2.2.testBit i = true
  | [], h => by simp [j6] at h
  | v :: l, h => by
    rw [j6, b9] at h
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact ⟨v, List.mem_cons_self .., h⟩
    · obtain ⟨u, hu, h2⟩ := H53 i l h
      exact ⟨u, List.mem_cons_of_mem _ hu, h2⟩
theorem M42 {TD : V5} {L x9 : List V5} {a g : V5} {i : Nat} (M1 : (L.map Prod.fst).Nodup) (ha : a ∈ L)
  (hs : (P9 TD.2.2.2.2 (acc L 0 0).2 a).testBit i = true) (hg : g.2.2.2.2.testBit i = false)
  (f5 : ∀ e ∈ x9, e = g ∨ (e ∈ L ∧ e.1 ≠ a.1)) : V3 TD (j6 x9) = true := by
 unfold P9 at hs
 rw [i9, y7, i9] at hs
 have r9 : TD.2.2.2.2.testBit i = true := by
  revert hs; cases TD.2.2.2.2.testBit i <;> simp
 have z4 : a.2.2.2.2.testBit i = true := by
  revert hs; cases a.2.2.2.2.testBit i <;> simp
 have hC : (acc L 0 0).2.testBit i = false := by
  revert hs; rw [z4]; cases (acc L 0 0).2.testBit i <;> simp
 have k2 : (j6 x9).testBit i = false := by
  cases u4 : (j6 x9).testBit i
  ·rfl
  ·obtain ⟨u, hu, L9⟩ := H53 i x9 u4
   rcases f5 u hu with rfl | ⟨k5, J9⟩
   ·rw [hg] at L9; exact absurd L9 Bool.noConfusion
   ·have M83 : u ≠ a := fun h => J9 (by rw [h])
    rw [M9 i L 0 0 u a k5 ha M83 L9 z4] at hC
    exact absurd hC Bool.noConfusion
 unfold V3
 cases hb : Nat.beq (Nat.land TD.2.2.2.2 (j6 x9)) TD.2.2.2.2
 ·rfl
 ·have he := Nat.eq_of_beq_eq_true hb
  have U8 : (Nat.land TD.2.2.2.2 (j6 x9)).testBit i = TD.2.2.2.2.testBit i := by rw [he]
  rw [i9, r9, k2] at U8
  exact absurd U8 (by decide)
theorem Y34 {TD : V5} {L : List V5} {a d g : V5} {b' : Nat} (M1 : (L.map Prod.fst).Nodup)
  (ha : a ∈ L) (hd : d ∈ L) {c : List V5 × Bool}
  (hc : c ∈ H4 L L.length b' (P9 TD.2.2.2.2 (acc L 0 0).2 a) (P9 TD.2.2.2.2 (acc L 0 0).2 d) a d g)
  (hf : c.2 = true) : G3 c.1 b' = true ∨ V3 TD (j6 c.1) = true := by
 obtain ⟨l0, -, hc⟩ := List.mem_flatMap.1 hc
 obtain ⟨R4, -, rfl⟩ := List.mem_map.1 hc
 simp only [F1, Bool.or_eq_true] at hf
 rcases hf with hf | hf
 ·left
  show Nat.blt (b' + 1) (f3 l0 d.1 (f3 R4 a.1 L) ++ [g]).length = true
  rw [Nat.blt_eq] at hf ⊢
  have h1 := T3 R4 a.1 L M1
  have h2 := T3 l0 d.1 (f3 R4 a.1 L) (e99 R4 a.1 L M1)
  rw [List.length_append, List.length_singleton]
  omega
 ·right
  rw [Bool.not_eq_true'] at hf
  obtain ⟨i, h1, h2⟩ := V9 hf
  rw [b9] at h1
  rcases Bool.or_eq_true_iff.1 h1 with h1 | h1
  ·cases R4
   ·refine M42 M1 ha h1 h2 ?_
    intro e he
    rcases List.mem_append.1 he with he | he
    ·exact Or.inr (O97 (e5 he))
    ·exact Or.inl (List.mem_singleton.1 he)
   ·simp at h1
  ·cases l0
   ·refine M42 M1 hd h1 h2 ?_
    intro e he
    rcases List.mem_append.1 he with he | he
    ·have := O97 he
     exact Or.inr ⟨e5 this.1, this.2⟩
    ·exact Or.inl (List.mem_singleton.1 he)
   ·simp at h1
theorem u13 {TD : V5} {L : List V5} {b' : Nat} (M1 : (L.map Prod.fst).Nodup) {c : List V5 × Bool}
  (hc : c ∈ C8 L L.length b' TD.2.2.2.2 (acc L 0 0).2) (hf : c.2 = true) :
  G3 c.1 b' = true ∨ V3 TD (j6 c.1) = true := by
 obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
 have h2 := j7 L p hp
 have key : ∀ cc, c ∈ l7 L L.length b' (P9 TD.2.2.2.2 (acc L 0 0).2 p.1) (P9 TD.2.2.2.2 (acc L 0 0).2 p.2)
   p.1 p.2 cc → G3 c.1 b' = true ∨ V3 TD (j6 c.1) = true := by
  intro cc hc
  unfold l7 at hc
  cases hb : M0 (L.map Prod.fst) (u7 cc p.1.1 p.2.1)
  ·rw [hb] at hc
   exact Y34 M1 h2.1 h2.2 hc hf
  ·rw [hb] at hc
   simp at hc
 rcases List.mem_append.1 hc with hc | hc
 ·exact key false hc
 ·exact key true hc
theorem b94 (i : Nat) : ∀ (l : List V5) (a : Nat), (nl l a).testBit i = true →
    a.testBit i = true ∨ ∃ u ∈ l, (Nat.land u.2.1 u.2.2.2.2).testBit i = true
  | [], _, h => Or.inl h
  | v :: l, a, h => by
    rcases b94 i l _ h with h | ⟨u, hu, h⟩
    · rw [b9] at h
      rcases Bool.or_eq_true_iff.1 h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨v, List.mem_cons_self .., h⟩
    · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, h⟩
theorem d70 {TD : V5} {L x9 : List V5} {z : V5} {t' : Nat}
  (f5 : ∀ e ∈ x9, e ∈ L ∨ e = z)
  (h : w7 t' (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0) z = true) : D6 TD x9 t' = true := by
 unfold w7 at h
 rw [Bool.and_eq_true, Bool.not_eq_true'] at h
 obtain ⟨m8, h⟩ := h
 obtain ⟨i, h1, h2⟩ := V9 h
 rw [b9, Bool.or_eq_false_iff] at h2
 have k2 : (nl x9 0).testBit i = false := by
  cases u4 : (nl x9 0).testBit i
  ·rfl
  ·rcases b94 i x9 0 u4 with T9 | ⟨u, hu, L9⟩
   ·simp at T9
   ·rcases f5 u hu with k5 | rfl
    ·rw [W9 i L 0 u k5 L9] at h2
     exact absurd h2.1 Bool.noConfusion
    ·rw [L9] at h2
     exact absurd h2.2 Bool.noConfusion
 unfold D6 x4
 rw [m8, Bool.true_and]
 cases hb : Nat.beq (Nat.land (Nat.land TD.2.1 TD.2.2.2.2) (nl x9 0)) (Nat.land TD.2.1 TD.2.2.2.2)
 ·rfl
 ·have he := Nat.eq_of_beq_eq_true hb
  have U8 : (Nat.land (Nat.land TD.2.1 TD.2.2.2.2) (nl x9 0)).testBit i =
    (Nat.land TD.2.1 TD.2.2.2.2).testBit i := by rw [he]
  rw [i9 (Nat.land TD.2.1 TD.2.2.2.2), h1, k2] at U8
  exact absurd U8 (by decide)
theorem x64 {TD : V5} {L : List V5} {b t' : Nat} (M1 : (L.map Prod.fst).Nodup) {c : List V5 × Bool}
  (hc : c ∈ m4 L L.length b t' (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0)) (hf : c.2 = true) :
  G3 c.1 b = true ∨ D6 TD c.1 t' = true := by
 obtain ⟨a, -, hc⟩ := List.mem_flatMap.1 hc
 unfold D4 at hc
 cases hb : M0 (L.map Prod.fst) (a.1 ^^^ k4)
 ·rw [hb] at hc
  simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl
  ·change (Nat.blt (b + 1) L.length || w7 t' _ (nl L 0) (V8 a)) = true at hf
   rw [Bool.or_eq_true] at hf
   rcases hf with hf | hf
   ·left
    show Nat.blt (b + 1) (f3 false a.1 L ++ [V8 a]).length = true
    rw [Nat.blt_eq] at hf ⊢
    have h1 := T3 false a.1 L M1
    simp only [b0, Bool.not_false] at h1
    rw [List.length_append, List.length_singleton]
    omega
   ·right
    refine d70 ?_ hf
    intro e he
    rcases List.mem_append.1 he with he | he
    ·exact Or.inl (e5 he)
    ·exact Or.inr (List.mem_singleton.1 he)
  ·change (Nat.blt (b + 1) (L.length + 1) || w7 t' _ (nl L 0) (V8 a)) = true at hf
   rw [Bool.or_eq_true] at hf
   rcases hf with hf | hf
   ·left
    show Nat.blt (b + 1) (L ++ [V8 a]).length = true
    rw [List.length_append, List.length_singleton]
    exact hf
   ·right
    refine d70 ?_ hf
    intro e he
    rcases List.mem_append.1 he with he | he
    ·exact Or.inl he
    ·exact Or.inr (List.mem_singleton.1 he)
 ·rw [hb] at hc
  simp at hc
theorem u92 {TD : V5} {L : List V5} {b t : Nat} (M1 : (L.map Prod.fst).Nodup)
    {k : List V5 × Nat × Nat × Bool}
    (hk : k ∈ l5 L L.length b t TD.2.2.2.2 (acc L 0 0).2 (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0))
    (hf : k.2.2.2 = true) :
    G3 k.1 k.2.1 = true ∨ V3 TD (j6 k.1) = true ∨ D6 TD k.1 k.2.2.1 = true := by
  unfold l5 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      rcases x64 M1 hc hf with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      rcases u13 M1 hc hf with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
def H8 {α : Type} : List α → Nat → Option α
 | [], _ => none
 | e :: _, 0 => some e
 | _ :: l, n + 1 => H8 l n
theorem P7 {α : Type} : ∀ (l : List α) (n : Nat) (e : α), H8 l n = some e → e ∈ l
  | [], _, _, h => by simp [H8] at h
  | x :: l, 0, e, h => by
      simp only [H8, Option.some.injEq] at h
      subst h; exact List.mem_cons_self ..
  | x :: l, n + 1, e, h => List.mem_cons_of_mem _ (P7 l n e h)
def v9 (d5 : List (List (List N8))) (x : Nat) : Option N8 :=
  match H8 d5 (x / 128) with
  | some D2 =>
    match H8 D2 (x / 8 % 16) with
    | some K2 => H8 K2 (x % 8)
    | none => none
  | none => none
theorem q74 (d5 : List (List (List N8))) (x : Nat) (e : N8) (h : v9 d5 x = some e) :
  ∃ D2 ∈ d5, ∃ K2 ∈ D2, e ∈ K2 := by
 unfold v9 at h
 split at h
 ·rename_i D2 h2
  split at h
  ·rename_i K2 h1
   exact ⟨D2, P7 _ _ _ h2, K2, P7 _ _ _ h1, P7 _ _ _ h⟩
  ·cases h
 ·cases h
def V4 : List Nat → List Nat → Bool
 | [], [] => true
 | a :: l, b :: m => Nat.beq a b && V4 l m
 | _, _ => false
theorem M22 : ∀ (l m : List Nat), V4 l m = true → l = m
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [V4] at h
  | _ :: _, [], h => by simp [V4] at h
  | a :: l, b :: m, h => by
    simp only [V4, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, M22 l m h.2]
def y6 (e k : N8) : Bool := V4 e.1 k.1 && Nat.beq e.2.1 k.2.1 && Nat.beq e.2.2 k.2.2
theorem G77 {e k : N8} (h : y6 e k = true) : e = k := by
 obtain ⟨S, b, t⟩ := e
 obtain ⟨S', b', t'⟩ := k
 simp only [y6, Bool.and_eq_true] at h
 rw [M22 _ _ h.1.1, Nat.eq_of_beq_eq_true h.1.2, Nat.eq_of_beq_eq_true h.2]
def h8 (d5 : List (List (List N8))) (i : Nat) (k : N8) : Bool :=
 match v9 d5 i with
 | some e => y6 e (H5 k.1, k.2.1, k.2.2)
 | none => false
def l1 (TD : V5) (d5 : List (List (List N8))) (L : List V5) (b t c x : Nat) : Bool :=
 match c with
 | 0 => V3 TD (j6 L)
 | 1 => G3 L b
 | 2 => D6 TD L t
 | 3 => N5 TD L t
 | 4 => g7 TD L b false x
 | 5 => g7 TD L b true x
 | _ => h8 d5 x (L.map Prod.fst, b, t)
def C9 {α : Type} (X : List (List (List α))) : List α := (X.map List.flatten).flatten
def w3 (X : List (List (List (N8 × Nat)))) : List (List (List N8)) := X.map (List.map (List.map Prod.fst))
theorem h90 {α : Type} {X : List (List (List α))} {e : α} : e ∈ C9 X ↔ ∃ I7 ∈ X, ∃ B2 ∈ I7, e ∈ B2 := by
 unfold C9
 rw [List.mem_flatten]
 constructor
 ·rintro ⟨l, p5, he⟩
  obtain ⟨I7, D0, rfl⟩ := List.mem_map.1 p5
  obtain ⟨B2, x5, B25⟩ := List.mem_flatten.1 he
  exact ⟨I7, D0, B2, x5, B25⟩
 ·rintro ⟨I7, D0, B2, x5, he⟩
  exact ⟨I7.flatten, List.mem_map.2 ⟨I7, D0, rfl⟩, List.mem_flatten.2 ⟨B2, x5, he⟩⟩
theorem A70 {X : List (List (List (N8 × Nat)))} {e : N8} (h : ∃ D2 ∈ w3 X, ∃ K2 ∈ D2, e ∈ K2) :
  e ∈ (C9 X).map Prod.fst := by
 obtain ⟨D2, H38, K2, D84, he⟩ := h
 obtain ⟨I7, D0, rfl⟩ := List.mem_map.1 H38
 obtain ⟨B2, x5, rfl⟩ := List.mem_map.1 D84
 obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
 exact List.mem_map.2 ⟨p, h90.2 ⟨I7, D0, B2, x5, hp⟩, rfl⟩
theorem C66 {α : Type} (p : α → Bool) (X : List (List (List α)))
  (h : X.all (fun I7 => I7.all (fun B2 => B2.all p)) = true) : (C9 X).all p = true := by
 rw [List.all_eq_true] at h ⊢
 intro e he
 obtain ⟨I7, D0, B2, x5, he⟩ := h90.1 he
 have h2 := List.all_eq_true.1 (h I7 D0) B2 x5
 exact List.all_eq_true.1 h2 e he
def T87 (W : List (List (List Nat))) (i : Nat) : Nat :=
  match H8 W (i / 64) with
  | some a =>
    match H8 a (i / 8 % 8) with
    | some b => (H8 b (i % 8)).getD 0
    | none => 0
  | none => 0
def l6 (W : List (List (List Nat))) (w : Nat) : Nat → Nat → List Nat
 | 0, _ => []
 | n + 1, v => T87 W (v % 2 ^ w) :: l6 W w n (v / 2 ^ w)
def w16 (W : List (List (List Nat))) (w : Nat) (l : List Nat) : List (N8 × Nat) :=
 l.map (fun e => ((l6 W w (e % 16) (e / 4096), e / 16 % 16, e / 256 % 16), e / 2 ^ (12 + w * (e % 16))))
theorem Z28 {T : Nat} {TD : V5} {d5 : List (List (List N8))} {L : List V5} {b t c x : Nat} (r9 : TD.1 = T)
    (X2 : Good TD) (hL : ∀ e ∈ L, Good e) (M1 : (L.map Prod.fst).Nodup)
    (hD : ∀ e, (∃ D2 ∈ d5, ∃ K2 ∈ D2, e ∈ K2) → e = (H5 (L.map Prod.fst), b, t) → ¬ v3 T e.1 e.2.1 e.2.2)
    (h : l1 TD d5 L b t c x = true) : ¬ v3 T (L.map Prod.fst) b t := by
  match c, h with
  | 0, h => exact X7 r4 b t r9 X2 hL h
  | 1, h => exact a4 r4 b t M1 h
  | 2, h => exact U5 r4 b t r9 X2 hL h
  | 3, h => exact h52 r4 b t r9 X2 hL h
  | 4, h => exact r5 r4 t r9 X2 hL M1 h
  | 5, h => exact r5 r4 t r9 X2 hL M1 h
  | n + 6, h =>
    change h8 d5 x (L.map Prod.fst, b, t) = true at h
    intro V0
    unfold h8 at h
    cases he : v9 d5 x with
    | none => rw [he] at h; cases h
    | some e =>
      rw [he] at h
      have e1 := G77 h
      apply hD e (q74 d5 _ e he) e1
      rw [e1]
      show i1 N4 r4 T (H5 (L.map Prod.fst)).toFinset b t
      rw [p11]
      exact V0
def d32 (N0 n H : Nat) : Nat :=
 cond (Nat.blt (H % 8) 4) (H / 8) (cond (Nat.blt (H % 8) 6) (H / 2 ^ (3 + n)) (H / 2 ^ (3 + N0)))
end P3
namespace v5
open A5 S5 V7 v8 P3
def o5 (W : List (List (List Nat))) (w : Nat) : Nat → Nat → List (N8 × Nat)
  | 0, _ => []
  | k + 1, v =>
    (fun e : Nat => ((l6 W w (e % 16) (e / 4096), e / 16 % 16, e / 256 % 16), e / 2 ^ (12 + w * (e % 16))))
      (v / 2 ^ 16 % 2 ^ (v % 2 ^ 16)) :: o5 W w k (v / 2 ^ (16 + v % 2 ^ 16))
def t9 (o : Option Nat) (f : Nat → Option Nat) : Option Nat :=
 match o with
 | none => none
 | some h => f h
theorem Y1 {o : Option Nat} {f : Nat → Option Nat} {r : Nat} (h : t9 o f = some r) :
  ∃ x, o = some x ∧ f x = some r := by
 cases o with
 | none => cases h
 | some x => exact ⟨x, rfl, h⟩
def t4 (TD : V5) (d5 : List (List (List N8))) (N0 m : Nat) (L : List V5) (b t H : Nat) : Bool :=
 l1 TD d5 L b t (H % 8) (cond (Nat.blt (H % 8) 6) (H / 8 % 2 ^ m) (H / 8 % 2 ^ N0))
def f6 (TD : V5) (d5 : List (List (List N8))) (N0 : Nat) (S : List Nat) (g : Nat) (L : List V5) (m b t : Nat)
    (f : Bool) (H : Nat) : Option Nat :=
  cond f (some H) (cond (M0 S g) (some H) (cond (t4 TD d5 N0 m L b t H) (some (d32 N0 m H)) none))
theorem m32 {TD : V5} {d5 : List (List (List N8))} {N0 : Nat} {S : List Nat} {g : Nat} {L : List V5}
  {m b t : Nat} {f : Bool} {H r : Nat} (h : f6 TD d5 N0 S g L m b t f H = some r) :
  f = true ∨ M0 S g = true ∨ ∃ c x, l1 TD d5 L b t c x = true := by
 cases f
 ·cases hb : M0 S g
  ·cases hk : t4 TD d5 N0 m L b t H
   ·unfold f6 at h
    rw [hb, hk] at h
    cases h
   ·exact Or.inr (Or.inr ⟨_, _, hk⟩)
  ·exact Or.inr (Or.inl rfl)
 ·exact Or.inl rfl
theorem F56 {f b : Bool} {P : Prop} (hb : b = false) (e : f = true ∨ b = true ∨ P) : f = true ∨ P := by
 rcases e with e | e | e
 ·exact Or.inl e
 ·rw [hb] at e; cases e
 ·exact Or.inr e
def C2 (L : List V5) (a d g : V5) (R4 l0 : Bool) : List V5 := f3 l0 d.1 (f3 R4 a.1 L) ++ [g]
def Y5 (n b' B9 sd : Nat) (g : V5) (R4 l0 : Bool) : Bool :=
 F1 n b' (b0 (!R4) + b0 (!l0)) (Nat.lor (cond R4 0 B9) (cond l0 0 sd)) g.2.2.2.2
def W6 (TD : V5) (d5 : List (List (List N8))) (N0 : Nat) (L : List V5) (n b t' I3 w5 : Nat) :
    List V5 → Nat → Option Nat
  | [], H => some H
  | a :: l, H =>
    t9 (f6 TD d5 N0 (L.map Prod.fst) (a.1 ^^^ k4) (f3 false a.1 L ++ [V8 a]) n b t'
        (Nat.blt (b + 1) n || w7 t' I3 w5 (V8 a)) H) fun H1 =>
    t9 (f6 TD d5 N0 (L.map Prod.fst) (a.1 ^^^ k4) (L ++ [V8 a]) (n + 1) b t'
        (Nat.blt (b + 1) (n + 1) || w7 t' I3 w5 (V8 a)) H1) fun H2 =>
    W6 TD d5 N0 L n b t' I3 w5 l H2
theorem P78 {TD : V5} {d5 : List (List (List N8))} {N0 : Nat} {L : List V5} {n b t' I3 w5 : Nat} :
    ∀ (l : List V5) (H r : Nat), W6 TD d5 N0 L n b t' I3 w5 l H = some r →
    ∀ a ∈ l, ∀ k ∈ D4 L n b t' I3 w5 a, k.2 = true ∨ ∃ cc x, l1 TD d5 k.1 b t' cc x = true
  | [], _, _, _, a, ha, _, _ => by simp at ha
  | a0 :: l, H, r, h, a, ha, k, hk => by
    unfold W6 at h
    obtain ⟨H1, h1, h⟩ := Y1 h
    obtain ⟨H2, h2, U8⟩ := Y1 h
    rcases List.mem_cons.1 ha with rfl | ha
    · unfold D4 at hk
      cases hb : M0 (L.map Prod.fst) (a.1 ^^^ k4)
      · rw [hb] at hk
        simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hk
        rcases hk with rfl | rfl
        · exact F56 hb (m32 h1)
        · exact F56 hb (m32 h2)
      · rw [hb] at hk
        simp at hk
    · exact P78 l H2 r U8 a ha k hk
theorem y13 {o : Option Nat} (h : o.isSome = true) : ∃ r, o = some r := by
 cases o with
 | none => cases h
 | some r => exact ⟨r, rfl⟩
def P2 (x k m : Nat) : Nat := Nat.lor (Nat.land x m) (Nat.shiftLeft (Nat.xor x (Nat.land x m)) k)
theorem l38 (x k m p : Nat) : (P2 x k m).testBit p = true ↔
  (x.testBit p = true ∧ m.testBit p = true) ∨ (k ≤ p ∧ x.testBit (p - k) = true ∧ m.testBit (p - k) = false) := by
 unfold P2
 rw [b9, i9, C6, y7, i9]
 cases x.testBit p <;> cases m.testBit p <;> cases x.testBit (p - k) <;> cases m.testBit (p - k) <;> simp
def R9 (g w x : Nat) : Prop :=
 ∀ p, x.testBit p = true ↔ (p < 4096 ∧ p % (64 * g) < g ∧ w.testBit (g * (p / (64 * g)) + p % (64 * g)) = true)
theorem A7 {g h w x m : Nat} (hx : R9 g w x) (hm : ∀ p, m.testBit p = true ↔ (p < 4096 ∧ p % (64 * g) < h))
    (a15 : h < g)
    (d85 : ∀ p, p < 4096 → p % (64 * g) < h →
      p % (64 * h) < h ∧ h * (p / (64 * h)) + p % (64 * h) = g * (p / (64 * g)) + p % (64 * g))
    (g71 : ∀ p, p < 4096 → p % (64 * h) < h → ¬ p % (64 * g) < h →
      63 * h ≤ p ∧ (p - 63 * h) % (64 * g) < g ∧ h ≤ (p - 63 * h) % (64 * g) ∧
      g * ((p - 63 * h) / (64 * g)) + (p - 63 * h) % (64 * g) = h * (p / (64 * h)) + p % (64 * h))
    (Q13 : ∀ p, 63 * h ≤ p → p - 63 * h < 4096 → (p - 63 * h) % (64 * g) < g → ¬ (p - 63 * h) % (64 * g) < h →
      p < 4096 ∧ p % (64 * h) < h ∧
      g * ((p - 63 * h) / (64 * g)) + (p - 63 * h) % (64 * g) = h * (p / (64 * h)) + p % (64 * h)) :
    R9 h w (P2 x (63 * h) m) := by
  intro p
  have p46 : m.testBit (p - 63 * h) = false ↔ ¬ (p - 63 * h < 4096 ∧ (p - 63 * h) % (64 * g) < h) := by
    rw [← hm]; simp
  rw [l38, hx p, hx (p - 63 * h), hm p, p46]
  constructor
  · rintro (⟨⟨h1, -, U8⟩, -, h5⟩ | ⟨T9, ⟨h1, h2, U8⟩, k1⟩)
    · obtain ⟨e1, e2⟩ := d85 p h1 h5
      exact ⟨h1, e1, by rw [e2]; exact U8⟩
    · have Z1 : ¬ (p - 63 * h) % (64 * g) < h := fun g4 => k1 ⟨h1, g4⟩
      obtain ⟨e1, e2, j0⟩ := Q13 p T9 h1 h2 Z1
      exact ⟨e1, e2, by rw [← j0]; exact U8⟩
  · rintro ⟨h1, h2, U8⟩
    by_cases c : p % (64 * g) < h
    · obtain ⟨-, e2⟩ := d85 p h1 c
      exact Or.inl ⟨⟨h1, by omega, by rw [← e2]; exact U8⟩, h1, c⟩
    · obtain ⟨e1, e2, j0, p6⟩ := g71 p h1 h2 c
      exact Or.inr ⟨e1, ⟨by omega, e2, by rw [p6]; exact U8⟩, fun g4 => absurd g4.2 (by omega)⟩
def p9 (G h : Nat) : Nat → Nat
 | 0 => 0
 | n + 1 => Nat.lor (2 ^ h - 1) (Nat.shiftLeft (p9 G h n) G)
theorem e7 (G h : Nat) (g4 : h ≤ G) : ∀ n p, (p9 G h n).testBit p = true ↔ (p < G * n ∧ p % G < h)
  | 0, p => by simp [p9]
  | n + 1, p => by
    rw [p9, b9, C6, Nat.testBit_two_pow_sub_one, Nat.mul_succ]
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
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, e7 G h g4 n (p - G)]
      constructor
      · rintro (h1 | ⟨-, h2, U8⟩)
        · omega
        · exact ⟨by omega, U8⟩
      · rintro ⟨h1, h2⟩; exact Or.inr ⟨by omega, by omega, h2⟩
theorem d84 : ∀ p, (p9 4096 32 1).testBit p = true ↔ (p < 4096 ∧ p % (64 * 64) < 32) :=
 e7 4096 32 (by decide) 1
theorem R48 : ∀ p, (p9 2048 16 2).testBit p = true ↔ (p < 4096 ∧ p % (64 * 32) < 16) :=
 e7 2048 16 (by decide) 2
theorem f25 : ∀ p, (p9 1024 8 4).testBit p = true ↔ (p < 4096 ∧ p % (64 * 16) < 8) :=
 e7 1024 8 (by decide) 4
theorem A54 : ∀ p, (p9 512 4 8).testBit p = true ↔ (p < 4096 ∧ p % (64 * 8) < 4) :=
 e7 512 4 (by decide) 8
theorem g61 : ∀ p, (p9 256 2 16).testBit p = true ↔ (p < 4096 ∧ p % (64 * 4) < 2) :=
 e7 256 2 (by decide) 16
theorem e28 : ∀ p, (p9 128 1 32).testBit p = true ↔ (p < 4096 ∧ p % (64 * 2) < 1) :=
 e7 128 1 (by decide) 32
def I1 (w : Nat) : Nat :=
 P2 (P2 (P2 (P2 (P2 (P2 w (63 * 32) (p9 4096 32 1)) (63 * 16) (p9 2048 16 2)) (63 * 8) (p9 1024 8 4))
  (63 * 4) (p9 512 4 8)) (63 * 2) (p9 256 2 16)) (63 * 1) (p9 128 1 32)
theorem U88 {w : Nat} (hw : w < 2 ^ 64) : I1 w = o3 w := by
 have T9 : R9 64 w w := by
  intro p
  by_cases hp : p < 64
  ·rw [show 64 * (p / (64 * 64)) + p % (64 * 64) = p by omega]
   exact ⟨fun h => ⟨by omega, by omega, h⟩, fun h => h.2.2⟩
  ·rw [g42 hw (by omega)]
   simp only [Bool.false_eq_true, false_iff]
   rintro ⟨h1, h2, -⟩
   omega
 have h1 := A7 T9 d84 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have h2 := A7 h1 R48 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have U8 := A7 h2 f25 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have k1 := A7 U8 A54 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have h5 := A7 k1 g61 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have Z1 := A7 h5 e28 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 apply Nat.eq_of_testBit_eq
 intro p
 apply Bool.eq_iff_iff.2
 unfold I1
 rw [Z1 p, y5]
 simp only [Bool.and_eq_true, decide_eq_true_eq]
 constructor
 ·rintro ⟨B7, S4, A9⟩
  exact ⟨⟨B7, by omega⟩, by rw [show p / 64 = 1 * (p / (64 * 1)) + p % (64 * 1) by omega]; exact A9⟩
 ·rintro ⟨⟨B7, S4⟩, A9⟩
  exact ⟨B7, by omega, by rw [show 1 * (p / (64 * 1)) + p % (64 * 1) = p / 64 by omega]; exact A9⟩
def x92 (w : Nat) : V5 := G5 w (I1 w)
theorem D10 : ∀ (S : List Nat), (∀ w ∈ S, w < 2 ^ 64) → S.map x92 = S.map mkD
  | [], _ => rfl
  | w :: S, h => by
    rw [List.map_cons, List.map_cons, D10 S (fun v hv => h v (List.mem_cons_of_mem _ hv))]
    show G5 w (I1 w) :: _ = G5 w (o3 w) :: _
    rw [U88 (h w (List.mem_cons_self ..))]
end v5
namespace v5
open A5 S5 V7 v8 P3
def Sub (x y : Nat) : Prop := ∀ i, x.testBit i = true → y.testBit i = true
section k93
variable {T : Nat} {TD : V5} {L : List V5}
theorem G0 (r9 : TD.1 = T) (X2 : Good TD) (hL : ∀ e ∈ L, Good e) {I7 : Nat} (D0 : Sub (acc L 0 0).2 I7)
  {e : V5} (he : e ∈ L) {p : Nat} (h : (X4 TD e I7).testBit p = true) :
  p < 4096 ∧ p % 64 = 0 ∧ ∀ hp : p / 64 < 64, J0 N4 (q0 T) (L.map Prod.fst).toFinset e.1 ⟨p / 64, hp⟩ := by
 unfold X4 I9 at h
 simp only [i9, a6, Bool.and_eq_true, decide_eq_true_eq] at h
 obtain ⟨h1, hp1, hp2⟩ := h
 refine ⟨hp1, hp2, fun hp => ?_⟩
 obtain ⟨j, hj, E4⟩ := (H6 _ _).1 h1
 simp only [y7, i9] at E4
 have e1 : (p + j) / 64 = p / 64 := by omega
 have e2 : (p + j) % 64 = j := by omega
 have hu : TD.2.2.2.2.testBit (p + j) = true ∧ e.2.2.2.2.testBit (p + j) = true ∧
   I7.testBit (p + j) = false := by
  revert E4
  cases TD.2.2.2.2.testBit (p + j) <;> cases e.2.2.2.2.testBit (p + j) <;>
   cases I7.testBit (p + j) <;> simp
 obtain ⟨w9, s7, d4⟩ := hu
 rw [Z0 X2, e1, e2, r9] at w9
 have z3 := (Z0 (hL e he) _).1 s7
 rw [e1, e2] at z3
 refine ⟨⟨j, hj⟩, w9.2, z3.2, fun v hv f7 => ?_⟩
 obtain ⟨e', A8, rfl⟩ := t3 hv
 show e'.1.testBit (p / 64) = e'.1.testBit j
 by_contra J9
 have U8 : e'.2.2.2.2.testBit (p + j) = true := by
  rw [Z0 (hL e' A8), e1, e2]; exact ⟨w9.1, J9⟩
 have Z9 : e' ≠ e := fun T9 => f7 (by rw [T9])
 have k1 := D0 _ (M9 (p + j) L 0 0 e' e A8 he Z9 U8 s7)
 rw [d4] at k1
 exact Bool.noConfusion k1
theorem F92 (r9 : TD.1 = T) (X2 : Good TD) (hL : ∀ e ∈ L, Good e) {I7 : Nat} (D0 : Sub (acc L 0 0).2 I7)
    {e e' : V5} (he : e ∈ L) (A8 : e' ∈ L)
    (J9 : e.1 ≠ e'.1) (h : pr (e, X4 TD e I7) (e', X4 TD e' I7) = true) :
    F3 N4 (q0 T) (L.map Prod.fst).toFinset e.1 e'.1 := by
  have key : ∀ f : V5, Good f → I2 (Nat.land (X4 TD e I7) (X4 TD e' I7)) f.2.2.2.1 = true →
      ∃ x y : Fin 64, J0 N4 (q0 T) (L.map Prod.fst).toFinset e.1 x ∧
        J0 N4 (q0 T) (L.map Prod.fst).toFinset e'.1 x ∧
        J0 N4 (q0 T) (L.map Prod.fst).toFinset e.1 y ∧
        J0 N4 (q0 T) (L.map Prod.fst).toFinset e'.1 y ∧ f.1.testBit x.val ≠ f.1.testBit y.val := by
    intro f hf hv
    obtain ⟨p, B5, h1, h2, U8, k1⟩ := M4 hv
    rw [i9, Bool.and_eq_true] at h1 h2
    obtain ⟨B7, S4, A9⟩ := G0 r9 X2 hL D0 he h1.1
    obtain ⟨-, -, m0⟩ := G0 r9 X2 hL D0 A8 h1.2
    obtain ⟨N9, K6, d6⟩ := G0 r9 X2 hL D0 he h2.1
    obtain ⟨-, -, D7⟩ := G0 r9 X2 hL D0 A8 h2.2
    have r1 : p / 64 < 64 := by omega
    have m3 : B5 / 64 < 64 := by omega
    rw [(hf p).2.2.1] at U8
    rw [(hf B5).2.2.1] at k1
    simp only [B7, S4, N9, K6, decide_true, Bool.true_and] at U8 k1
    refine ⟨⟨p / 64, r1⟩, ⟨B5 / 64, m3⟩, A9 r1, m0 r1, d6 m3, D7 m3, ?_⟩
    show f.1.testBit (p / 64) ≠ f.1.testBit (B5 / 64)
    rw [U8, k1]; exact Bool.noConfusion
  unfold pr P4 at h
  dsimp only at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨x, y, s1, s2, k7, y9, hd⟩ := key e (hL e he) h
    exact ⟨J9, x, y, s1, s2, k7, y9, Or.inl hd⟩
  · obtain ⟨x, y, s1, s2, k7, y9, hd⟩ := key e' (hL e' A8) h
    exact ⟨J9, x, y, s1, s2, k7, y9, Or.inr hd⟩
theorem m56 (r9 : TD.1 = T) (X2 : Good TD) (hL : ∀ e ∈ L, Good e) {I7 : Nat} (D0 : Sub (acc L 0 0).2 I7)
  {e : V5} (he : e ∈ L)
  (h : F2 TD (e, X4 TD e I7) = true) : S7 N4 (q0 T) (L.map Prod.fst).toFinset e.1 := by
 unfold F2 at h
 dsimp only at h
 rw [Bool.or_eq_true] at h
 rcases h with h | h
 ·obtain ⟨p, B5, h1, h2, U8, k1⟩ := M4 h
  rw [i9, Bool.and_eq_true] at h1 h2
  obtain ⟨B7, S4, A9⟩ := G0 r9 X2 hL D0 he h1.1
  obtain ⟨N9, K6, d6⟩ := G0 r9 X2 hL D0 he h2.1
  have r1 : p / 64 < 64 := by omega
  have m3 : B5 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [(X2 p).2.2.1] at t1
  rw [(X2 B5).2.2.1] at t2
  rw [(hL e he p).2.2.1] at U8
  rw [(hL e he B5).2.2.1] at k1
  simp only [B7, S4, N9, K6, decide_true, Bool.true_and, r9] at U8 k1 t1 t2
  refine ⟨⟨p / 64, r1⟩, ⟨B5 / 64, m3⟩, A9 r1, d6 m3, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (B5 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (B5 / 64)
   rw [U8, k1]; exact Bool.noConfusion
 ·obtain ⟨p, B5, h1, h2, U8, k1⟩ := M4 h
  rw [i9, Bool.and_eq_true] at h1 h2
  obtain ⟨B7, S4, A9⟩ := G0 r9 X2 hL D0 he h1.1
  obtain ⟨N9, K6, d6⟩ := G0 r9 X2 hL D0 he h2.1
  have r1 : p / 64 < 64 := by omega
  have m3 : B5 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [y7, (X2 p).2.2.1, a6] at t1
  rw [y7, (X2 B5).2.2.1, a6] at t2
  rw [(hL e he p).2.2.1] at U8
  rw [(hL e he B5).2.2.1] at k1
  simp only [B7, S4, N9, K6, decide_true, Bool.true_and, r9, Bool.xor_true, Bool.not_eq_true'] at U8 k1 t1 t2
  refine ⟨⟨p / 64, r1⟩, ⟨B5 / 64, m3⟩, A9 r1, d6 m3, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (B5 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (B5 / 64)
   rw [U8, k1]; exact Bool.noConfusion
def i7 (TD : V5) (C : List V5) (I7 len b : Nat) (β : Bool) : Bool :=
 Nat.blt (b + 2) (len + C.length + b0 β) && t8 pr (C.map (fun e => (e, X4 TD e I7))) &&
  (!β || (C.map (fun e => (e, X4 TD e I7))).all (F2 TD))
theorem r15 (ok : Nat → Prop) (t : Nat) (r9 : TD.1 = T) (X2 : Good TD) (hL : ∀ e ∈ L, Good e)
  (M1 : (L.map Prod.fst).Nodup) {C : List V5} (T2 : ∀ e ∈ C, e ∈ L) (Q1 : (C.map Prod.fst).Nodup)
  {I7 len b : Nat} (D0 : Sub (acc L 0 0).2 I7) (hlen : len ≤ L.length) {β : Bool}
  (h : i7 TD C I7 len b β = true) : ¬ i1 N4 ok T (L.map Prod.fst).toFinset b t := by
 intro V0
 have m7 := x7 N4 (q0 T) ok T (fun _ => rfl) V0
 unfold i7 at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨⟨V1, U4⟩, O5⟩ := h
 have S8 : ∀ i ∈ (C.map Prod.fst).toFinset, ∃ e ∈ C, e.1 = i := by
  intro i hi; rw [List.mem_toFinset, List.mem_map] at hi; exact hi
 have W2 : n7 N4 (q0 T) (L.map Prod.fst).toFinset (C.map Prod.fst).toFinset β := by
  refine ⟨fun w hw => ?_, ?_, ?_⟩
  ·obtain ⟨e, he, rfl⟩ := S8 w hw
   exact List.mem_toFinset.2 (List.mem_map_of_mem (T2 e he))
  ·intro i hi j hj hij
   obtain ⟨R8, u0, rfl⟩ := S8 i hi
   obtain ⟨b6, X3, rfl⟩ := S8 j hj
   have J9 : (R8, X4 TD R8 I7) ≠ (b6, X4 TD b6 I7) :=
    fun T9 => hij (by rw [(Prod.mk.inj T9).1])
   rcases Y0 pr _ U4 _ (List.mem_map_of_mem (f := fun e => (e, X4 TD e I7)) u0)
    _ (List.mem_map_of_mem (f := fun e => (e, X4 TD e I7)) X3) J9 with h1 | h1
   ·exact F92 r9 X2 hL D0 (T2 _ u0) (T2 _ X3) hij h1
   ·exact S66 N4 (q0 T) (F92 r9 X2 hL D0 (T2 _ X3) (T2 _ u0) (Ne.symm hij) h1)
  ·intro hb i hi
   obtain ⟨R8, u0, rfl⟩ := S8 i hi
   rw [hb] at O5
   simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at O5
   exact m56 r9 X2 hL D0 (T2 _ u0)
    (O5 _ (List.mem_map_of_mem (f := fun e => (e, X4 TD e I7)) u0))
 have h1 := m7.2 _ β W2
 rw [List.toFinset_card_of_nodup M1, List.toFinset_card_of_nodup Q1] at h1
 simp only [List.length_map] at h1
 have h2 : b + 2 < len + C.length + b0 β := by rw [← Nat.blt_eq]; exact V1
 omega
end k93
theorem X95 (i : Nat) {l₁ l₂ : List V5} (hs : l₁.Sublist l₂) : ∀ (B2 I7 k9 o4 : Nat),
    (B2.testBit i = true → k9.testBit i = true) → (I7.testBit i = true → o4.testBit i = true) →
    ((acc l₁ B2 I7).1.testBit i = true → (acc l₂ k9 o4).1.testBit i = true) ∧
    ((acc l₁ B2 I7).2.testBit i = true → (acc l₂ k9 o4).2.testBit i = true) := by
  induction hs with
  | slnil => intro B2 I7 k9 o4 h1 h2; exact ⟨h1, h2⟩
  | cons a _ h9 =>
    intro B2 I7 k9 o4 h1 h2
    simp only [acc]
    apply h9
    · intro h; rw [b9, h1 h]; rfl
    · intro h; rw [b9, h2 h]; rfl
  | cons_cons a _ h9 =>
    intro B2 I7 k9 o4 h1 h2
    simp only [acc]
    apply h9
    · intro h
      rw [b9] at h ⊢
      rcases Bool.or_eq_true_iff.1 h with h | h
      · rw [h1 h]; rfl
      · rw [h, Bool.or_true]
    · intro h
      rw [b9, i9] at h ⊢
      rcases Bool.or_eq_true_iff.1 h with h | h
      · rw [h2 h]; rfl
      · rw [Bool.and_eq_true] at h
        rw [h1 h.1, h.2]; simp
theorem G83 (g : V5) : ∀ (l : List V5) (B2 I7 : Nat), acc (l ++ [g]) B2 I7 =
    (Nat.lor (acc l B2 I7).1 g.2.2.2.2, Nat.lor (acc l B2 I7).2 (Nat.land (acc l B2 I7).1 g.2.2.2.2))
  | [], _, _ => rfl
  | e :: l, B2, I7 => by
    rw [List.cons_append]
    simp only [acc]
    exact G83 g l _ _
theorem D46 (k : Bool) (w : Nat) (L : List V5) : (f3 k w L).Sublist L := by
 cases k
 ·exact List.filter_sublist
 ·exact List.Sublist.refl _
theorem d73 {k : Bool} {w : Nat} {L : List V5} {e : V5} (he : e ∈ L) (h : (k || !(Nat.beq e.1 w)) = true) :
  e ∈ f3 k w L := by
 cases k
 ·rw [Bool.false_or] at h
  exact List.mem_filter.2 ⟨he, h⟩
 ·exact he
theorem X48 {S : List Nat} {x : Nat} (h : M0 S x = false) : x ∉ S := by
 intro hx
 have h1 : S.any (fun v => Nat.beq v x) = true := List.any_eq_true.2 ⟨x, hx, Nat.beq_refl x⟩
 unfold M0 at h
 rw [h1] at h
 simp at h
def O2 (TD : V5) (L : List V5) (n B2 I7 b' x : Nat) (a d g : V5) (R4 l0 : Bool) : Bool :=
  (fun C : List V5 => C.all (fun e => (R4 || !(Nat.beq e.1 a.1)) && (l0 || !(Nat.beq e.1 d.1))) &&
    i7 TD C (Nat.lor I7 (Nat.land B2 g.2.2.2.2)) (n + 1 - (b0 (!R4) + b0 (!l0))) b' (Nat.beq (x % 2) 1))
  (O4 (g :: L) (x / 2))
theorem T62 {T : Nat} {TD : V5} {L : List V5} {a d g : V5} {R4 l0 : Bool} {b' t x : Nat}
  (r9 : TD.1 = T) (X2 : Good TD) (M1 : (L.map Prod.fst).Nodup) (b7 : g.1 ∉ L.map Prod.fst)
  (d9 : ∀ e ∈ C2 L a d g R4 l0, Good e) (o47 : ((C2 L a d g R4 l0).map Prod.fst).Nodup)
  (h : O2 TD L L.length (acc L 0 0).1 (acc L 0 0).2 b' x a d g R4 l0 = true) :
  ¬ i1 N4 r4 T ((C2 L a d g R4 l0).map Prod.fst).toFinset b' t := by
 unfold O2 at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨hm, hf⟩ := h
 refine r15 r4 t r9 X2 d9 o47 (C := O4 (g :: L) (x / 2)) ?_ ?_ ?_ ?_ hf
 ·intro e he
  have A8 := (G4 (g :: L) (x / 2)).subset he
  rcases List.mem_cons.1 A8 with rfl | heL
  ·exact List.mem_append_right _ (List.mem_singleton_self _)
  ·have hc := List.all_eq_true.1 hm e he
   rw [Bool.and_eq_true] at hc
   exact List.mem_append_left _ (d73 (d73 heL hc.1) hc.2)
 ·exact (List.nodup_cons.2 ⟨b7, M1⟩).sublist ((G4 (g :: L) (x / 2)).map Prod.fst)
 ·intro i hi
  have hs : (C2 L a d g R4 l0).Sublist (L ++ [g]) :=
   ((D46 l0 d.1 _).trans (D46 R4 a.1 L)).append_right [g]
  have h2 := (X95 i hs 0 0 0 0 id id).2 hi
  rw [G83] at h2
  exact h2
 ·have h1 := T3 R4 a.1 L M1
  have h2 := T3 l0 d.1 (f3 R4 a.1 L) (e99 R4 a.1 L M1)
  show L.length + 1 - (b0 (!R4) + b0 (!l0)) ≤ (f3 l0 d.1 (f3 R4 a.1 L) ++ [g]).length
  rw [List.length_append, List.length_singleton]
  omega
def F4 (TD : V5) (d5 : List (List (List N8))) (N0 : Nat) (L : List V5) (n B2 I7 : Nat) (a d g : V5) (G : Nat)
    (R4 l0 : Bool) (m b' t : Nat) (f : Bool) (H : Nat) : Option Nat :=
  cond f (some H) (cond (M0 (L.map Prod.fst) G) (some H)
    (cond (Nat.beq (H % 8) 7)
      (cond (O2 TD L n B2 I7 b' (H / 8 % 2 ^ (n + 2)) a d g R4 l0) (some (H / 2 ^ (n + 5))) none)
      (cond (t4 TD d5 N0 m (C2 L a d g R4 l0) b' t H) (some (d32 N0 m H)) none)))
theorem n0 {TD : V5} {d5 : List (List (List N8))} {N0 : Nat} {L : List V5} {n B2 I7 : Nat} {a d g : V5}
    {G : Nat} {R4 l0 : Bool} {m b' t : Nat} {f : Bool} {H r : Nat}
    (h : F4 TD d5 N0 L n B2 I7 a d g G R4 l0 m b' t f H = some r) (hb : M0 (L.map Prod.fst) G = false) :
    f = true ∨ (∃ c x, l1 TD d5 (C2 L a d g R4 l0) b' t c x = true) ∨
      ∃ x, O2 TD L n B2 I7 b' x a d g R4 l0 = true := by
  cases f
  · cases h7 : Nat.beq (H % 8) 7
    · cases hk : t4 TD d5 N0 m (C2 L a d g R4 l0) b' t H
      · unfold F4 at h
        rw [hb, h7, hk] at h
        cases h
      · exact Or.inr (Or.inl ⟨_, _, hk⟩)
    · cases hc : O2 TD L n B2 I7 b' (H / 8 % 2 ^ (n + 2)) a d g R4 l0
      · unfold F4 at h
        rw [hb, h7, hc] at h
        cases h
      · exact Or.inr (Or.inr ⟨_, hc⟩)
  · exact Or.inl rfl
def K7 (TD : V5) (d5 : List (List (List N8))) (N0 : Nat) (L : List V5) (n B2 I7 b' t B9 sd : Nat) (a d : V5)
    (c : Bool) (H : Nat) : Option Nat :=
  t9 (F4 TD d5 N0 L n B2 I7 a d (M6 c a d) (u7 c a.1 d.1) false false (n - 1) b' t
      (Y5 n b' B9 sd (M6 c a d) false false) H) fun H1 =>
  t9 (F4 TD d5 N0 L n B2 I7 a d (M6 c a d) (u7 c a.1 d.1) true false n b' t
      (Y5 n b' B9 sd (M6 c a d) true false) H1) fun H2 =>
  t9 (F4 TD d5 N0 L n B2 I7 a d (M6 c a d) (u7 c a.1 d.1) false true n b' t
      (Y5 n b' B9 sd (M6 c a d) false true) H2) fun X85 =>
  F4 TD d5 N0 L n B2 I7 a d (M6 c a d) (u7 c a.1 d.1) true true (n + 1) b' t
      (Y5 n b' B9 sd (M6 c a d) true true) X85
def M3 (T : Nat) (TD : V5) (d5 : List (List (List N8))) (k : List V5 × Bool) (b t : Nat) : Prop :=
  k.2 = true ∨ (∃ cc x, l1 TD d5 k.1 b t cc x = true) ∨
    ((∀ e ∈ k.1, Good e) → (k.1.map Prod.fst).Nodup → ¬ i1 N4 r4 T (k.1.map Prod.fst).toFinset b t)
theorem J8 {T : Nat} {TD : V5} {d5 : List (List (List N8))} {L : List V5} {a d g : V5} {R4 l0 : Bool}
    {b' t : Nat} {f : Bool} (r9 : TD.1 = T) (X2 : Good TD) (M1 : (L.map Prod.fst).Nodup)
    (b7 : g.1 ∉ L.map Prod.fst)
    (e : f = true ∨ (∃ c x, l1 TD d5 (C2 L a d g R4 l0) b' t c x = true) ∨
      ∃ x, O2 TD L L.length (acc L 0 0).1 (acc L 0 0).2 b' x a d g R4 l0 = true) :
    M3 T TD d5 (C2 L a d g R4 l0, f) b' t := by
  rcases e with e | e | ⟨x, e⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (fun hg l9 => T62 r9 X2 M1 b7 hg l9 e))
theorem j95 {T : Nat} {TD : V5} {d5 : List (List (List N8))} {N0 : Nat} {L : List V5} {b' t B9 sd : Nat}
  {a d : V5} {c : Bool} {H r : Nat} (r9 : TD.1 = T) (X2 : Good TD) (M1 : (L.map Prod.fst).Nodup)
  (h : K7 TD d5 N0 L L.length (acc L 0 0).1 (acc L 0 0).2 b' t B9 sd a d c H = some r) :
  ∀ k ∈ l7 L L.length b' B9 sd a d c, M3 T TD d5 k b' t := by
 intro k hk
 unfold l7 at hk
 cases hb : M0 (L.map Prod.fst) (u7 c a.1 d.1)
 ·rw [hb] at hk
  have b7 : (M6 c a d).1 ∉ L.map Prod.fst := by rw [E0]; exact X48 hb
  unfold K7 at h
  obtain ⟨H1, h1, h⟩ := Y1 h
  obtain ⟨H2, h2, h⟩ := Y1 h
  obtain ⟨X85, U8, k1⟩ := Y1 h
  have e1 := J8 r9 X2 M1 b7 (n0 h1 hb)
  have e2 := J8 r9 X2 M1 b7 (n0 h2 hb)
  have j0 := J8 r9 X2 M1 b7 (n0 U8 hb)
  have p6 := J8 r9 X2 M1 b7 (n0 k1 hb)
  obtain ⟨l0, -, hk⟩ := List.mem_flatMap.1 hk
  obtain ⟨R4, -, rfl⟩ := List.mem_map.1 hk
  cases l0 <;> cases R4
  ·exact e1
  ·exact e2
  ·exact j0
  ·exact p6
 ·rw [hb] at hk
  simp at hk
def S6 (TD : V5) (d5 : List (List (List N8))) (N0 : Nat) (L : List V5) (n B2 I7 b' t E1 : Nat) :
    List (V5 × V5) → Nat → Option Nat
  | [], H => some H
  | p :: f4, H =>
    t9 (K7 TD d5 N0 L n B2 I7 b' t (P9 E1 I7 p.1) (P9 E1 I7 p.2) p.1 p.2 false H) fun H1 =>
    t9 (K7 TD d5 N0 L n B2 I7 b' t (P9 E1 I7 p.1) (P9 E1 I7 p.2) p.1 p.2 true H1) fun H2 =>
    S6 TD d5 N0 L n B2 I7 b' t E1 f4 H2
theorem R58 {T : Nat} {TD : V5} {d5 : List (List (List N8))} {N0 : Nat} {L : List V5} {b' t E1 : Nat}
    (r9 : TD.1 = T) (X2 : Good TD) (M1 : (L.map Prod.fst).Nodup) :
    ∀ (f4 : List (V5 × V5)) (H r : Nat),
    S6 TD d5 N0 L L.length (acc L 0 0).1 (acc L 0 0).2 b' t E1 f4 H = some r →
    ∀ p ∈ f4, ∀ k ∈ n8 L L.length b' (P9 E1 (acc L 0 0).2 p.1) (P9 E1 (acc L 0 0).2 p.2) p.1 p.2,
      M3 T TD d5 k b' t
  | [], _, _, _, p, hp, _, _ => by simp at hp
  | p0 :: f4, H, r, h, p, hp, k, hk => by
    unfold S6 at h
    obtain ⟨H1, h1, h⟩ := Y1 h
    obtain ⟨H2, h2, U8⟩ := Y1 h
    rcases List.mem_cons.1 hp with rfl | hp
    · unfold n8 at hk
      rcases List.mem_append.1 hk with hk | hk
      · exact j95 r9 X2 M1 h1 k hk
      · exact j95 r9 X2 M1 h2 k hk
    · exact R58 r9 X2 M1 f4 H2 r U8 p hp k hk
def W0 (TD : V5) (d5 : List (List (List N8))) (N0 : Nat) (L : List V5) (n b t E1 B2 I7 I3 w5 H : Nat) :
    Option Nat :=
  t9 (match t with
      | 0 => some H
      | t' + 1 => W6 TD d5 N0 L n b t' I3 w5 L H) fun H1 =>
  match b with
  | 0 => some H1
  | b' + 1 => S6 TD d5 N0 L n B2 I7 b' t E1 (K3 L) H1
theorem l14 {T : Nat} {TD : V5} {d5 : List (List (List N8))} {N0 : Nat} {L : List V5} {b t E1 I3 w5 H r : Nat}
    (r9 : TD.1 = T) (X2 : Good TD) (M1 : (L.map Prod.fst).Nodup)
    (h : W0 TD d5 N0 L L.length b t E1 (acc L 0 0).1 (acc L 0 0).2 I3 w5 H = some r) :
    ∀ k ∈ l5 L L.length b t E1 (acc L 0 0).2 I3 w5, M3 T TD d5 (k.1, k.2.2.2) k.2.1 k.2.2.1 := by
  intro k hk
  unfold W0 at h
  obtain ⟨H1, h1, h2⟩ := Y1 h
  unfold l5 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      unfold m4 at hc
      obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
      rcases P78 L H H1 h1 a ha c hc with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      unfold C8 at hc
      obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
      exact R58 r9 X2 M1 (K3 L) H1 r h2 p hp c hc
def v7 (T : Nat) (d5 : List (List (List N8))) (N0 : Nat) (e : N8 × Nat) : Bool :=
  e.1.1.all (fun w => Nat.ble w k4) && e.1.1.any (fun w => w != T) && e6 e.1.1 &&
    (fun L : List V5 => (W0 (mkD T) d5 N0 L L.length e.1.2.1 e.1.2.2 (mkD T).2.2.2.2 (acc L 0 0).1 (acc L 0 0).2
      (Nat.land (mkD T).2.1 (mkD T).2.2.2.2) (nl L 0) e.2).isSome) (e.1.1.map x92)
theorem Z96 (T : Nat) (r9 : T < 2 ^ 64) (X : List (List (List (N8 × Nat)))) (N0 : Nat)
    (g2 : (C9 X).all (v7 T (w3 X) N0) = true) :
    ∀ e ∈ (C9 X).map Prod.fst, ¬ v3 T e.1 e.2.1 e.2.2 := by
  have X2 : Good (mkD T) := t5 r9
  suffices H : ∀ n, ∀ e ∈ (C9 X).map Prod.fst, e.2.1 + e.2.2 < n → ¬ v3 T e.1 e.2.1 e.2.2 from
    fun e he => H _ e he (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro e _ h; omega
  | succ n h9 =>
    intro e he V1 V0
    obtain ⟨⟨⟨S, b, t⟩, hs⟩, g8, rfl⟩ := List.mem_map.1 he
    have l9 := List.all_eq_true.1 g2 _ g8
    simp only [v7, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, bne_iff_ne, ne_eq] at l9
    obtain ⟨⟨⟨hb, ⟨w, hw, e79⟩⟩, M1⟩, hk⟩ := l9
    have s8 : ((S.map mkD).map Prod.fst).Nodup := by rw [n6]; exact O21 S M1
    have u8 : ∀ w ∈ S, w < 2 ^ 64 := by
      intro w hw
      have := Nat.le_of_ble_eq_true (hb w hw)
      rw [F5] at this
      exact Nat.lt_of_le_of_lt this (Nat.sub_lt (Nat.two_pow_pos 64) Nat.one_pos)
    rw [D10 S u8] at hk
    obtain ⟨F12, hk⟩ := y13 hk
    have hL : ∀ e ∈ S.map mkD, Good e := by
      intro e he
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 he
      exact t5 (u8 w hw)
    have S86 : ∀ c b' t', (c, b', t') ∈ Q8 S b t → b' + t' < b + t → v3 T c b' t' → False := by
      intro c b' t' hc H54 Z6
      have D0 : (c, b', t') ∈ (n5 (S.map mkD) b t).map (fun k => (k.1.map Prod.fst, k.2)) := by
        rw [y35, n6]; exact hc
      obtain ⟨⟨x9, T7, t''⟩, L3, I8⟩ := List.mem_map.1 D0
      simp only [Prod.mk.injEq] at I8
      obtain ⟨rfl, rfl, rfl⟩ := I8
      have d9 := d48 hL L3
      have w0 := M96 s8 L3
      rw [← V20 (S.map mkD) (S.map mkD).length b t (mkD T).2.2.2.2 (acc (S.map mkD) 0 0).2
        (Nat.land (mkD T).2.1 (mkD T).2.2.2.2) (nl (S.map mkD) 0)] at L3
      obtain ⟨⟨L2, r29, t2, f⟩, z59, O30⟩ := List.mem_map.1 L3
      simp only [Prod.mk.injEq] at O30
      obtain ⟨rfl, rfl, rfl⟩ := O30
      rcases l14 rfl X2 s8 hk _ z59 with hf | ⟨Z37, x0, W5⟩ | hfast
      · rcases u92 (TD := mkD T) s8 z59 hf with hc | hc | hc
        · exact a4 r4 _ _ w0 hc Z6
        · exact X7 r4 _ _ rfl X2 d9 hc Z6
        · exact U5 r4 _ _ rfl X2 d9 hc Z6
      · refine Z28 (T := T) rfl X2 d9 w0 (fun e2 W46 C16 => h9 e2 (A70 W46) ?_) W5 Z6
        rw [C16]
        simp only at V1 ⊢
        omega
      · exact hfast d9 w0 Z6
    rcases p65 N4 r4 T V0 with h1 | ⟨t', S', rfl, o2, j3⟩ | ⟨b', S', rfl, o2, j3⟩
    · have : w ∈ S.toFinset := List.mem_toFinset.2 hw
      rw [h1, Finset.mem_singleton] at this
      exact e79 this
    · obtain ⟨c, hc, P8⟩ := y92 u8 o2
      refine S86 c b t' ?_ (by omega) (by show i1 N4 r4 T c.toFinset b t'; rw [P8]; exact j3)
      unfold Q8
      exact List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩)
    · obtain ⟨c, hc, P8⟩ := l71 u8 o2
      refine S86 c b' t ?_ (by omega) (by show i1 N4 r4 T c.toFinset b' t; rw [P8]; exact j3)
      unfold Q8
      exact List.mem_append_right _ (List.mem_map.2 ⟨c, hc, rfl⟩)
theorem r94 (T B : Nat) (r9 : T < 2 ^ 64) (l4 : T ≠ 0 ∧ T ≠ 2 ^ 64 - 1) (Z5 : T ∉ Q0)
    (X : List (List (List (N8 × Nat)))) (d5 : List (List (List N8))) (d2 : d5 = w3 X) (N0 : Nat)
    (g2 : X.all (fun I7 => I7.all (fun B2 => B2.all (v7 T d5 N0))) = true) (d8 : Nat)
    (I4 : N7 (mkD T) ((C9 X).map Prod.fst) (N6 B) d8 = true) :
    ∀ s, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x => T.testBit (PEqualNP.MetaComplexity.tableIndex x)) s →
      B + 1 ≤ s := by
  subst d2
  have Y2 := C66 _ X g2
  intro s hs
  by_contra V1
  obtain ⟨Y6, o, hg, r23, H9, H54⟩ := U15 T s r9 hs
  obtain ⟨L, j5, y30, x6, s6⟩ := f92 T l4.1 Y6 o hg H9
  obtain ⟨x9, l9, hle, hlast⟩ := normalize T l4 L j5 x6 s6
  rcases hlast with ⟨_, n62⟩ | hlast
  · exact Z5 n62
  have V0 := r6 T x9 Q0 l9 p8 (Or.inr hlast)
  have hsum := x8 x9
  have J7 := j20 N4 r4 T V0 (B - F6 x9) (by omega)
  have g8 : ((Q0.filter (w8 T x9)), B - F6 x9, F6 x9) ∈ f2 B :=
    List.mem_flatMap.2 ⟨_, Q3 _ Q0, List.mem_map.2 ⟨F6 x9, List.mem_range.2 (by omega), rfl⟩⟩
  rw [← L27] at g8
  obtain ⟨⟨R, b', t'⟩, hk, I8⟩ := List.mem_map.1 g8
  simp only [Prod.mk.injEq] at I8
  obtain ⟨e1, rfl, rfl⟩ := I8
  obtain ⟨H, W5⟩ := q7 _ _ _ _ I4 _ hk
  have O9 := g54 (T := T) rfl (t5 r9) (r79 hk) (j94 hk)
    (fun e he _ => Z96 T r9 X N0 Y2 e he) W5
  rw [e1] at O9
  exact O9 J7
end v5
namespace X34
open A5 S5 V7 v8 P3 v5
open PEqualNP.CircuitLowerBounds in
theorem b20 (g : L5) : (P6 g).1 = g.1 := by
 obtain ⟨o, l⟩ := g
 cases o <;> rfl
theorem W81 (g : L5) : z6 (P6 g) = z6 g := by
 unfold z6
 rw [b20]
theorem l3 (T : Nat) : ∀ (L : List L5) (C : List Nat), F6 (Q6 T C L) ≤ F6 L
  | [], _ => Nat.le_refl _
  | g :: L, C => by
      rw [L6]
      have h1 := l3 T L C
      have h2 := l3 T L (C ++ [m2 g])
      split
      · show _ ≤ cond (z6 g) 1 0 + F6 L
        cases z6 g <;> simp only [cond] <;> omega
      · split
        · show cond (z6 (P6 g)) 1 0 + F6 _ ≤ cond (z6 g) 1 0 + F6 L
          rw [W81]
          omega
        · show _ ≤ cond (z6 g) 1 0 + F6 L
          cases z6 g <;> simp only [cond] <;> omega
open PEqualNP.CircuitLowerBounds in
theorem K87 : ∀ (Y6 : List Gate) (w : List Nat) (o : Nat),
    F6 (Z4 w Y6) = PEqualNP.NotBracket.notCount ⟨Y6, o⟩
  | [], _, _ => rfl
  | g :: Y6, w, o => by
      have h9 := K87 Y6 (S2 w g) o
      simp only [PEqualNP.NotBracket.notCount, List.filter_cons] at h9 ⊢
      show cond (z6 (g.op, g.inputs.map fun i => w.getD i 0)) 1 0 + F6 (Z4 (S2 w g) Y6) = _
      rw [h9]
      obtain ⟨op, i6⟩ := g
      cases op <;> simp [z6] <;> omega
open PEqualNP.CircuitLowerBounds in
theorem X98 (T : Nat) (r9 : T < 2 ^ 64) (C : Circuit) (X9 : PEqualNP.MetaComplexity.FanInTwo C)
    (C5 : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = T.testBit (PEqualNP.MetaComplexity.tableIndex x)) :
    (∀ g ∈ C.gates, u6 g.op ∧ g.inputs.length ≤ 2) ∧ (S0 C.gates).getD C.output 0 = T ∧
      ∀ v ∈ S0 C.gates, v < 2 ^ 64 := by
  have H7 : ∀ g ∈ C.gates, u6 g.op := by
    intro g hg
    have := (X9 g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact this
  have V1 := (d0 0 (by decide) C.gates Q0 _ H7 rfl p8).2
  refine ⟨fun g hg => ⟨H7 g hg, (X9 g hg).2⟩, ?_, V1⟩
  apply W4 _ _ (Y3 _ V1 _) r9
  intro p hp
  have hw := (d0 p hp C.gates Q0 (z2 p) H7 (C84 p hp) p8).1
  have he : C.eval (z2 p) = T.testBit (PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => p.testBit i)) :=
    C5 (fun i : Fin 6 => p.testBit i)
  rw [B84 p hp] at he
  rw [← he, T6]
  show _ = (C.wires (z2 p)).getD C.output false
  unfold Circuit.wires
  rw [← hw]
open PEqualNP.CircuitLowerBounds in
theorem R67 (T B o0 : Nat) (r9 : T < 2 ^ 64) (l4 : T ≠ 0 ∧ T ≠ 2 ^ 64 - 1) (Z5 : T ∉ Q0)
  (X : List (List (List (N8 × Nat)))) (d5 : List (List (List N8))) (d2 : d5 = w3 X) (N0 : Nat)
  (g2 : X.all (fun I7 => I7.all (fun B2 => B2.all (v7 T d5 N0))) = true) (d8 : Nat)
  (I4 : N7 (mkD T) ((C9 X).map Prod.fst) ((N6 B).filter (fun k => Nat.ble k.2.2 o0)) d8 = true)
  (C : Circuit) (X9 : PEqualNP.MetaComplexity.FanInTwo C) (b8 : C.size ≤ B)
  (hnot : PEqualNP.NotBracket.notCount C ≤ o0)
  (C5 : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = T.testBit (PEqualNP.MetaComplexity.tableIndex x)) : False := by
 subst d2
 have Y2 := C66 _ X g2
 obtain ⟨hg, H9, _⟩ := X98 T r9 C X9 C5
 obtain ⟨h1, h2, U8, k1⟩ := O1 C.gates Q0
 have x6 : ∀ g ∈ Z4 Q0 C.gates, u6 g.1 ∧ g.2.length ≤ 2 := by
  intro g hg'
  obtain ⟨V6, l8, e1, e2⟩ := k1 g hg'
  rw [e1, e2]; exact hg V6 l8
 have s6 : T ∈ Q0 ++ R7 (Z4 Q0 C.gates) := by
  rw [h2]
  rw [S0, List.getD_eq_getElem?_getD] at H9
  cases h : (C.gates.foldl S2 Q0)[C.output]? with
  | none => rw [h] at H9; exact absurd H9.symm l4.1
  | some v => rw [h] at H9; subst H9; exact List.mem_of_getElem? h
 have z4 : ∀ x ∈ Q0, d1 Q0 x := fun x hx => Or.inl hx
 have l9 := N1 T (Z4 Q0 C.gates) Q0 Q0 Q0 h1 z4 x6 p8 (fun x hx => hx) (fun x hx _ => hx)
 have hle := w4 T (Z4 Q0 C.gates) Q0
 have q8 := l3 T (Z4 Q0 C.gates) Q0
 rw [K87 C.gates Q0 C.output] at q8
 have hlast : (R7 (Q6 T Q0 (Z4 Q0 C.gates))).getLast? = some T := by
  by_cases he : Q6 T Q0 (Z4 Q0 C.gates) = []
  ·exact absurd (u5 T l4.1 l4.2 _ Q0 Q0 h1 z4 s6 he) Z5
  ·exact p4 T _ Q0 he
 have h88 : C.size = C.gates.length := rfl
 have a45 : PEqualNP.NotBracket.notCount ⟨C.gates, C.output⟩ ≤ o0 := hnot
 generalize Q6 T Q0 (Z4 Q0 C.gates) = x9 at l9 hle q8 hlast
 have V0 := r6 T x9 Q0 l9 p8 (Or.inr hlast)
 have hsum := x8 x9
 have J7 := j20 N4 r4 T V0 (B - F6 x9) (by omega)
 have g8 : ((Q0.filter (w8 T x9)), B - F6 x9, F6 x9) ∈ f2 B :=
  List.mem_flatMap.2 ⟨_, Q3 _ Q0, List.mem_map.2 ⟨F6 x9, List.mem_range.2 (by omega), rfl⟩⟩
 rw [← L27] at g8
 obtain ⟨⟨R, b', t'⟩, hk, I8⟩ := List.mem_map.1 g8
 simp only [Prod.mk.injEq] at I8
 obtain ⟨e1, rfl, rfl⟩ := I8
 have Q14 : (R, B - F6 x9, F6 x9) ∈ (N6 B).filter (fun k => Nat.ble k.2.2 o0) :=
  List.mem_filter.2 ⟨hk, by show Nat.ble (F6 x9) o0 = true; rw [Nat.ble_eq]; omega⟩
 obtain ⟨H, W5⟩ := q7 _ _ _ _ I4 _ Q14
 have O9 := g54 (T := T) rfl (t5 r9) (r79 hk) (j94 hk)
  (fun e he _ => Z96 T r9 X N0 Y2 e he) W5
 rw [e1] at O9
 exact O9 J7
end X34
namespace U
open A5 S5 V7 v8 P3 v5 X34
def T : Nat := 361850981887360955
def B : Nat := 12
def o0 : Nat := 2
def N0 : Nat := 12
def W : List (List (List Nat)) := [[[0x373700003737, 0x505050505053737, 0x5050505050537ff, 0x505050537373737, 0x505373705053737, 0x3232323232323232, 0x3333373733333737, 0x3700370037003700], [0x3737373700000000, 0x3737373737373737, 0x8080808080808080, 0x8800880088008800, 0x8888000088880000, 0x8888888800000000, 0x8888888888888888, 0x8c8c8c8c8c8c8c8c], [0xa0a0a0a0a0a0a0a0, 0xa8a88888a8a88888, 0xa8a8a8a8a8a8a8a8, 0xaa00aa00aa00aa00, 0xaa888888aa888888, 0xaa88aa88aa88aa88, 0xaaaa0000aaaa0000, 0xaaaa888888888888], [0xaaaa8888aaaa8888, 0xaaaaaaaa00000000, 0xaaaaaaaa88008800, 0xaaaaaaaa88888888, 0xaaaaaaaaa0a0a0a0, 0xaaaaaaaaaa00aa00, 0xaaaaaaaaaaaa0000, 0xaaaaaaaaaaaa8888], [0xaaaaaaaaaaaaaa00, 0xaaaaaaaaaaaaaaaa, 0xbfaabfaabfaabfaa, 0xbfbfbfbfbfbfbfbf, 0xc0c0c0c0c0c0c0c0, 0xc8c88888c8c88888, 0xc8c8c8c800000000, 0xc8c8c8c8c8c8c8c8], [0xcc00cc00cc00cc00, 0xcc880000cc880000, 0xcc888888cc888888, 0xcc88cc88cc00cc00, 0xcc88cc88cc88cc88, 0xccc0ccc0ccc0ccc0, 0xccc8ccc8cc00cc00, 0xccc8ccc8ccc8ccc8], [0xcccc0000cccc0000, 0xcccc888888888888, 0xcccc8888cccc8888, 0xccccc8c8ccccc8c8, 0xcccccc00cccccc00, 0xcccccc88cccccc88, 0xccccccc8ccccccc8, 0xcccccccc00000000], [0xcccccccc88888888, 0xccccccccc0c0c0c0, 0xccccccccc8c8c8c8, 0xcccccccccc00cc00, 0xcccccccccc88cc88, 0xccccccccccc0ccc0, 0xccccccccccc8ccc8, 0xcccccccccccc0000]],
 [[0xcccccccccccc8888, 0xccccccccccccc0c0, 0xccccccccccccc8c8, 0xcccccccccccccc00, 0xcccccccccccccc88, 0xccccccccccccccc0, 0xccccccccccccccc8, 0xcccccccccccccccc], [0xeaeaeaeaeaeaeaea, 0xecececececececec, 0xee00ee00ee00ee00, 0xeeaaeeaaeeaaeeaa, 0xeecceecceecceecc, 0xeeeaeeeaeeeaeeea, 0xeeee0000eeee0000, 0xeeeeaaaaeeeeaaaa], [0xeeeecccceeeecccc, 0xeeeeee00eeeeee00, 0xeeeeeeaaeeeeeeaa, 0xeeeeeeeeaaaaaaaa, 0xeeeeeeeecccccccc, 0xeeeeeeeeeeaaeeaa, 0xeeeeeeeeeeeeaaaa, 0xeeeeeeeeeeeecccc], [0xeeeeeeeeeeeeeeaa, 0xeeeeeeeeeeeeeeee, 0xf000f000f000f000, 0xf0f00000f0f00000, 0xf0f0f0f000000000, 0xf0f0f0f0f0f0c0c0, 0xf0f0f0f0f0f0f000, 0xf0f0f0f0f0f0f0f0], [0xf8f0f8f0f8f0f8f0, 0xf8f88888f8f88888, 0xf8f8f0f0f8f8f0f0, 0xf8f8f8f8f0f0f0f0, 0xf8f8f8f8f8f8f8f8, 0xfa00fa00fa00fa00, 0xfaaafaaafaaafaaa, 0xfaf0faf0faf0faf0], [0xfafa0000fafa0000, 0xfafa3232fafa0000, 0xfafa8888fafa8888, 0xfafaaaaafafaaaaa, 0xfafac8c8fafac8c8, 0xfafaf0f0fafaf0f0, 0xfafaf8f8fafaf8f8, 0xfafafafa00000000], [0xfafafafaaaaaaaaa, 0xfafafafac8c8c8c8, 0xfafafafaf0f0f0f0, 0xfafafafafafa0000, 0xfafafafafafac800, 0xfafafafafafac8c8, 0xfafafafafafaeaea, 0xfafafafafafaf0f0], [0xfafafafafafaf8f8, 0xfafafafafafafa00, 0xfafafafafafafaaa, 0xfafafafafafafaf0, 0xfafafafafafafafa, 0xfc00fc00fc00fc00, 0xfcf0fcf0fcf0fcf0, 0xfcfcccccfcfccccc]],
 [[0xfcfcfcfccccccccc, 0xfcfcfcfcfcfcfcfc, 0xfe00fe00fe00fe00, 0xfefafefafefafefa, 0xfefe0000fefe0000, 0xfefeccccfefecccc, 0xfefefefe00000000, 0xfefefefecccccccc], [0xfefefefefefecccc, 0xfefefefefefefefe, 0xff000000ff000000, 0xff00cc00ff00cc00, 0xff00ff0000000000, 0xff00ff00cc00cc00, 0xff00ff00ff00cc00, 0xff00ff00ff00ff00], [0xff80ff80ff80ff80, 0xff888888ff888888, 0xff88ff00ff88ff00, 0xff88ff88ff00ff00, 0xff88ff88ff88ff88, 0xffa0ffa0ffa0ffa0, 0xffaa0000ffaa0000, 0xffaaaaaaffaaaaaa], [0xffaacc88ffaacc88, 0xffaaeeaaffaaeeaa, 0xffaaff00ffaaff00, 0xffaaff88ffaaff88, 0xffaaffaaff00ff00, 0xffaaffaaffaaffaa, 0xffc0ffc0ffc0ffc0, 0xffc8ffc8ffc8ffc8], [0xffccccccffcccccc, 0xffccff00ffccff00, 0xffccff88ffccff88, 0xffccffcccccccccc, 0xffccffccff00ff00, 0xffccffccffccff00, 0xffccffccffccffcc, 0xffeeff00ffeeff00], [0xffeeffaaffeeffaa, 0xfff0ff00fff0ff00, 0xfff0fff0ff00ff00, 0xfff0fff0fff0fff0, 0xfff8fff8fff8fff8, 0xfffaccc8fffaccc8, 0xfffaff00fffaff00, 0xfffaffaafffaffaa], [0xfffafffaccc8ccc8, 0xfffafffaff00ff00, 0xfffafffafffafffa, 0xffff000000000000, 0xffff0000cccc0000, 0xffff0000ffff0000, 0xffff3737ffff0000, 0xffff888888888888], [0xffff8888cccc8888, 0xffff8888ffff8888, 0xffffaaaa00000000, 0xffffaaaaaaaaaaaa, 0xffffaaaacccc8888, 0xffffaaaaeeeeaaaa, 0xffffaaaaffff0000, 0xffffaaaaffff8888]],
 [[0xffffaaaaffffaa00, 0xffffaaaaffffaaaa, 0xffffbfbfffffaaaa, 0xffffc8c8ffffc8c8, 0xffffcc00ffffcc00, 0xffffcc88ffffcc88, 0xffffccc8ffffccc8, 0xffffcccc00000000], [0xffffcccccccccccc, 0xffffccccff00cc00, 0xffffccccffff0000, 0xffffccccffff8888, 0xffffccccffffc0c0, 0xffffccccffffc8c8, 0xffffccccffffcc00, 0xffffccccffffcc88], [0xffffccccffffccc0, 0xffffccccffffccc8, 0xffffccccffffcccc, 0xffffee00ffffee00, 0xffffeeaaffffeeaa, 0xffffeeeeffffaaaa, 0xffffeeeeffffeeaa, 0xffffeeeeffffeeee], [0xfffff0f0fffff0f0, 0xfffffafaffff0000, 0xfffffafafffffafa, 0xffffff00cccccc00, 0xffffff00ff00ff00, 0xffffff00ffccff00, 0xffffff00ffffcc00, 0xffffff00ffffff00], [0xffffff37ffffff00, 0xffffff88ffffff88, 0xffffffaaffffffaa, 0xffffffccff00ff00, 0xffffffccffffff00, 0xfffffff0fffffff0, 0xfffffffafffffffa, 0xffffffff00000000], [0xffffffff80808080, 0xffffffff88008800, 0xffffffff88880000, 0xffffffff88888888, 0xffffffffaaaa0000, 0xffffffffaaaa8888, 0xffffffffaaaaaaaa, 0xffffffffc0c0c0c0], [0xffffffffc8c8c8c8, 0xffffffffcc00cc00, 0xffffffffcc88cc88, 0xffffffffccc0ccc0, 0xffffffffccc8ccc8, 0xffffffffcccc0000, 0xffffffffcccc8888, 0xffffffffcccccc00], [0xffffffffcccccc88, 0xffffffffcccccccc, 0xffffffffeeee0000, 0xffffffffeeeeeeee, 0xfffffffff0f00000, 0xfffffffff0f0f0f0, 0xfffffffffafa0000, 0xfffffffffafafafa]],
 [[0xffffffffff000000, 0xffffffffff00cc00, 0xffffffffff00ff00, 0xffffffffff88ff88, 0xffffffffffaacc88, 0xffffffffffaaffaa, 0xffffffffffc0ffc0, 0xffffffffffc8ffc8], [0xffffffffffccff00, 0xffffffffffccff88, 0xfffffffffff0ff00, 0xfffffffffff0fff0, 0xfffffffffffaff00, 0xfffffffffffafffa, 0xffffffffffff0000, 0xffffffffffff8888], [0xffffffffffffaaaa, 0xffffffffffffcc00, 0xffffffffffffcc88, 0xffffffffffffcccc, 0xfffffffffffff0f0, 0xfffffffffffffafa, 0xffffffffffffff00, 0xffffffffffffff88], [0xffffffffffffffaa, 0xfffffffffffffff0, 0xfffffffffffffffa]]]
def D9 : Nat := 9
def R94 := o5 W D9 8 0x44890f10e90ea0f20e90e90e90e90e00d941d848748756243c43a43a43a4397121db6db6db6db73ad51e64238841c4ee02fd1448f11d23a8790e91d23c4748edb6db6db6e75aa3cf847071330069444483c41d20ea07903a41d20e9074838026503b0907483a4a907883a41d20e90729520e907483968907483801e483c41d20e907483800e483b6db6db6db6db9d6a8f2f91c420e05144012644890f10e90ea0f20e90e90f10e90e90e90e005921e21d21d21d21c003243b6db6db6db6e75aa3cf847070289dc05a624487887487507907487487487487002ca0ec243a43a7121e21d21d21d21cb890e90e90e5c4876db6db6db6dd0b54797c8e210713b80d5c5123c4748ea1e43a4748f11d23b6db6db6dba16a8f3e11c1c4cc01a512243c43a43a83c83a43a43a43a4380065076121d21d3890f10e90e90e90e5c4874874872e243b6db6db6db6e75aa40be47108389dc06ae2891e23a4750f21d23a4788e91db6db6db6dceb5481f08e0e26600d2
def Z69 := o5 W D9 8 0x11448f11d23a8790e91d23c476db6db6db73ad5287c23838998031f7806e4ce99d37a674ce019933a674ce1bc37a674de99d53aa700bc015837a674ce9bd33a2f49ea9e2786f4ce9bd33a4f009c93c023003e6db6db6db73ad51e6423884a180883386f0ce19c378670ce19c338670de19c3786714e29c53c343386f0ce19c3786705e29e23c470ce1bc3386f0ce19e27c4790f11db6db6db6e1cb5479908e212760202ce59c338670de19c338670ce59c338670ce29c538670ce1bc53c343386724e29c538672ce19e238670cf13ca3c8788edb6db6db6e76fad4c8471093b00f0d385385385385385385397029c29c0bc29c29c29c29c29c0538538538b40bc0bc29e21c29c83e21e21db6db6db6db73b496a8f3211c424ee037d9c3386745e19c3392f0ce19c3392f0ce8bc338670ce19c93a270ce19c978670ce19c33c4788e19c33a2f0ce89f07c476db6db6db73b496a8f320849d8078f3c543386749e19c33c4f0ce19c338670ce19d2786750e91e43e14338670ce93c33a0f48e91e23c4f0ce19d2786750e91c01b36db6db6db9d6a8f3e11c424ec03f322283c83a07a83a83c83c83a83a83a8397103d03dc83a83a07c83a83a07a83a83b0db6db6db6db9d6a8f321648e212770181
def N71 := o5 W D9 8 0x705802b838027836db6e04e75cad4c84710933804c5700966db6dbe5ceb95aa3cc82126700778e6db6e04f95cad4c821256005c8643004f42784f09e13c27012d11e13c4784f09db6db6db6dceb95aa3cf84726601048e6db6e04e75cad4f847256005c8e6db6df2e75cad51e7c256005cdb6e04f95cad4f848a008f12243c43a43a83c83a43a43a43a43807e5076121d21d5890f10e90edb6db6db6db9d6a943211c420e2770151
def K14 := o5 W D9 8 0x36db8b3e56a7c071228023c3e2843e23c47c0e43e23c476db6db6db73b496a8f3e038998031648c1e83a8750e039a43a8750f21d43b6db6db6db9d6a7c238a01c4cc01c328c3d0ea3c8edb6db6dbc56a7c23838954021e2448788748750790748748748748701aca0ec443a43a43a439b121db6db6db6db75ad51e64238841c4ee02a31448f11d23a8790e91e23a476db6db6db75ad51e7c23838998031e9e2a29c53aa714e29e278a714e89d238a714e8bc538a714e29c9a29c538a754e89d138a748f11c538a754e29d23a4f48ea1d23b6db6db6dbad6a8f3211c424ec040364291584785005f423c2397211e11e11e11e11e11c05b443c4393611e21e11e11e11e11e11e11e11e11c053443b0db6db6db6db9d72b5479908e2127701e5
def h68 := o5 W D9 8 0x4adb6dc3a04b53e11c1c4ac00b52e8a44788e041a23c878a44788edb6db6db6e76fad4f8470713300697f36db71673ad4f8470712b002e45123c4741e83d07a4788edb6db6db6e75aac8f84707133005e43c08b14728e51c0870106a0f41ca3809628edb6db6db6f973ad51e7c07133007c7f36db70e7cad51e7c0712b002e6380fe23d8731c04736db6db7027cad4f80e255009bfe6db6df2e76fad4f80e256005c
def J70 := o5 W D9 8 0x22891e23a4750f21d23a4788edb6db6db6e75aa74f847071330063db80b324748e051923c47026c91d23a4788f11d23812648ea1c08f24790e03da23a8748e03b907a0f48e035923c47014c91d23807e48edb6db6db6e75aa3cf8470713b010c4b809f11408b36db6e1ce75aa3cf84707133804857a23c4788e055a43c4788f1488f11e23b6db6db6dc396a8f3e11c1c4cc01d54e6db6e2d0e5a9f08e0e256005da736db713872d51e7c0712b002eedb71689ad4f80e245004797013e28e51ca398730e04388794728e0279b6db6db6e04e75a9f08e0e26600f4
def s15 := o5 W D9 8 0x3f9b6db8b3e56a641083895801720f89083e21e21f01dc43e03e0380f620f20f26c43c43c43c43c438b621db6db6db6db73b496a8f320841c4ee02c322303d03a83a8381a690750750750701dcc0ec0e141d41ce8a0ea0ecc50790750750750736283b6db6db6db6e75a9908e28108389dc06ae48c1e83a8750e039983b070a1d43b628790ea1db6db6db6de2b53211c420e266010289121e21d21d41e41d21d21d21c0bf283b090e90eac4878874876db6db6db6dceb54e9908e210713b80a2c2888f08e88e88e88f08f08e88e88e063911d03d03d11d03d03d03d11e11d11db6db6db6db73ad51e7c3211c1c4ee02e51448f11d23a0f41e83d23c476db6db6db73ad5587c23838998031e2448788748750790748748748788748748748702fc90ea0ec243a43a5521e21d21d21d21caa90edb6db6db6db9d6a8f3e11c420e27701ae
def s74 := o5 W D9 8 0x11409f01607038db6db874096a64238841c4ce0129ee89221c0e3443c83c43c43c438136907602c8922b10f10f10e5c8878878876db6db6db6dcedf5a9908e210713b80b76f809700e0b1b6db71673ad4c8471083899c02362448788740f40f40f487487487031c81ec243a43a3521e21d21db6db6db6db73ad55864238841c4ee028b0781d6287287287039c071a81e81d943943d03d03811e287602d8a1db6db6db6db7cb9d6a8f320841c4ee02a9be022cdb6db873e56a8f320841c4ce00f187037c43d8398760ec1c08718730e02b9b6db6db6e04f95a990420e26600e9df01066db6dbe5cedf5a990420e2670078
def Q94 := o5 W D9 8 0x22891e23a4741e83d07a4788e91d23b6db6db6db9d6aab3e11c1c4cc01bb170226487487040c90f10e07d921d21d21e21e21d21c0f3243a8381de487907036d10ea0e90e06b903d03d21d21e21d21d21c0cf243a438196030c05d921d41cb46121cac01bc033921cac887018c90e0ea439380218ba90e4e36db6db6db6e75aa3cc84710838a1c0d0fdc07f88503ac4a016e016058160580e038db6db70e73ad51e64238841c4f001eb0f443c43c43821690788788788788788788788702cd20ec0591245621e21e21e21c3b10f10e1d8876db6db6db6e1cb5479908e210713b80db41c0578070581c6db6dc5a1cb53211c420e26700978380ab36db6e270e5aa3cc82107133803cd39b6db8b44d6a64108389580177dc07f8a1ca1cc1cc1c0e7107943943943814630760a1ca1cb850e50e50e6c287017c50edb6db6db6dc09ceb53211c420e2770192
def V25 := o5 W D9 8 0x112243c43a43a83c83a43a43c43b487090e90e09b921e21d21db6db6db6db73ad51e7c23838164ee027912243c43a43a83c83a43a43a43a43826e5076121d21d3890f10e90e90e90e5c4874874872e243b6db6db6db6e95aa3cbe47108389dc06ae2891e23a4750f21d23a4788e91db6db6db6dd2b5479f08e0e26600d289121e21d21d41e41d21d21d21d21c01b283b090e90e9c4878874874874872e243a43a4397121db6db6db6db73ad51e60238841c4ee035709110f087443a21e10f087443a21c12b221d10e887843c21d10e887049c887407a03d10e80f407a03d01e887443a21c123221d10e887032c887407b0887443a1a887843a21d10e88727110e887443938db6db6db6db6e75aa3cc85f238841c510060912243c43a07a07a07a43a43a43818e40f6121d21d3890f10e90e90e90e5c4876db6db6db6dceb55617c8e210713b80b944890f10e90e90e81e81e81e90e90e90e08f903d848748746a43c43a43a43a4397121db6db6db6db73ad55664238841c4ee03150a223c23a23a23a23c23c23a23a23823e44740f40f44740f40f40f4478474474474474470db6db6db6db9d6a8f3e17c8e0e2770199
def t42 := o5 W D9 8 0x19c3386745e19c3392f0ce19c3392f0ce8bc338670ce19c93a270ce19c979270ce19c33c4788e19c3392f88e89f079276db6db6db73b496a942f8849d8078e4e0ab89392724f21c9392764e49c93a2f24e49d1392764ec9d7493927054c49c93a2f44e49c93c8724ea1c14b28724ec9d4392764ea1db6db6db6dceb52f91c5821276021a9392724e49c938e92724e49c93c8724e49db6db6db6e1cb52f91c582126600f0a714e3a29c538a714e29c538a714e29e238a76db6db6db73b156a5f2388499803eb3c543386749e19c33c4f0ce19c338670ce19d2786750e91e43e143386748e0a5833a0f48e91e23c4f0ce19d27a4749ea1d23807e6db6db6db73ad5287c238849d8082248c1e83a8750eab21d43c8760ea1d43a876db6db6db73ad4f8471608499803c22448788748750790748748748748700fca0ec243a43a7121e21d21d21d21cb890edb6db6db6db9d6a942f91c420e277017e888907883a41d40f207483a41d20e90704fca076120e9074d120f107483a41d20e5a241d20e5a241d20e90704ec907883a41d20e90704cc9076db6db6db6db73ad51e5f238841c0b288024c
def D51 := o5 W D9 8 0x2190c05ed09e13c2784f09e13c2705dd11e13c4784f09db6db6db6dceb95aa50f847266011ab99b6db81b9d72b53e11c958017ae66db6df2e75cad5287c256005edb6e06f95cad4f848a008fbc16b2674ce9bd33a67059c1bd33a670de1bd33a6f4cea9d53a2f057c1bd33aa7056c99d17a6754f13c37a674de93d27829e49ea9c14736db6db6db9d6a942f91c4250c04399c378670ce1bc3386f0ce19c338670ce1bc3386714e29e1a19c3786714e0ab833a270cf11e238670de19c37c470cf13e238a788edb6db6db70e5aa50be471093b0103672ce19c3386f0ce19c338672ce19c338670ce29c338a7058c29e1a19c339270ce29c3396728f11c3386789e51c53c476db6db6db73b856a5f238849d807964e49c9392724eb849c93c8724e49db6db6db6dceb52f91c6a2126600da
def B45 := o5 W D9 8 0x12460f41d43a87066d21d43a8790edb6db6db6e75a9f08e2c07133006b4a30f43c8edb6db6dbc96a7c2383895401f624487887487507907487487487487064ca0ec443a43a43a43d3121db6db6db6db75ad5285f238841c4ee02a31448f11d23a8790e91e23b6db6db6dbad6a943e11c1c4cc0179c8503b08f0a03168478472e423c23c23c23c23c23830e88788726c23c43c23c23c23c23c23c23c23c2382fe6db6db6db6db9d72b54a17c8e2127701d5e07018307017b36db6e06e75cad4be4710933804ae0c0bb9b6db6f973ae56a942f88499c01e6e66db6e06f95cad4be21256005e
def C95 := o5 W D9 8 0x1bb45223c4706ad11e43c5223b6db6db6db9dc2b53e11c1c4cc0191a736db71773ad4f8470712b002f43c1b314728e51c1af0356a0f41ca382ee6db6db6db7cb9d6a943e03899803b74e6db6e1cf95aa50f80e256005ec7069c47b0e0b99b6db6db81be56a7c0712a8048e9cdb6dbe5cee15a9f01c4ac00bdb6dc5df2b53e038914011e1f1421f11e23e0721f11db6db6db6dced25aa50f80e26600ba
def S12 := o5 W D9 8 0x76c0eb923a47071c91e23837e48e91d23c4788e91c09324750e0db923c87068d11d43a47067c83d07a47064c91e2382fe48edb6db6db6e75aa50f8470713b00fa6ec0e188a0d99b6db70e73ad5287c2383899c0247a688f11e23c47073d21e23c478a44788edb6db6db70e5aa50f847071330075f2cdb6dc5e1cb53e11c1c4ac00bdcb36db713872d5287c0712b002f6db71789ad4f80e2450047dd81c314728e51cc398706bc43ca382f66db6db6db81b9d6a7c2383899803aa56db6e1d035a9f08e0e256005a
def z95 := o5 W D9 8 0x1fb03566db6dbe5cee15a97c420e2670079d39b6db8bbe56a5f10838958017a0f89083e21e21f01dc43e03e03834620f20f26c43c43c43e03e038b621db6db6db6db73b496a942f8841c4ee02c322303d03a83a8383de907507507507067cc0ec0e141d41cd8a0ea0ecc507907507507507a6283b6db6db6db6e75a97c8e2c108389dc06ae48c1e83a8750e0cd983b07121d43a8750f58a1db6db6db6de4b52f91c420e266010289121e21d21d41e41d21d21d21c0bf283b090e90e9c4878874874874872e243b6db6db6db6e75aa74be47108389dc05ca14447847447447447847847447447031c88e81e81e88e81e81e81e88f08e88e88e88e1b6db6db6db73ad5287c2f91c1c4ee031b12243c43a43a83c83a43a43a43c43a43a43a43817e4875076121d21d2a90f10e90edb6db6db6db9d6a943e11c420e2770181
def T26 := o5 W D9 8 0x72cdb6dc5e26b52f8841c4ac00bd078217143943983983840620f287287287071c60ec143943970a1c18b1439439438f0a1db6db6db6db81b9d6a5f238841c4ee0329141c300e07038db6db8740d6a5f238841c4ce012907a2488707fd10f20f10f10f10e0dfa41d8072242e443c43c43c43c438f221db6db6db6db73b856a5f238841c4ee02e1fb037601c0e36db6e2ee75a97c8e2107133804741e1038a1ca1ca1c20303fea07a07650e50f40f40e0db8a1d830ea076db6db6db6df2e75aa50be210713b80aa7ec0d99b6db70e7cad5285f1083899c01e70e0fd887b0730ec1d83835e060cc1db6db6db6e06f95a97c420e26600de
def y10 := o5 W D9 8 0x44890f10e90ea0f20e90e90e90e90e00d941d84874874e243c43a43a43a4397121d21d21cb890edb6db6db6db9d6a8f3111c420e27701ab848887443c21d10e887443c21d10e887443a21d10e907883a41d10e907443a21d10e887443a21d10e11b920ec221d10e8e221e10e887443a21c9c443a21c9c443b6db6db6db6db9d6a944797c8e21071440144c2888e88f08e88e88e88f08e88e88e88e88e88e90f10e90e88e90e88e88f08ed11c36db6db6db6e75aa511e7c238389dc06062f0456487487086c90f10e109921d21d21e21e21d21c12b243a83841648790707dd10ea0e90e0f9903d03d21d21e21d21d21c1eb243a4383ce078c0ef921d41cac6121c9c065c9d4872b221c18f24383a90e4e00862ea4392adb6db6db6db9d6a942f91c420e287033e83c10b885081c4a03b600e0580e0580e038db6db70e73ad5285f238841c4f001ef13a21e21e21c223483c43c43c43c43c43c43c4383ae907601c8903b10f10f10f10e1d8878870ec43b6db6db6db70e5aa50be47108389dc06de1f03a601c0e071b6db717872d4be471083899c02621f039e6db6dc4e1cb54a17c420e267007a
def G23 := o5 W D9 8 0x96d21c2574879248790edb6db6db70e479f08e0e06133005aca66db6e2d0e3e11c1c0c256005f94cdb6dc4e1c8f3e038184ac00bfb6dc5a267c07030914011e24487887487507907487487487487092ca0ec243a43a7121e21d21d21d21cb890e90e90e5c4876db6db6db6dd4b54797c8e210713b80d5c5123c4748ea1e43a4748f11d23b6db6db6dba96a8f3e11c1c4cc01a512243c43a43a83c83a43a43a43a4384865076121d21d3890f10e90e90e90e5c4874874872e243b6db6db6db6e75aa48be47108389dc06ae2891e23a4750f21d23a4788e91db6db6db6dceb5491f08e0e26600d2
def X86 := o5 W D9 8 0x464644f1384f691e2791e276db6db6de2b95a9f08e4aa0165b6dbe5e2b95a9f0914011e2244409cc907883a41d40f207483a41d20e907098ca076120e9070d520f10788386a90748386a907483a41c35483a41d20e127920e907483848e483a41d20e11f920edb6db6db6db6e75aa3cbe471083818510053337a41c26b483c83c83c83c8384bea0760349106b20f20f20e359079079071ac83c83c83b6db6db6db70e4797c8e21070309dc064e6704b60341a0d1b6db7168717c8e210703099c02626704ae6db6dc4e1c8f2f8841c0c267007a94cdb6dc5a265f10838184ac00bf1244812f921e21d21d41e41d21d21e21e21c243a43a438496487487487090c90edb6db6db6db9d6a8f3e11c1c0c2770179
def Y20 := o5 W D9 8 0x6db7027cad4f8322450047a5d0c86052684f09e13c2784f81db6db6db6dced25cad51e7c26600d4a3cdb6dc4dceb95aa3cf84ac00bf479b6db8139da4b95a9f0958017f6db89c0972b53e1228023c522911e23850e90f11e43c470a0d1409fd11e23c476db6db6db73ae56a7c238a099804467b36db6f973ae56a7c1412b002fcf66db6de2e75cad4f847256005f
def L74 := o5 W D9 8 0x6db7027cae4f8682450047adcdb6dbe5ceb95aac8f84ac00bfb6dc35f2b95a9f0914011eaf36db6dceb95aa3cf8471b9338035edb6dceb95aa90f84725600538a054e88f11e23854690f11e2911e23c476db6db6db73ad51e7c238c899803ba9f36db70273ad4f8471912b002fd3e6db6df2e75aa3cf832256005f
def p72 := o5 W D9 8 0x9ec169828f05b60b2c1478702b70a857e6db6db6e04f95cad4f84aa01b7b6dc09f2b85a9f0914011ed336db6f973b8572b53e12b002fedb7177cae56a7c2450047b2cdb6dbe5cedf5cad4f84ac00bfb6dc59f2b95a9f0914011eb736db6ff7cae56a8f3e12b002fd7e6db6df2e75ca3cf868256005f
def J83 := o5 W D9 8 0x118029f06db6e04f95cad4f8472560071a5c17b82f3052e1605de0bac17382e305be0b5c16782c70942c305766db6db6db7cb9d72b5479f0998051adb36db6f973ae16a8f3e12b002fda66db6e1ef95cad51e7c256005fb2cdb6dc39f2b95aa3cf84ac00bf3d9b6db7cb9d72b5469f0958017f6db7027cb9d72b53e12b0029edb6e04f95cad51e7c2560053
def N39 := o5 W D9 8 0x6366db6dceb95aa3d0e7c256005fdb6e04b95aa1cf848a008f0c41f09e13c2741f09e13a0f90f09e13c8784edb6db6db6e75aa3cf86a23933007f43030f42784f09e1909c2c348784f09e43c276db6db6db73ae51e7c3411c99803e6bf36db70273ae4f8682392b002fc3218183a13c2784f09e13c270aed03e13c0f84f03db6db6db6dceb95aac8f847266010fadcdb6dc35ceb95a9f08e4ac00bf181c4605fe01518050e6db6dbe5ceb95aa3cf84726700ad
def f67 := o5 W D9 8 0x8c6db6dceb95a9f08e3b256005ccdd0c8642784f09c2d742788f09e23c276db6db6db73b8572b53e11c99803aad336db71773ae56a7c2392b002fe5e864278642784f09c2cf42788f09e23c276db6db6db73b7d72b53e11c99803d6cb36db71673ae56a7c2392b002fc623030700b1cdb6db7fb9d72b5479f08e4ce012591823031f36db6dceb95aa3cf86f2393380436366db6e04b95a9f0de47256005f
def C41 := o5 W D9 8 0x43035b42784f09e13c270d5d11e13c4784f09db6db6db6e1cb95aa3cf84726600fbd4cdb6dc5a1cb95a9f08e4ac00bfa99b6db89c3972b5479f0958017f6db8b44d72b53e1228023dc66db6dc09ceb95aa3cf847267006bcdc1a3832f06860c1c19184a187833f05ce0bfc16f8293054e0a4c1c6db6db6db8139d72b53e11c998051a8f36db70f812e56a7c2392b002fd1e6db6e1d025cad4f847256005f
def F84 := o5 W D9 8 0xdb6e0af95cad4f848a008fbb83734270d8c1afa13869e0d2d09e13867684f09c3334270cac193a13c270c5d09e13862684e185a1386060bec159a23853684e155a23853684e5c88f09c28b40f81edb6db6db6e75cad51e7c2393b013f66e0d1c14b82f336db6e1ee75cad51e7c23933804c6de84f09e13c2784e1b5a23c2788f09e13b6db6db6dc3d72b5479f08e4cc01ddb39b6db8bc3d72b53e11c958017f6736db71387ae56a8f3e12b002fedb71789ae56a7c2450047cbc1a1829705de6db6dc39ceb95aa3cf8472670098
def k82 := o5 W D9 8 0xe6c03930b007066db6dbe5ceb95aa3cf8212670098dfc381b6db813e572b53e08495801aa600e1c039336db6ddce75cad51e7c239338045efe6db6df2ee5cad51e7c256005f8a24788e91d43c8748e91e23a4750e91db6db6db6dceb5479f08e1826600e88643038742784f09e13c2784f09c38344784f11e13c276db6db6db73ae56a9d3e11c998046b7f36db70573ae56a7c2392b002fefe6db6df2e75cad53a7c256005f
def C96 := o5 W D9 8 0x7566db6e16e75cad4f847256005fedc1d983af36db6df2e75cad51e7c2f9338044f566db6e04f95cad4f85f256005feacdb6dbf5f2b95aa3cf84ac00bfd59b6db7cb9d72b5559f0958017f6db85be572b53e1228023d6148ac23c281d1a11e11d2b08f08f08f08f08f08e1cfa21e21f0b08f10f08f08e1cba11e11e11d1b08f08e1c7a11e11e11c423c2387168478876211db6db6db6db73ae56a8f3e11c424ee04adc8a073686070e260b006db6dc09ceb95a9f08e2126700ad
def s93 := o5 W D9 8 0x1c8503b08f0a07b68478472e423c23c23c23c23c2387ae88788726c23c43c23c23c23c23c23c23c2387166db6db6db6db9d72b54e97c8e2127701c9e0703d307038736db6e0ae75cad4be4710933804afa60e0cdb6db7cb9d72b54e97c424ce00f5bf9b6db82be572b52f884958017e0c8303cb413c13c13c13c13878e80f827827827104f04f04f04e1e1a09c3bb407c13c07c13c13c07c07b6db6db6db6e75cad51e7c2f91c9dc0713bf00edcdb6db8139d72b53e17c8e4ce00fbdf83b336db6dfae75cad51e7c23933803d432181dfa13c2784f09e13c270ebd03e13c0f84f03db6db6db6dceb95aaacf847266010f
def W47 := o5 W D9 8 0x7e60e050e6db6dbe5ceb95a97c50212670083e070381f98381419b6db6f173ae56a5f2388499c027b9141d88f1488f11c3f348790eb911e43c4788f11e23c4788e13fa43b6db6db6dbc572b52f91c424cc028b3d9b6db7cbc572b52f884958017f84a0381607b607187d6070072e6db6db7739d72b54797c8e2127800d6f4c1c99b6db6f9772e56a8f2f88499c01ea244878874875079074874878874874874870e3ca0ec243a43a7121e21d21d21d21cb890e90e90e1d4875075072e243b6db6db6db6e75aa3cbe47108609dc07c28e28e35147147147147147147887147487628e28e90e28e28edb6db6db6db9d728f2f91c4216277013e
def O26 := o5 W D9 8 0x20b8381c0a9cdb6db8139d6a5f238c8424ce011b05c1519b6db6f973ad51e5f1908499c01ee9f36db7027cad4be321092b002fc0f0390a23611e14102d08f08f08e4d847847c07847c07708f08f08f08f80f80e14d9b6db6db6db73b4972b54797c424ee030d01c14b9b6db71373ae56a8f2f88499c01ee038381c0a4cdb6db8139da4b95a97c424ce011b479b6db89c0972b52f884958017ec8905b10f12443c4387fe90790756443c83c4387f68903f7443c4382a68878878878878878878878870a2d20f10edb6db6db6db9d72b52f91c502127701e6
def l64 := o5 W D9 8 0x10ec1679b6db6f973b7d72b52f88499c01eecb36db7167cae56a5f1092b002fc2f07666db6dbf5f2b95aa3cbe21267007b85e0ebcdb6db7cb9d72b55597c424ce00f7d59b6db85be572b52f884958017e609802c0b02c109c1599b6db6dceb95aa3cbe471b8849e002f381c01c0abcdb6db73ae56aa42f91c424ce011312083e887887106d20f10e0e4489c8878878878878872e443c43c43c43c43c438556710f10edb6db6db6db9d6a8f2f91c642127701a1
def j22 := o5 W D9 8 0x43b05de6db6dc39f2b95aa3cbe21267007bfcc1759b6db6f973ae56a8d2f88499c01eae736db6e04f973ae56a5f109338035dc66db6dc09f2b95aa3cbe21267006bfcc221858203844b0876101c2c10bc1e98681c0edc1cd82df36db6db6dc09f2b95a97c424cc02576d9b6db813e570b52f884958017e2182d736db6df2e770ae56a5f10933803dda66db6e2ef95cad4be21256005f
def m48 := o5 W D9 8 0xe1180e08ee070086e0703c736db6dbf5ceb95aa3cbe471093c0064f2140ec23c2823ba11e11cb908f08f08f08e219a03e03f1908f01f08f01f08f08f08f08f08f08e1e19b6db6db6db6e75cad5565f238849dc06f781c10bc1c0efcdb6db85b9d72b52f91c424ce012bc4501c2511411bc0e007041b00ffc1819b6db6df2e75cad51e5f238849e003be281c0e00e082e017f9b6db7027cae56a5f2388499c02a207846708c6620784c117c22d845708a6113c223843f086e10ccc3eb0a80e07ae0eec1cf82fb36db6db6db6f973ae56a8f2f8849dc06922582f736db6df2e75c2d51e5f10933803dc4305e66db6dc3df2b95aa3cbe21267007b
def M20 := o5 W D9 8 0x7048b1704c07049b0742c120c24b84770380e0926115c237844f08160b05a20f840b0a81ed8941502c0f2c1d1834b36db6db6db6e04e75cad4be471093b80f67040707034736db6e1f025cad4be4710933804670382038381a19b6db70e812e56a5f2388499c025660164505819f9b6db6e75cad4be471d88499c02524581c8503b08f0a423c23c23888e84788788786c23c43c23c23c23c23c23c23c2386766db6db6db6db9dc2b95a97c8e212770192e08860e066e6db6dc5dceb95a97c8e21267008c906072140ec23c23c2397211e1484784784710fd08f10f10e9c8478878478478478478478478470cccdb6db6db6db73b7d72b52f91c424ee037fc0e08760e065e6db6dc59ceb95a97c8e212670095
def x31 := o5 W D9 8 0x36736db71789ae56a5f1092b002fe70de19c3386f0ce19c338670ce19c378670ce29c53c343386f0ce19c378a744e19e23c4f88e19c378670de19e23c4f88e29e23b6db6db6dc3d6a8f2f91c424ec0405c0b01c0b00906125c0e081e117c0e2181b19b6db6e1ce75cad51e5f238849e003ef90a07611c4af423c2387611e11e11e11e11c4ab443c43a7211e21e11e11e11e11e11e11e11e11e11c35f36db6db6db6e1cb95aa3cbe471093b80e5f0382538381ad9b6db716872e56a5f2388499c025653835736db6e270e5cad51e5f10933803dea66db6e2d135cad4be21256005fe1180e00701c114c0e069e6db6db8139d72b54797c8e2127800c4
def M76 := o5 W D9 8 0x10c84f0c84e26da13c2784f09e1389ae88f09e23c2784edb6db6db6eb5cad51e7c23933008d5ccdb6dc0dd6b95a9f08e4ac00bd7336db6f975ae56a8f3e12b002f4cf03a26584bb42395825b84b34238946127d08f08e24789c059d08e4e423890e84711fd01f08e4e423a3908f08f08e23da11c47308d610ad10e20992cc6c238846887104d08e8ac43c23880680f80f0fbd08f08e8ac2387ce8478470f8d08e1efa11e11c3cf074e0ded08f10ee11db6db6db6db73ae56a8f2f91c4250e07d5c122c24d81c103c23181c43037736db6dc3dceb95aa3cbe471093c006d4c7423c2387611e11e11e11e11c4c3443c43c3611e21e11e11e11e11e11e11e11e11e11c37336db6db6db6e1eb95aa3cbe471093b80d24bf07036f36db6e2f0f5cad4be471093380424bf06d66db6dc4e1eb95aa3cbe21267007b
def m23 := o5 W D9 8 0xe0704f70704ef36db6e04eb5cad4be4710933804acf700966db6dbe5ceb95aa3cbe21267007b8e6db6e04f95cad4be21256005c98002f613bc02584d736db6dd6e75cad51e7c239338054c736db70275ae56a7c2392b002e72140ec23c2908e273a11e11cb908f08f08f08f08e271a21e21c9b08f10f08f08f08f08f08f08f08f08e26f9b6db6db6db6eb5cad51e5f238849dc075781c060c1c136cdb6db81bad72b52f91c424ce012b8309ae6db6dbe5d6b95aa3cbe212670079
def G73 := o5 W D9 8 0x72cdb6dc5e1eb53e11c1c4ac00bdcb36db71387ad51e7c0712b002f6ec289850709417b09de0db6db8139d72b53e11c1c4ce01652b6db70f812d4f8470712b002d45142c28381ab09ae00bb9b6db6f973ae56a8f3e03899c02d74e6db6e1ef95aa3cf80e256005ed389417306db6e04f95cad4f80e2560078e1280e0380e031613fc0e09f6138c0e09e66db6db75b9d72b54797c8e2127800f8
def r37 := o5 W D9 8 0x8a2898070390c6db6dc3e04b52f91c420e26700948514dc29981ff0a1e138c018700b66db6db7cb9d72b54797c420e27800e0fd850b36db6e1ef95aa3cbe2107133803cfec45141c0c1800ae6db6dc09f2b95a97c420e26700a383e2420f887887c07710f80f80e03d883c83c9b10f10f10f10f10e2d887c07c0716c43b6db6db6db6e7692d51e5f108389dc063a93a14148d08f0a0a2e84784706fd08f08f08f08f08f08e287a21e21c07b423c43c23c2389e68504df423c23c23884784705fd08edb6db6db6db9d72b5479f08e0e2770216dd851311450b06db6dc3dceb5479f08e0e2670094a3e88f11e238a3690f11e23c4788f11db6db6db6e1eb5479f08e0e26600e4
def D61 := o5 W D9 8 0x51e5414714754714714794714744714784714714744f447147628e28f28e28e28e28ea8e28e88e90e28f10e28e28ea8e88e90e2ad911c51da438a3ca38a3aa38a3aa3aa397451d51d11d13d13cba28ea8edb6db6db6db9d6a8f2f91c420d28702fb89121e21d21dc83a43b887487690f10e90e90e90e554876db6db6db6dceb5479f08e210693b8096d53424153d0878482a1a10f087084d087843c21e10f08714ed1078838a5e843c41e10f087843c21e10f087843c21c52b441d8140d0904eb421e10f08707610f087063d087843c21c063421db6db6db6db6dceb95aa3cbe4710838a200b760f0a7e21453712829380380e0380e418db6db70f73ad51e5f238841c4f001db52d10f10e2a3a41e21e21e21e21e21e21e21c523483b110f10f10e1d8878870ec43c43c43a5621db6db6db6db87ad51e5f238841c4ee03610f851f00e431b6db71787ad4be471083899c023e1f0a366db6dc4e1eb54797c420e267007a83c29f853308a28b8031613fc0e00be6db6db8139d72b52f91c420e27800e8
def S24 := o5 W D9 8 0x19c3386745e19c3392f0ce19c3392f0ce8bc3386724e19c93a270ce19c978670cf11c33c4788e19c3392f0cf81f079276db6db6db75b496a8f2f8849d8078e7c5523a4749e91d23c4f48e91d23a4788e91d27a4750e91e43e1623a4748e93d23a0f48e91d27c4789e91d23a4f48ea1d2380d66db6db6db75ad51e7c238849d808122448788748750790748748748748701aca0ec443a43a43a4397121d21d21e9890edb6db6db6dbad6a8f2f91c420e277017e888907883a41d40f207483a41d20e90715bca076120e9074d220e907483a41cd4483a41d20f4a241e20e907483a41c56b241d20e907158c9076db6db6db6db73ad51e5f238841c0d288024c89121e21d21d41e41d21da438887487887487487487159c90edb6db6db6db9d6a8f3e11c1c0d277013c89121e21d21d41e41d21d21d21d21c567283b090e90e9c4878874874874872e243a43a4397121db6db6db6db73ad5265f238841c4ee03571448f11d23a8790e91d23c4748edb6db6db6e75aa4cf84707133006944890f10e90ea0f20e90e90e90e90e00d941d84874874e243c43a43a43a4397121d21d21cb890edb6db6db6db9d6a8f3191c420e27701ab
def F95 := o5 W D9 8 0x69cdb6dc5dd6b53e11c1c4ac00bd1448f11d07a0f41f11db6db6db6dd6b5591f08e0e26600b1878a1628e51ca3835e164d41e8389ae28edb6db6db6f975ad51e7c071330076e9cdb6dbe5d6df5a9f01c4ac00bd0f8a10f88f11f03c4788edb6db6db6eb692d51e7c07133005d49183d0750ea1c19b48750f21d43b6db6db6dbad6a7c238a01c4cc01adbc4bb06f4ce9bd33a67160c99d33a670de1bd33a6f4cea9d53a2f15fc1bd33a674de8bd17a6749f13c37a674de99d278af649ea9c57736db6db6dbad6a8f2f91c4250c04319cb38670ce1bc338670ce19cb38670ce19c338a70ce19c378a78686714e49c339470ce59c33c470ce51e2794714f11db6db6db6dd6df5a97c8e2127601e1
def V73 := o5 W D9 8 0x22891e23a4741e83d07c4748e91db6db6db6dd6b5559f08e0e26600d289121e21d21d41e41d21d21d21e21d21d21d21c5b7243a83b110e90e90e90e554876db6db6db6dd6b5479f08e210713b80c0c5123c4748ea1e43a4788edb6db6db6eb5aa74f84707133005e5af0a4648e91c5ab24788e2d1923a4748f11e23a47166c91d438b2e48f21c58f44750e91c58b20f41f11c4df24748e0c9923b6db6db6dbad6a8f3e11c1c4ec03ed282cf85a711450b36db6e1eeb5aa3cf84707133804f59f0b4e28e51ca398730e0d788789b66db6db6db81bad6a7c23838998038656db6e1f035a9f08e0e256005ab3e8a44788e2c9a23c8788f11db6db6db6dd6df5a9f08e0e26600cc
def N74 := o5 W D9 8 0x7ec2cf80b1b6db71775ad4be471083899c02162448788740f40f40f48748748716fc81ec443a43a43a4397121d21d21c9a90edb6db6db6dbad6aab2f91c420e277017283c5371439439438406174d40f40eca1ca1e81e81c59709c6287a076db6db6db6df2eb5aa3cbe210713b80a8fec2c99b6db6f975b7d6a5f1083899c01e60f89083e21e21f01dc43e03e038b1e88788788788716c43e03e038b621db6db6db6db75b496a8f2f8841c4ee02c322303d03a83a8383de907507507507162cc0ec0e141d41cd920ea0ea0ea0f4c50750750736283b6db6db6db6eb5a97c8e28108389dc06ae2448788748750790748748748716dca0ec443a43a43a43d3121db6db6db6db75ad53a5f238841c4ee028b0a223c23a23a23a23c23c23a23a238b7e44740f40f44740f40f40f8474474474474470db6db6db6dbad6a8f3e17c8e0e277018d
def t76 := o5 W D9 8 0x51ca38bee144c51ca394730e61c08710f28e51c4ef36db6db6dc09d6b53e11c1c4cc021dbb0bee020c2c9836db6dd6e76fad4f84707133804d7f36db71675ad4f8470712b002e5ef0a9e48748717ac90f10e2f1921d21d21e21e21d21c5db243a838bae487907173d10ea0e90e2e5903d03d21d21e21d21d21c5c7243a438b8616ec2d9921d41cac6221c4eb24383a90e4e032e2ea4393890e4680de019c90e4ab6db6db6db6eb5aa3cbe4710838a1c0d16482ef85e710a29b89416bc01c0720c6db6db87bad6a8f2f91c420e27800e6bbe179c50e50e60e60e101883ca1ca1ca1c5ab183b02738a1ca1ca1e5850edb6db6db6dc0dd6b52f91c420e27701688a2d3807218db6db87c0d6a5f238841c4ce011777d124438ba6887907887887887168d20ec443c4397221e21e21e21e21d2b10edb6db6db6dbadbeb52f91c420e2770175
def e92 := o5 W D9 8 0x30585f700e0b1b6db71675ad4be471083899c02420f185c50e50e50e309860f503d03b287287a07a07023c50ec4fb143d03b6db6db6db6f973ad51e5f108389dc058305808b36db6e1cf95aa3cbe2107133803de1c60b10f60e61d83b07021c61cc389ee60edb6db6db7027cad4be2107133007a60b01066db6dbe5cedf5a97c420e267007bfe6db6e2cf95a97c420e256005ca4e247180c48e48e48e0e3891c91c91c5ff1238bf6247247247247247287287023c48e50e50e2cb891c83c91d923813cc48edb6db6db6dbadceb5479f08e0e27702048a251282fb81c311408b06db6dc39d6b5479f08e0e26700b4
def f40 := o5 W D9 8 0x224487887487607a07690e90e90e31b921d21cd8c0ec243a43a7121e21d21d21d21cb890e90e90e6c4876db6db6db6dceb52f9288e210713b80e1c88a0f20e81ea0ea0f20f20ea0ea0ea0e31b903d03d41e41d41d03d41e41d41db6db6db6db73ad51e7c2c91c1c4ee02e51448f11d23b07a0e91d23c4748edb6db6db6e75a9f0944707133006949e5412712752712712794712712712784742712742f12712712712712712712752712742f42712712712712712712752712742712752712714714712752712744744f4276db6db6db6dceb54797cb24707143814c553121c62b121c90e487086c487243921c627121c623121c90e487243921ca0e507186c487283941c5d7121c81e487243921c90e487243921c90e3038a0ec121c90e4e0a06243921c90e2e121c90e48793090edb6db6db6db6eb73ad51e5f238841c510063512248920c3e085c428c2e25060300701c0701c831b6db6e1ceb5aa3cbe47108389e0043e87287187c29f8a1ca1cc1cc1c6131079439439438bfe30760a1ca1cb850e27f8a1ca1ca1e5850edb6db6db6dc09d6b52f91c420e27701ae83c30f860f0ba617ec01c0702c6db6db75b9dbeb52f91c420e27800d4
def N59 := o5 W D9 8 0x49107c8741e83e43c8790e83e43c876db6db6db782d51e7c2383899803762891e23a4741e83d07a4788edb6db6db6e75aa7cf847071330063c0a81f01e81edb40f681e103e03d03db40f6db681eda078681e1a07b73ad51e7c23838122ee025511120f107483a81e40e907483a41d20e327940ec241d20f107483a41d20e325920ea076d20e907483a4a907883a41d20e90729520e907483d28907483a41c95483a41c9c6db6db6db6db73ad51e5f23884200e28802a589121e21d21d41e41d21d21d21e21d21d21d21c647243a83b090e90f10e90e90e90e4d4876db6db6db6dceb5479f08e100713b80ccc4890f10e90ea0f20e90e90e90e90e323941d84874874e243c43a43a43a4397121d21d21cb890edb6db6db6db9d6a952f91c420e27701ab8a24788e91d43c8748e91e23a476db6db6db73ad52a7c23838998034a42281e40e80f503a81e40f207503a81d40e31f901e80f503b903b6a0750392ad01ea07503c81d40ea07503998a07407a03c63b281d40ea0753140f207503a81d40e66281d01e80f008ca076db6db6db6db73ad51e5f2c91c420e28802de
def Q39 := o5 W D9 8 0x67b36db6f973b116a7c0712b00306db7117cad4f80e24500478a24788e83d07a0f41e91e23b6db6db6db9d6a833e11c1c4cc018f02a07c07a07a07a078cde40f80f80f19ac81e81e81e333903d03d03d03d03d03c207c07a07b6db6db6db6e75aa3d127c238389dc067e8f1488e51c8794790e51ca3c476db6db6db5aa3d0c7c2383899803428f1488e51c8794790e51ca3c476db6db6db73a3d087c2383899803422891e23a4750f21d23a4788e91db6db6db6dceb5411f08e0e26600d281503e03d03d03d03d03d03d03d03c207a078cbe40f80f40f40f40f196c81e81f01e81edb6db6d905195cdb9d6a8f3e11c4e0e27701a4
def S45 := o5 W D9 8 0x11e33da8731c27b36db6db6f978ad4f80e25500918f9423e476db6db6de2d25a9f01c4aa00f7a4d141a3d1488f11c67f48788f21e23c5223c4788edb6db6db6e7622d4f84707133008767b36db71173ad4f8470712b003068b48e341a8791e524791db6db6db88ad4f8470712a80566c68737115a9d08e0e245005388ad48e0e010a2801cedb71388ad4f80e2450047
def U20 := o5 W D9 8 0x10f1aed41cc39871a7c33fa839870a1c61db6db6db6df2e75a9f0500e26600edcf66db6e1cf95a9f0500e256006087c908790f1a6d21f0390f90f21db6db6db6dced25a9f0500e26600d4d261abc51ca394728e61ca398730e34f8a390f28e51ca385066db6db6db78b9d6a7c2383899804ba5095b6db873c56a7c23838958019248c1e83c8750ea1d43a8790ea1d43b6db6db6dbc56a7c238a01c4cc01bba8c34794751d4791e4761c69f28f438d3691d0f43d47066ca3c8e13f9476db6db6de2b53e11c1c4ca02896128cf66db6e22f15a9f08e0e2560071
def R29 := o5 W D9 8 0x44890e90e90f10e90f10e90e81e81e90f10e90e90e103d21e21d21db6db6db6db73ad54c8f3e11c1c4ee029d12243a43c43a43a43a43a83c83a83a8384874871b5c90f10e90e90e90e90f10e90e90e90e90edb6db6db6db9d6a8f3e11c500e27701a58a24748f11d23a4748ea1e43a8750e123a4788e91d23b6db6db6dbc56a8f3e11c1c4cc022fb3c365943a8750f21e43b071afca1e838d6e90e83d07a871acc35586a728790e34b943a8719dca1d438b1650f21c28b28750e0cf943b6db6db6db9d6a7c238a01c4ec0429146bb0d261abcdb6db8739d6a7c238a01c4ce012921c6c750790e361a48347a43c879248790f21db6db6db6e1cb53e11c500e26600fdd066db6e270e5a9f0500e2560060d066db6e230e5a9f08e0e2560060
def h75 := o5 W D9 8 0x68db6dc09eab53e11c1c4ac00b5141bdd11e23c471bcd21e23c5223c476db6db6db7aad51e7c23838998038f719b6db843d56a7c238389580183719b6db7cbd56a8f3e038958018228375a23c4788e373a43c478a44788edb6db6db6e75aa84f847071330071ee336db70873ad4f8470712b00306e336db6f973ad5427c0712b00306db7087cad4f80e2450047
def V53 := o5 W D9 8 0x71736db716871f08e300712b003071736db7138723cf8300712b00306db716899f0600e2450047e1e1c1c06eb0dfe1a054e6db6dc09ceb53e11c600e26700b4db6dc3a047c238c01c4ac00a7241c1c37986e700a8cdb6db7cb9d6a8f3e0c01c4ce0151b8c029f36db7027cad4f8300712b00396eb0dfe2a0de66db6dbd5ceb5479f08e0e2670093
def i87 := o5 W D9 8 0x47ca11f23b6db6db701692d4f80e255007be6e1ccd11e2941e23c5223c4788edb6db6db6e76fb496a7c07133006ad39b6db8b39da4b53e03895801769cdb6dc4dcedf5a9f01c4ac00bb0fc210f21f81c87e076db6db6db73b496ab23e03899802bf93a241c8c389a21e21e21c70b483c8388871c0d120df68878878871bbd10f10f10f12443c43ad221e21e21c2ab443b6db6db6db6e75aa3cf847180389dc07b387829036db6e1ce7479f08e3007133803df1f4871c6d21e43c879248790f21db6db6db6e1c8f3e11c600e26600d7
def n28 := o5 W D9 8 0x15621e43c878e961ccc43c8790f21e14b887b6db6db6dc4dceb5479f01c4cc01e9140ab01cdc3a39b6db70e73b496a8f3e03899c025eac3a9a23c4788f81e2911e23c476db6db6db873496a8f3e03899803529cdb6dc5a1cd25a9f01c4ac00bb1e23c478e961cdc3a384788f11e23c29336db6db6dc09ced25a9f01c4cc01d91e05388f23c8f0a3cdb6db6dc4e04b53e038954026e56db6e1d02692d4f80e256005a87c508790f1cfd11f0390f88f11db6db6db6dced25aa2cf80e26600d4
def N25 := o5 W D9 8 0x45077304a36db6dceca5aa3cf8470713380427772471dcc91d23a8750e107a4748e157923b6db6db6db9d6aa43e11c1c4cc01edb6db872d5487c23838958014f6db6e7722d4f8470712b0029c1e41f12107c43c43c438ed688720f20f20f20f20f887887110f10f10e35b883c83c83e21e21db6db6db6db73b496a8f3e11c1c4ee034d1448e91c76744748ea1e43a8748e91e23a476db6db6db73ad5167c2383899803de5187a1d4791db6db6db80ad4f8470712a8043c3c75f10f1d6c3aba2390f1d3d11e23c471d0d11c73b44721e43c8790fc0f11f038e5e88e43c58f44788e14da23c47068d11db6db6db6dced25aa3cf80e27601f7
def T69 := o5 W D9 8 0x878f3621f41e838f2e1e4d41e8385766db6db6db7cb9d6ab23e038998038bc79b6db873e56ab23e03895801823c78f11e15b9b6db6db86be56a7c0712a8043f8f36db6f973b996a7c0712b00306db71a7cad4f80e2450047f0e4871e0c90e90ea0ea0e103d21c77f243a43a438ef64874874874870acc90e90e90edb6db6db6db9d6a8f3e11c6e0e277018ceee6db6dc396a8f3e11c6e0e267006cee66db6db9dbeb53e11c6e0e267006c
def P42 := o5 W D9 8 0x1eec3db879306db6dbe5ceda5aa3cf80e267008df1e6db6e2af95aa3cf80e2560060f1e0db6dc09f2da5a9f01c4ac00c7ebc3d587a70229154816184adb6db7cb9d6a8f3e1a01c4ce0181e8cdb6dc39f28f3e1a01c4ac00c1e8c190942bf0ab6db7027cad4f8680712b00457a336db6f973b7cf8680712b00306db7167c9f0d00e2450047
def i19 := o5 W D9 8 0x1b6db8b3e5ceb53e038958014f6db7167cb7d6a7c0712b0029fd3014e1e3c3e787a3034e0b2cdb6db6dc59f2b53e03895402f76db7cbdd6a7c071228023edb7167cad4f20e2450047fe6db6e1cf96fad4f80e256005c878f7621ec1d838f2e60e3e1887b070b1cc1db6db6db6dfef95aa3cf80e26600f8f1e6db6dfef96fad4f80e2560060
def q34 := o5 W D9 8 0xc731c69f0ff61f5c6391e3a587f730e3cb8c723c8f1edc3d58c706bc638a0e0b7c63b6db6db7027cad4f80e2650168e36db716813e56a7c0712b002cee31605b66db6e04f95aad0f80e2560077fde1fac1b6db6f973b7d6a8f3e03899c01fb6db7167cad51e7c0712b0029ff36db7027cb7d6a7c0712b002e7e30fbe1f6c3eb87330f961f0c3c987a70b2606ac1679b6db6db6df2e76fad4f80e2660117fa66db6df2e76dad4f80e2560060
def v44 := o5 W D9 8 0x5586f301564a10361fbc3eb88130f961eec3d7879b0a160bbc9406ccdb6db6db70e7cad51e7c0713300a2539b6db8b439f2b53e03895801761e4098a39471a7c407a83d0728e1758a3b6db6db6dbe5ceb5469f01c4cc01db9ecdb6dc39f2b5469f01c4ac00c19ecdb6dbe5cede5a9f01c4ac00c18e3ef847900e18ea1d438c718e31c6385ce6db6db6db813e5ceb53e03899803cff895b6db87409f2b53e03895801928e3f788794728e3f58a3b0760e51ca385c628e51db6db6db6e04f95aa3cf80e266010a
def m30 := o5 W D9 8 0x18730e039883710f21e43cc398730e0878e0e21e43cc385fe6db6db6db813e56a7c23838998049e50837020ccdb6db7cb9dbeb53e11c1c4ce0113281b6db8b3e56a7c23838958017fe99b6db7cb9d6a7c1a03895801821e3af882b1046207c51ca3947205c51c80b10061ffc51c7f30fce28e43c87d071f1c51c7bf0f66a0e3cf8a3947165c51c50f05f628e51c1b71476db6db6db7cb9d6a8f3e0389d808e22837987f7104e4605ee6db6dbe5ceb55a23cf80e26700aedc66db6df2e76ead4f80e25600608a07df100e6db6dc39f2e75aa3cf80e2670088
def s98 := o5 W D9 8 0x216d1488e3c9a07c0f8a4476db6db6db73b996a7c238389980303c79b6db8d39d6a7c2383895801820a83d07a0f41e83c85340f41e83e07b6db6db6db9d6a7c238bc1c4cc01c34887d0e87d0edb6db6dbd16a7c23838954021e14447847688e111d11e11d11d41e41d11d41d11d11e11d11d11d11db6db6db6db73ad51e7c3291c1c4ee02a307a284238a1ca1ca1c843143943907e20ec41e41e41e41e50e50e083c70b1439439438d7e20f20f2870c0c50edb6db6db6dbe5ceb5479f08e0e27701d98a2508372502506bb36db6e1cf95aa3cf847071338052c5123a4701cd11d23a8790ea1d23a4788e91db6db6db6dceb5469f08e0e26600f7
def u68 := o5 W D9 8 0x21ec43b923a47219c91e2390be88e91d23c4788e83c79f24741e397a23a0f41e42b907a0f48e2cd923c470c2c91db6db6db6dceb5591f08e0e27601d285b10c6228f366db6dc39ceb5591f08e0e267009487344788f11c86f40f88f03e2911e23b6db6db6dc396ab23e11c1c4cc01c70d66db6e350e5a9f08e0e256006186b36db713872d5647c0712b0030edb71a89ad4f80e245004785b10c628e43c8790f1e5c43ca3860e6db6db6db86b9d6a7c23838998038a56db6e1d0d5a9f08e0e256005a
def N69 := o5 W D9 8 0x36db8b44cf868071228023c49a280a8451eac250c3c256db6dc09ceb53e1a08e0e26700bb8934478a0f4e88f41e2911e23b6db6db6db9dbe7c3411c1c4cc0197e8cdb6dc59ce7c3411c1c4ac00c11441f11e23a0f90f11e23a0f88f11db6db6db6dfcb5479f08e0e26600dd8a24788e91d07c8788e91e23a476db6db6db73ad55c7c23838998034a2883e23a0f88f11e23c8741f11e23b6db6db6db9d6a8f429f01c4cc01bb0a223a23c23c23a23a23c23a23b447081e81e81e81e81e88e88f08e88e88edb6db6db6db9d6ab2479f08e0e2770169
def X38 := o5 W D9 8 0x11762521422dd08f08e42fa11e11e11e11c4238f7e80f80f80f84785211e11db6db6db6db73b696a8f3e11c1c4ee02d90b61eecdb6db8ab9d6a8f3e11c1c4ce00f90b62a01edcdb6db8139db4b53e11c1c4ce011115e8508ab1136847847225d08f08e211c8585088f423c23c2391168471ecd20f08f08f20f20e443a11e148478470c4d08f08f08e18ba11db6db6db6db73ad51e7c3411c1c4ee04611264a01ebcdb6db8739d1e7c3411c1c4ce011114e88f11c8a3447a0f11e2911e23c476db6db6db8723cf86823838998038e27cdb6dc5a1c7c3411c1c4ac00c313e6db6e270e479f0d00e2560061
def v83 := o5 W D9 8 0x8a11b64a115b6db6e76cad51e7c2383899c022a56db6e04d95a9f08e0e256005a8a24788e91d43a0f48e91e23a476db6db6db73ad5627c23838998034a33c91d239196231c91d23a0f48ea1d43a470c7c91db6db6db6dceb547a1cf80e266010e8c336db70e5aa3d0e7c0712b0030c6194743d8751c31b36db6db7025aa1cf80e255009b8c336db6e76fad50e7c0712b0030edb7165aa1cf80e2450047
def j50 := o5 W D9 8 0x22ec8a11f6247247219c48e48e47b9923824720f20f20f20f1f1c41e48e48e195891db6db6db6db7fb9d6a8f3e11c1c4ee030b144a10c60456db6dc39feb5479f08e0e267008d85b2500f866db6dbfdcedf5a9f08e0e26700888ef223a2391d6239cd11c22391be447447447235c88ea0e88e81e88ea0ea0e469911d11c327223a23a23b6db6db6db6e75aa3cf86f238389dc071a38c1284679b6db70e5aa3cf86f2383899c022238c91c8db24741ec1d83919648e191923b6db6db6dc096a7c3791c1c4cc01db1c6094231cdb6db73b7d6a7c3791c1c4ce01111866db6e2cb53e1bc8e0e2560061
def T61 := o5 W D9 8 0x29cdb6dc4e1cdf5a9f01c4ac00bb2490e419a83922e92122690f21e4921e43b6db6db6db9d6a7c238d01c4cc01e1f4cdb6dbddceb53e11c1c4ac00c129238fa6a1e52476db6db6deeb53e11c1c4aa01290a223c23b088e88e485911d11d11d11d21e21d11d21d21c907223a23c23a23a23a2392064476db6db6db6dceb547a28f8470713b80d145123c4748ea1e43a4748f11d23b6db6db6dc016a8f3e11c1c4cc01a51448f11d23c4748ec1d23c4748edb6db6db6e75aa811e7c07133006943113c2744f09d13a2744e91d23a4744e89db6db6db6dceb548a3cf84726600f3
def e29 := o5 W D9 8 0x4b8a800fd66db6dc09cedf5a9f08e0e2670087937126688e493892344723dc473a2390be88f11e23912e20ec3f3878348788e48da438e7688f03e078bf6168d11e23837e88f11c3334476db6db6db73b7d6a7c238389d8087a507db36db6e2ce76fad4f84707133803bd7885b125e238c449892b0fbe20dc3eb8737037617dc1979b6db6db6e2ce75a9f08e0e2660123f9e6db6e2ce75a9e48e0e2560060946db6dceb53e11c860e256005c97015e039987cb36db6e1ce76fad4f84707133804cd7a23c47247d11e43c478a44788f11db6db6db6e1cdf5a9f08e0e26600df
def b40 := o5 W D9 8 0x539b6db89c3a04b53e038958017655ca1d83b07083d43a8701cc4a9943a870cfca1db6db6db6dceb53e11c760e2660106946db6e1cb53e11c760e256005c940db6db9d9cb53e11c1c4ac00bf0a223a238847847447447447447487887447487487252c88e88f08e88e88e88edb6db6db6db9d6a8f461f08e0e27701758a24788e91d23888e91d83a4788e91db6db6db6dceb551a3cf80e26600e0943423c2849fa11e11d88478478478478471fcd10f08f10f10f08f0a423c23c23c23c23b6db6db6db6e76fad51e7c238389dc064a60fde6db6dc59ceb5479f08e0e2670076
def Y57 := o5 W D9 8 0x1478a44728e51e23b0728f11ca3b6db6db6db9d90b5479f01c4cc01a1278642724e49e1392724e51ca392728e49db6db6db6dceb75aa3cf84726600f194312392e6247247049f891c91c91c91c91c91ca1c91ca1ca1c803107943923923923923869e2472476db6db6db6e04e75aa3cf8470713b80deca00456db6dc3a04b5479f08e0e267007796b126628e4b3896314728e4338a394728e47588b7113630e51c95b187202c41f87ff14721e3a7871310f21e51c1c714728e2ff8a38a2e0d2c51db6db6db6e04e75a9f08e0e2760238b07fb36db6e2d0273ad4f84707133803acb809480736db6e1d0273ad4f847071338042578a805792845218c94257c451d2c4ab87470e1e144c0e18343251b6db6db6e1d025a9f08e0e266013b
def J72 := o5 W D9 8 0xc08b44d6a0e008a28020c359b6db8ac4d6a8f3e03895801865099336db6e1cb5479f08e3f07133803bedb6e1cb5529f08e0e2560053e9898b0156146c1b6db70f872d51e7c2383899c026a9cdb6dc5a1eb53e11c1c4ac00bbc28111e11d11d11c983223a23a23a23a43c43a43a4392fe44744744784744744725ec88e88edb6db6db6db9d6ab3479f08e0e27701a1a3c522394730e51e4394728f11db6db6db6dcedc5a9f08e0e26600d0
def I29 := o5 W D9 8 0x3419b6db89c396a8e3e03895801836db71689c396a7c0712b0029edb6e2d135aa3cf80e2560053d0621ac4d789a7113e072c1a9825336db6db71689ad4f80e25500ccdb6e2d135a9e41c48a008f34e6db268ce270e5aa3cea0e256006ddb267ce2d135a9d41c48a00a733e02270e5aa3c1c011560055
def V91 := o5 W D9 8 0x1b6dc596a883e038914011e509d713a6038d86c736db6e270e5aa3cf847071338053ca139e038b9b6db8b44d6a7c2383895801f673cdb272cdc396a8f3a91c1c4ac00dbb271cdc596a7523838914014e71c21cb54791c1c0115600528b2d48e0e008a2801ccdf89bb136e26cc48f89ab1336228c437851b06ae095c0e79b6db6db6e270e5aa3cf80e2660127
def r38 := o5 W D9 8 0x9426dcdb6db8b4396a8f3e11c1c4ce00ef0e627dc4f388a713e626ec4eb89b30ea61c7c0e9898b06b6096cdb6db6db716872d4f84707133009b4d79b6db8b4396a7923838958018651b6db872d4f8472183895801721cc099b36db6e2b0e5aa3cf84707133803fcf38251284f19b6db70e5aa3cf8732383899c024677cdb6dc596a7c3991c1c4ac00c33be6db6e1cb547a20f80e2560061
def v42 := o5 W D9 8 0x286c501898712ee25bc4a789471276243c47f88f3117e22cc441887f109e212c417878b0ede1d8c39586df0db61b4c33986630c0e16cc2b7852b06f6098c11b81df027e6db6db6db73ad51e7c23838a180a03450142e250c499894259c4b9896322849388bb10a47d88ef115e21ec5098851d7c5058823108e207c3c3875b0e4e1b3c293894180c8a06c64501db36db6db6db70e73ad51e7c238389dc094283c40d9b6db7168739d6a7c2383899c01f283c4af9b6db7138739d6a8f3e03899c01f36db71689b9d6a7c0712b0029c50a0736db6dceb5479f08e3f07133803c6db6dceb5529f08e0e25600539ff13f688f11c92344727bc4f5a23c4722ad11c877447276c4e189974871d5d11c72348788e365a07c0f263c291a23c470d7d11c25f447075d11db6db6db6e1cb5479f08e0e2760238
def n88 := o5 W D9 8 0x28acdb6dc61ceb53e11c1c4ac00c30f28dc51ca394728cc517a83d0728e1c19b6db6db6df2e75aa74f80e26600eda2b36db70e7cad53a7c0712b0030e3945623d870dfcdb6db6dc15f2b53e03895402468acdb6dbe5cee25a9f01c4ac00c3b6dc61f2b53e038914011e1f1421f11e23e0721f11db6db6db6dced25aa74f80e26600ba89121e21d21d41e41d21d21d21e21d21d41d8487487887690e121d21c9a90edb6db6db6db9d6a8f3e11c260e277016c
def i91 := o5 W D9 8 0x147e291c4528dcdb6db8739d6a9d3e11c1c4ce01294ae88f11e23c47294d21e23c478a44788edb6db6db70e5aa74f8470713300775279b6db8c4396a7c23838958018693cdb6dc4e1cb54e9f01c4ac00c3b6dc6226b53e038914011e8fc5238a394728e61cc3946621e51c38736db6db6dc15ceb53e11c1c4cc01db2b6db70e82ad4f8470712b002d51fa2911e23945e88f21e2911db6db6db6dcee25a9f08e0e26600cb
def L92 := o5 W D9 8 0xa7b36db7138723cf8160712b0030edb716899f02c0e24500478a24788e91d43c8748e91e23a476db6db6db762d51e7c23838998034a2891e23a4750f21d23a4788e91db6db6db6dceb54d1f08e0e26600d28a24788e91d43c8748e91e23a476db6db6db73ad51e7c28038998034a14447447847447447447847447447447447447487887487447487447447847447688e1b6db6db6db73ad53a8f3e11c1c4ee031b12243c43a43a83c83a43a43a43c43a43a83b090e90e954878874876db6db6db6dceb54e9f08e210713b80a752f8a5b24748e525923c47290c91d23a4788f11d23812648ea1ca3b24790e513a23a8748e0cf907a0f48e2db923c470e2c91db6db6db6dceb54e9f08e0e27601f7
def u90 := o5 W D9 8 0xa3f02a4cdb6db8839d6a8f3e11c1c4ce00ff47e2a3c0990c6db6dc09cec15a9f08e0e2670091a93151e28bcdb6db7cb9d82b5479f01c4ce01174566db6e20f95aa3cf80e2560061a2b36db7027cb056a7c0712b0030c4912150e48788748750790748748748729dc90e90e90e539921d41d41ca6f243a43c43c4384874874870e3c90edb6db6db6db9d6a8f3e11c2c0e27701dfa8348729fd21e43d0790f2490f21e43b6db6db6dc391e7c238581c4cc01c74f66db6e2d0e3e11c2c0e2560061
def e40 := o5 W D9 8 0x12894291c450db6db873b96a8f3e11c1c4ce011947e05599b6db6ee73b7d6a7c2383899c01fe8e43ca9314728e51ca331566a0f41c3931476db6db6db7cbb96a8f3e03899803e28acdb6dbe5dcdf5a9f01c4ac00c312243c43a43a83c83a43c43a43a43a4395564875075072a9c90ed21c443a43a43a4393521db6db6db6db73ad51e7c238641c4ee03391448f11d23a8790e91d23c4748edb6db6db6e75aa70f84707133006945123c4748ea1e43a4748f11d23b6db6db6db9d6a8f3e1501c4cc01a553e847850a9b423c2394868478478478478478472a5ce21c423c43c2381b0a43611e11e11e11e11d1b08edb6db6db6db9d82b5479f08e0e27701c9
def D29 := o5 W D9 8 0x30e56b887b0730e61ca3318730e61ca8f18730e61c39b36db6db6dc09f2b53e0841c4cc02335ae05598a2f36db6df2e76fad4f8210713380475159b6db8b3e56a7c1083895801860f89083e21e21f01c83e21e21d8887887887887887289d10e41e41f8588788788788788762c43b6db6db6db6e7692d51e7c108389dc06b244607a075075072b2d20ea0ea0ea0f20ea0ec0ec0e141d41cac7283a83a83a9541e41d41d41d41c14b283b6db6db6db6e75a9f08e28108389dc073248c1e83a8750f21d43b0760e143a875550f21d43b6db6db6dbc56a7c238841c4cc02131448f11d23b07a0e91d23c476db6db6db73ad4f84b23838998031ea7c48e55f891c91ca4b1239239576247247247247650e091ca1ca1cab7107923923b0e5c48edb6db6db6dbb9ceb5479f08e0e27701a2
def D15 := o5 W D9 8 0x5279b6db89c416a8f3e0389580186bbc57b8a1ca1ca1cc1cc1cadf10794394394962872872872a6c50e60ec143943954a1ca1ca1caa50e1d18a1db6db6db6db8139d6a7c238841c4ee03ab14a47250450381c6db6dc3a04b53e11c420e267009daef44910f10e56da21e41cabb443c43c43948688788788790760548922b10f10f10e958878878876db6db6db6dcedf5a9f08e210713b80d8d6b8a3f00e151b6db71673ad4f8471083899c02462448788740f40f40f48748788748740f6121d21d2a90f10e90edb6db6db6db9d6ab23e11c420e277014283cae314394394395be2b6d40f40e50ec143943943956e2872a5c50e50e50e51d8a1ca1d873e2876db6db6db6df2e75aa3cf8210713b80d8d6b8a9304a146e6db6dc39f2b5479f0420e2670097
def o67 := o5 W D9 8 0x22891e23a4741e83d07a4788e91d23b6db6db6db9d6a9e3e11c1c4cc01bb62e2c4c90e90e57d921e21caf3243a43a43c43c43a4395d64875072b9c90f20e569a21d41d21cacf207a07a4395864872abd10e551921ca8b24394d6299c531921ca232838c766121c9516ec2bd921c55b443874e48725521c95078c0a7921c956db6db6db6dceb5479f08e210714381bd5778af710a5718a9f12855f914450a5f005494055140701c6db6db8739d6a8f3e11c420e278012bb0f443c43c4396169078878872c0d10f10f10f10e543a21e21ca5b443c83b00ac49158878878878874ac43c43a5621db6db6db6db872d51e7c238841c4ee03df60e295c5418072281c6db6dc5a1cb53e11c420e26700a9b0702bfc53f8a5336db6e270e5aa3cf82107133804ed278a7b36db71689ad4f8210712b003852b815fe6db6dc421cb5479f08e0e267007f
def A25 := o5 W D9 8 0x87e108790fc0f81c87e07c0f81db6db6db6dced25aaacf80e26600d089121d21e21e21d03d03d03d03d03d21d21cb37443a43a43d5121d21cb33243a43c43a43a43a4384876db6db6db6dceb53e17c8e280713b80dec5123a4788f11d07a0f41e83d07a4788e91d23a470db6db6db6f15a9f0be4707133008645123c4748e83d07a0f48f11d23a476db6db6db73ad4fc7c238389980376244878874874878878874874874872cac81e81e81e90f10e90e81e90f10e90edb6db6db6db9d6a8f409f08e0e27701728a24788e91d43c8748e91e23a476db6db6db73ad4fa7c23838998034a0540f80f40f40f40f40f40f40f40f081e81e591903e03d03d03d03cb1f207a07c07a07a07a07a0786db6db6db6dceb5479f08e240713b80dbc9107c8741e83e43c8790e83d07c8790f21db6db6db6ddeb5479f08e0e26600f3
def q61 := o5 W D9 8 0x5a39b6db8a3e56a8f3e0389580186d1cdb6dc09f2d85a9f01c4ac00c30f2d4c43e83d072d3c5a5a83d07a0e1d7a83b6db6db6dbe5ceb5559f01c4cc01f168e6db6e1cf95aaacf80e25600618f2d1c47b0ec3b0e1d59b6db6db85be56a7c0712a8052da39b6db7cb9dcab53e03895801876db8cbe56a7c071228023c1f82107e03e03e03907907907907e03e03e03e03967ec0720fc07c07c07c07c070db6db6db6db9da4b5479f0be0e277017f
def N27 := o5 W D9 8 0x20f2ded40f40f40e5bb8b73503d03907907d03d0396d6a072d8c41f40f40e5aba81e81c3bb503d03d03b6db6db6db6f973ad51e7c2f8389dc0702dbc5af8b5336db6e1cf95aa3cf85f071338045e0e5b7887b0760ec1cb4f30721ec1cb5b30760e1db983b076db6db6db813e56a7c2f8389980496dbc5b38b4b36db6df2e76fad4f85f071338045da39b6db8b3e56a7c2f83895801861e5af887b0760e5a798396ce60ec1d83b070eccc1db6db6db6dfaf95aa3cf80e266010eb4736db6fd7cb7d6a7c0712b0030daf8b5b16966db6dbe5ced85aa3cf80e267008b
def z50 := o5 W D9 8 0x6db71989ad4f80e2450047b8f172e28e51c8790f21e5a788794728e51c3bf36db6db6dc2dceb53e11c1c4cc02072b6db70e85ad4f8470712b002d5c7a2911e23969681f03e2911e23c476db6db6db73b956a7c238389980386d1cdb6dc65ceb53e11c1c4ac00c30541e83d07a0f41e5c3a07a0f41f03d07a0f6db6db6db73ad4f8471683899803de910fa1d0f43e87a1db6db6db79ad4f8470712a804dc2888f08e88e88e88f08e88ea0f20e88ea0e88e88f08e88e88e88edb6db6db6db9d6a8f3e1688e0e277014b
def I18 := o5 W D9 8 0x8622784e89d13c2744e83e43a2790e89db6db6db6dceb5479f0c24726600e885111d11e11e11d11d11e11d11d11d11d11d11d03d03d03d03d03d11d11e11d11d11d11c223a23b6db6db6db6e75aaad1e7c238389dc06ba1444784744744744784784740f40f40f40f40f40f4478474474474474474470db6db6db6db9d6aab3e17c8e0e2770172baf175648e91cb9b24788e5c9a23a4748f11e23a47024c91d0796ae48e83cb3f44741e83cb8b20f41e91c5bf24788e1e1923a47031c91c78db6db6db6e75aaacf8470713b0112dc78b97114b5336db6e1ce75aaacf84707133804a5d3a23c4788e5d1a07c4781f1488f11e23c476db6db6db872d5567c2383899803e6e7cdb6dc661cb53e11c1c4ac00c373e6db6e270e5aaacf80e2560061
def O74 := o5 W D9 8 0x8a24788e91e23a4750e91e23a476db6db6db73ad51e803e038998034af5d01f0a17a68478472e4d08f08f08f08f08f08e5b1a03e03e03e11e14847847847108f08edb6db6db6db9db0b5479f08e0e277019eb8f130b5f06db6dc51ceb5479f08e0e2670088b8f16b60db6db8139db0b53e11c1c4ce00ff0a223c23a23a23a2397964474474472f1c88e81f20e88f20f20e5e1911d11e11d11d11d11cbbf223b6db6db6db6e75aa3cf85b238389dc06de2891e23a4741f21d23a4788e91db6db6db6df8b5479f08e0e26600d28a24788e91d07c8748e91e23a476db6db6db73ad5527c23838998034a2891e23a4788e91d43a4788e91db6db6db6dceb5479fcf80e26600d2
def L13 := o5 W D9 8 0x2fed0a423c2397d680f8478472e4d08f08f08e5b9a11e03e03e03e03e148478478478478470db6db6db6db9dbeb53e17c8e0e277019eb8f16de0db6db8b39d6a7c2f91c1c4ce00ff0a223c23a23a23c23c23a07a07a07a07a07a07a23c23a23a23a2386db6db6db6dceb5591f0be470713b80a75eb883cbef12392397362472472fac48e48e48e48e41e41e41e41e5b5883c91c91c91c91c123878e2476db6db6db6dfae75aa3cf8470713b80e04a02e5c08a1b6db70e7ead51e7c2383899c0226e3c5b3836db6dfae76fad4f84707133803fc2888f08e88f08e88e88e88e5f1911d41d03d11d41d41cbdf223a23c23a23a23a23b6db6db6db6e75aa3cf85c238389dc06062891e23a4750e83d23a4788e91db6db6db6dceb5551f08e0e26600d2
def d66 := o5 W D9 8 0x18360940db6db872d51e732f91c1c4ce00f9b6db8b2d4e65f23838958014ee9c940605836db6e290e5aa3cf847071338045e078c0b17466db6dc4e1cb5479f0be0e267008bb9f36db71689ad4f85f0712b0030dcf9b6db8a44d6a8f3e0389580186fec601891c91c91c91cb9b12392392397a620f24720f20f2ddc41e41e41e41e48e48e1e5891c91c91c36db6db6db70273ad4f85f238389dc07026172e2286db6dc3a04b53e17c8e0e2670082
def f39 := o5 W D9 8 0x212221e10e887443c21e10e8874439876443a21d10f087843a21d10e61b910e80f407a21d01e80f407a03d10e887843a21d10e88730cc887443a21c64f203d8443a21d15443c21d10e88744392a887443a21c95443a21c956db6db6db6db73ad51e7c2f91c420e288034289121e21d03d03d03d21d21c093207b090e90e9c4878874874874872e243b6db6db6db6e75aac8be47108389dc059a2448788748748740f40f40f487487887487487487024c90e81ec243a43a5521e21d21d21d21caa90edb6db6db6db9d6aab3e11c420e27701ba85111e11d11d11d11d11e11e11d11d11c093223a07a07a23a07a07a07a23c23a23a23a2386db6db6db6dceb54e9f0be470713b80cce158c27223a23980e4478472ffc88e88e88f08f08e88e5fb911d11cbf322397ce8472f6d08e5e7911cbbb176e2ecc88e5c1903cb7f223a07968684740f4472cec81e46a07a07965e40f2c9c88e2e1911e11c3cf223a2383ce447447032c88e5600260db6db6db6db9d6a8f3e17c8e0e2870387bfb1806230bd71285f79142ebc4296f60db6db70e73ad51e7c2f91c1c4f001df846847307d08f08e60ba03e11e11e11e11cbab423982680f84784780f80f80f85211e11e11e11e11e11c36db6db6db70e5aa3cf85f238389dc071f06c5d38c0f06db6dc5a1cb53e17c8e0e267008e
def P76 := o5 W D9 8 0x83cc5b14394394398ae314d40f40eca1e81e81ca3b143b0f5d40edb6db6db6dbe5ceb54e97c420e2770148c4f146e6db6dc39f2b54e97c420e267007cc3989e21ec1d83b0728cc1e9983b6db6db6dc15f2b52f8841c4cc01a789e28bcdb6db7cb9dc4b52f8841c4ce00f94566db6e30f95a97c420e256006183e2420f887887c07780f80e513883c83c9b10f10f10f80f80e4d8876db6db6db6dced25aa74be210713b80aac44483c41d20ea07903a41d20e90709074839446503b0907483c41d20e9074839886483a81db483a41d20e9a241e20e907483a41cd4483a41d20e5a241d20e90725520e907271b6db6db6db6dceb54797c8e2109838a200ad624487887487507907487487487090e90e00d941d84874874e243c43a43a43a4397121d21d21cb890edb6db6db6db9d6a8f3391c420e27701ba
def o32 := o5 W D9 8 0x18f688788788731dd20f10f10f10f10f10f10e52da41d8072240ec43c43c43c4387621e21c3b10edb6db6db6dc396a9d2f91c420e27701adc7314ae01c0e071b6db718872d4be471083899c026b1cc5299b6db713872d53a5f1083899c01f293cdb6dc6226b52f8841c4ac00c38c631ac50e50e60e60e62b883ca1ca1ca4b183b050e50e5c2870f6c50e50e50e3c2876db6db6db6e0ae75a97c8e210713b80c545291c0381c0e36db6e1d055a97c8e2107133804a631a24887314d10f20f10f10e521a41d8072242e443c43c43c43c438f221db6db6db6db73b896a5f238841c4ee02cd89e28fc0381c6db6dc61ceb52f91c420e2670091
def M23 := o5 W D9 8 0x29ecdb6dc5a265f108581c4ac00c312243c43a43a83c83a43a43a43a43a4394ee5076121d21d3890f10e90e90e90e5c4874874870ea43b6db6db6db6ec5aa3cbe47108389dc06de2448788748750790748748748748729cca0ec243a43a7121e21d21d21d21cb890e90e90e5c4876db6db6db6dceb54d17c8e210713b80d5c4890f10e90ea0f20e90e90f10e90e90e90e00d941d84874870ea43c43a43a43a4387521d21d21c3a90edb6db6db6db9d6a8f3691c420e27701c389121e21d21d41e41d21d21d21d21ca6f34874874e243c43a43a43a4397121d21d21cb890edb6db6db6db9d6a8f2f940420e277019c848887443c21d10e887443c21d10e887443a21d10e907883a41d10e907443a21d10e110e88729ac9076110e88747110f087443a21d10e4e221d10e4e221d10e4e221db6db6db6db6dceb54ea3cbe4710838a200a5b20c63f921d21cc6f243c4398ce48748748788788748730ec90ea0e62f921e41cc4b443a83a4383e640f40f48748788748748730cc5338a63243a83958c2439382e393a90e5644387be48707521c9c033c5d487255b6db6db6db73ad53a5f238841c50e06338c631ac4298b6250a5f00702c0702c0701c6db6db8739d6a9d2f91c420e27800f9
def o93 := o5 W D9 8 0x6318cb33054d82290a128db6db70273b056a5f238841c4f0017d996e32cc6298152e6db6db7cb9d82b54797c420e27800adc4f15266db6dc41f2b54797c420e267007cc4f02a3cdb6db813e582b52f8841c4ce00ff112221956483c41d20ea07903a41d20f1078838483a41d20e545940ec241d20e64d920e907483992e483a41d20e649920ea07503991e483a41d20e1aa41e20f1070f8c907483a41c35483a41d20e1aa41d20e9070f9c907483938db6db6db6db6e75aa3cbe47108581c51006b194e907328d20f20f20f20f20e543a81d8907907a079070d2441ac83c83c838d641e41e41c6b20f20f20f20e9c6db6db6db6e1c8f2f91c42160713b80ed64f8a8301a0d0681c6db6dc5a1c5f238842c0e26700a3c9f14fe6db6dc4e1c8f2f8842c0e267007c
def a25 := o5 W D9 8 0x28720f32dc50e50e50e62b8cdb503d03943943d03d03956e0fac50f40edb6db6db6dbe5dcb54797c420e277015ac4f15666db6dbe5dcdf5a97c420e267007c888907883a41d40f207483a41d20e120e907483a41caaf281d8883a41d20e907334c907483a41cccf241d40ea07332c907483a41d54483c41d20e9074839a8907483a41e94483a41d20e4aa41d20e5636db6db6db6db9d6a8f2f91c4219071440180c4890f10e90ea0f20e90e90e90e90e555941d84874874e243c43a43a43a4397121d21d21cb890edb6db6db6db9d6a9c2f91c420e27701ab89121e21d21d41e41d21d21d21d21d21d21c01b283b090e90eac4878874874874872e243a43a4397121db6db6db6db73ad51e72238841c4ee038712243c43a43a83c83a43a43a43a43a43954e690ee21d21d21db6db6db6db73ad51e5f2a0841c4ee0279986843c2432fd08784398ce843c21e10f087843997671077087883c21e10f0871087843c21caa3441d802b09215843c21e10f087843a2b087843c21d15843b6db6db6db6db9d82b54797c8e2107144013d6319996e2a7c01c0704c6db6db8839d6a8f2f91c420e27800bb
def E34 := o5 W D9 8 0x89121e21d21d41e41d21d21d21cd890e90e595941d84874874e243c43a43a43a4397121d21d21cb890edb6db6db6db9d6a7d2f91c420e27701c080a80f807a03d01e80f407a03d01e80f080f40799ee407c03d01e80f40799e6407a03d01e80f2c9c80f4078407a03ccef203d01e80f43501f00f407a03d01e46a03d01e80f23501e80f40791a80f407938db6db6db6db6e75aa3cbe47120841c510061722207c83a07a07c83c83c83a07c83a07a079646907907081e81e1d9079079079079070ec83a07a0793641db6db6db6db77ad51e5f238841c4ee039912243c43a43a07a07a07a43a43a43963e40f6121d21d3890f10e90e90e90e5c4874874872e243b6db6db6db6e75aa78be47108389dc06ae14447847447447447447006c81e81e88e81e81e88f08e88e88e88edb6db6db6db9d6a8f2f9208e0e277014ecc3121cce7121c90e637890e487338c487243921d941d921ca0e507337c40f243921c90e090e4872439586283b04872439384870fbc487243921c5c243921c90e2a921db6db6db6db6ddce75aa3cbe4710838a200a7a489218d621582afc01c0701c831b6db6e1cee5aa3cbe47108389e0036318cccdb02aec01c0720c6db6db7739dbeb52f91c420e27800be
def X32 := o5 W D9 8 0x343c3498070381c0e071b6db71173ad4be471083899c02b2079a2ea0f21e43c8790f21c68f507a0e039241d90f21e43c875c90f21c7643b6db6db6dc456a5f238841c4cc02c3a0cdb6dc4e22b52f8841c4ac00c1a1e19fc1c6db6dbe5cec45a97c420e2670085cf66db6e22f95a97c420e256006089121e21d03d03d03d03d21d21ea890e90e599903d84874874e243c43a43a43a4397121d21d21cb890edb6db6db6db9d6a7e2f91c420e27701c089121e21d21d81e81da43a43a43c43a43a43a43958e4876076121d21d9890f10e90e90e90e554876db6db6db6dceb52f92c8e210713b80d8c05407c03d01e80f407c03d01e80f40799fe407a03d01e80f407a03c203d01e80f23501e80f407965e407b080f407a1a80f807a03d01e80f27101e80f40793880f6db6db6db6db73ad51e812f91c420e288028b
def i38 := o5 W D9 8 0x1a3e34ec50e50e50e50e60e50e60e60e6958a1c83ca1ca1ca1ca1ca1c6b318398382872872e143943943970a1ca1cb81fd8a1ca1ca1c7850edb6db6db6dbc5ceb52f91c420e277023592114a83578070381c0e071b6db70e78ad4be471083899c02ea44607a079075075075075075071aacc0ec0e141d41cd8a0ea0ea0eac50790750750750736283a83a839b141d41cb8db6db6db6dbc56a5f238a0420e27701ead2f1a3650ea1d43c8790ec1cd2b287a0e693a43a0f41ea1d43c8750ea1cb3715961a9ca1d839b0aa1439701ef2ea8726c870fdca1cb8a1cb80698f543971b6db6db6de2b52f91c420e27602548a45343c541a8c0384c0e230381c6db6dc45e2b52f91c420e26700d0879a1ea0e61cc3d07a0e34f8c39870fcd41db6db6db6df2f15a97c420e26600f487c9243e07c0e34d88790f2d90f21e43e07c0e3b21db6db6db6de2d25a97c420e2660110d1f44868da24887344d20f10f20f10f10f10f10f10e34ba41e41c0391207621e21e21c153443c43c43c4397221e21c3b10edb6db6db6db9d88b52f91c420e2770200
def I54 := o5 W D9 8 0x356c6ab941d41d41e41e41d81cd4b283d039a8690740f40f50734fc69b8d33283c839a46507507342ca0ea0ea0f20ea0ea0e59d8acf0da6507607330950a0e661a0eba283a839582e595aa0e6648388065072b141cac035c6d5072b141ccc07cc0ad941cac6db6db6db6dceb52f91c50210714381cdc29a8e347c69d8a41b3c02c0b04c0b04c0b02c0b1b6db6e1ce75a97c8e28108389e0043754d40f20e6a7a44346d20f20f20f20f20f20e365a81e81c483c83ad02c9105b20f20f20f20eac90790716c83c83c8382ae9076db6db6db6e1cb52f91c50210713b8105e8b86c700e36db6e270e5a97c502107133804468b9283618070381c0e071b6db711872d4be471083899c02d60f351d40e60e60e6958d13503983983d03d038d7e660e0c1cc1c3ff5039839838f1b6db6db6db7cb9d6a5f140841c4ee0303a1e1aec038db6db873e56a5f140841c4ce011107c8841e41e693a41f01e41f01f01c6b7483c83820f20f26c83c83c83e03e038b641e41e41c5b20edb6db6db6db9da4b52f8a0420e27701b5
def q48 := o5 W D9 8 0x35bc3799b6db6f97aad51e5f1083899c01f22435dd10f10e6b9a41e21e21e21e21c6ef483b00e4489c8878878878878872e443c43c4397221db6db6db6db73ad5425f238841c4ee035bade1bac0381c0e36db6e10e75a97c8e2107133804d6b786e736db6df2e75aa84be2107133803e6e336db7087cad4be210712b0030444483a41d20f107483c41d20e80f407a41e20e9074838407a41d20e907407a03c6df241d8483a41d1c483c41d20e907483938907407a03c9c483b6db6db6db6db9d6aa64797c8e2107144012c444483a41e20e907483a41d40f207503a81c241d20e6b1920f107483a41d20e907483a41d20e36d940ea070907483958907483a41d2c483c41d20e907483998907483958907483958907483a41cac483a41c9c6db6db6db6db73ad51e5f238a0420e288031b89121d21e21d21d21d21d41e41d41d41c243a43a43a43a438dae507507090e90e9c4878874874874872e243a4397121d21cb890edb6db6db6dbc56a8f2f91c420e2770214
def k73 := o5 W D9 8 0x6cd8d93035dc6c5871300d02c0b2240b041f038db6db70273ad4be47180841c4f0020dc3c0381c16071b6db70e8117c8e301083899c024e14364c6bf8d730e160041b36db6dbe5ceb54797c60210713c0063eb787070020b9b6db7027cad4be301083899c02475dc6c58a435fc381803816038160380e36db6dbd5ceb54797c8e210713c0077e41bfc0381c0e36db6e04f55a97c8e2107133804a4486c1a21e21cd7f483c43c43c43c438df6907601c8913910f10f10f10f10e5c8878878872e443b6db6db6db6f55aa3cbe47108389dc06b75bc37b8070381c6db6dc21eab52f91c420e267009a
def Q10 := o5 W D9 8 0x14e6db6e2d135a97c420e256005d83f0420f20fc07780f80f80e59f883c83c9b80f80f80f80f80e2dc07c07c0716e03b6db6db6db6e7692d5565f108389dc060b6cd110daf1b3e883c41cd97481e40e220e6c7a221b0e883c41e20e6bda20f107883c41e20f1071cad2076220f1074d220e0b22205b107883c41d25883c41e20e16c41e20f1070b620f1078838846883c41c9c6db6db6db6db73ad51e5f238c0420e288031ad9b04500e4e00e0382603816038db6db70e73a3cbe47180841c4f001afb56907369d20f20f20f20f20f20e391a81d89079070724416c83c83c838b641e41e41c5b20f20f20f20e9c6db6db6db6e1c8f2f91c60210713b80e76d1871f00e070581c6db6dc5a1c5f238c0420e26700a3da30e366db6dc4e1c8f2f8c0420e267007ce2e6db6e2d132f8c0420e2560060
def q54 := o5 W D9 8 0x43c43c43cddb1b8e375c21e21ec43c43c74f0878878b443c43c43c5a21e20581c10f10f0e887b6db6db6db70273b496a5f108389dc06961e6df88790f21e43c8790f1d2c43c87880e21edb6db6db713812d4be2107133007fc51d1c1c0e01636db6e1d02692d4be2107133804a41f121079079b9e887c07887887c07c071d0c41e41e4d88788788788788716c43e03e038b621db6db6db6db73b496a8b2f8841c4ee034d0f92487c0f81c73f10f21e5b21e43c87c0f81c7643b6db6db6dc05a4b52f8841c4cc0221b8e370d10f12503c43b887a07a071cec0e4484d88788788726c43c43c43c438a07a0716c43b6db6db6db6e76fb496a5f108389dc067f6fc39b8381c02c6db6dc59ced25a97c420e267009adbf0e666db6dc4dcedf5a97c420e267007c
def q21 := o5 W D9 8 0x44890e90e6fda21d21d41e41d41d21d21d21d21c76b283a8384874874e243c43a43a43a439b121d21d21cb890edb6db6db6db9d6a8b2f91c420e27701db92307a0ea1d438ece60ec1c28750eb8a1e43a8750ea1cf143b6db6db6dc056a5f238841c4cc0257079be620f37bc6f5a21c83cddf443c43c439ba6887372d10e41e41e41e41f80f10f80e6dda21c83e21e21dc43c43c43c439896887c072d0c569876344390789a2e7857f443a3910e209a21d1c8871341f702be88747301c4d036c015a21d8c6db6db6db6dced25aa3cbe210714381b76f3883c83c83cddb1b8620f20f20f641e41e41e41e41e3af883d881e20f20f6db6db6db6e26e75aa3cbe210713b80b6429bce06e38dd72283ad81c0701c0700382636db6dc39ced25aa3cbe210713c007e6f38de3443c43e03c43b887887c07c071d5c0e4488d887887887887110f10e4d887c07c0726c43b6db6db6db70e692d51e5f108389dc06b76fc0559b6db713872d51e5f1083899c01f36fc3a98381c02c6db6dc5a1cd25a97c420e267009a
def g79 := o5 W D9 8 0x386c907385c907503a81c203d20e709920e9074839c1e483a41d20e907483a41c78b281d8483a41cac483a41d20ea6241c42b241d20e90733120e907483d18907483a41cac483a41cac6db6db6db6db73ad51e5f238dc420e28802cee0b0f0e01609826099060581636db6dc396a8f2f91c6e210713c0068f03878300b04c1304c0b02c6db6db73b7d6a5f238dc420e27800c7890e07049077f00b02c0b01c0b20c6db6db73b296a8f2f91c420e27800e0e0b2439c0e487507507081e90e90e90e90e3bd941d84874874e243884e4874874872e243a43a4397121db6db6db6db73ad5485f238841c4ee0387ddc0381c0e071b6db70e5aa90be471083899c024fb98070381c6db6db9dc8b52f91c420e267008a81e40f88840f883c41e20e6ffa20e40f207903c81e40f883c41c441e20f107350c40f207c41e20f107207903c76f441e20e081e40f23620f107883c41e20e26c41c81e40f00bd1076db6db6db6db73b496a8f2f91c420e28802c4
def R45 := o5 W D9 8 0x38ec71b8e2702d8cdb6db6f973b616a8f2f8841c4f00153c462d7cdb6db8a3e56a8f2f8841c4ce00f9c4605ad9b6db7027cb616a5f1083899c01fe0f38bc41f40f40e7158e27503ba07a07a07a072d5d40ec433503d03b6db6db6db6f973ad5565f108389dc055388c5a99b6db70e7cad5565f1083899c01f21e711887b0760ec1cb4f30760e217983b6db6db6dc2df2b52f8841c4cc01d3c462d2cdb6db7cb9dcab52f8841c4ce00f968e6db6e32f95a97c420e2560061
def o19 := o5 W D9 8 0x1f4cdb6dbe5eeb52f8841c4ac00c1cae6db6e2cf95a978420e2560061db6e2cf95a9e81c48a008fc9e6db6e2cf95a97c400e2560061db6e2cf95a9ec1c48a008f82c3e59b6db70e7cb7d6a5f1083899c01ee0f38ec41ec0ec0e715981ce43107b03b03b03b03b0396d660760710dcc0ec0edb6db6db6dbf5f2b54797c420e2770172e2316ce6db6dbf5f2df5a97c420e267007c
def P96 := o5 W D9 8 0x1cf639dc07f336db6dbe5cedf5aa3cbe210713c004d7ef36db6e2cf95aa3cbe2107133803660b0fd66db6dc09f2df5a97c420e267007be6f1cd6399c7318dc31c96390c713999b6314c5b98adb0fce174cc1ff087e038cdb6db6db6dbe5cedf5a97c420e2770178e5f0fc66db6dbe5cedb5a97c420e267007cfbe0db6db8b3e5ceb52f8841c4ce00dff6cdb6db8b3e5beb52f8841c4ce00d9cbe36fc7118e5b189e394c5b78ad70fae07ec4c10ec06f9b6db6db6e2cf95a97c420e2660121
def p40 := o5 W D9 8 0x687881336db6e1cf95aa34be2107133803e687880f36db6df2e76f2d4be2107133803e61ce6b0879d26187507507187187630e30ea0ea0e405861c61c61d8c38115ca0edb6db6db6dc09f2e75a97c420e2770177c16228b080706db6dc3a04f95a97c420e2670090a1ce7b1079439439cee287607607287287287287607607200c50e50e2298a1ca1d81db6db6db6db813e56a8f2f8841c4ee030f8730e6958e871cc630e43cddb1d0660e7158c390f60e71b983987315c61cc398732cc61d8396ee2b7c3ff8c3987080c61cd8299844f18760e0738c3b6db6db6dc09f2b52f8841c4ec048990583fd8584c6db6dc5a04f95a97c420e2670091d6f0fee2608966db6dc09f2b55a17c420e2670094
def a30 := o5 W D9 8 0x42839ac74984c208cdb6db6dc39f2e75aa3cbe210713c005a6f38d7f1bce450eb71cf6398c74f8e4b1c7638bc65b8eb33490c5b16f62b8c40f85373117c8a040e03acdb6db6db6dc39f2b54797c420e27701c3dbf1d5e206c1b6db716873e56a5f1083899c023babc7559b6db70e7cad51e5f0f03899c01f3a9cdb6dc59f2b52f8781c4ac00c3d4e6db6e1cf95aa3cee0e2560061db6e2cf95a9dc1c48a008f079d3e28728734ac74da81e81ca1ca1ca1e81e81c817143b116c50f40edb6db6db6dbe5ceb54697c420e277015d
def q53 := o5 W D9 8 0x60e60e76d8ed3107907983983983820f364c41e41e60e41e41e41f8c1cc1c1839839b0c1c46f183907907cb0c1db6db6db6db813e56a5f238841c4ee03bd2460f41d43a8701ccc1d83850ea1d7143c8750ea1d439e2876db6db6db78ad4be471083899804ae4876981d9e20ec01c0702c6db6db7cb9dbeb52f91c420e27800c692020dc0382c6db6dc59f2b52f91c420e2670090e5f106601c6db6dbe5ceb52f8d0420e267008883cdf31d8e3afc75d8a1ca1ca1cea31439d2e3a3c7458a1ce7f1ce628720f20fa07391c50e71f883e81ce33143943b287287337c50e65d8a1ca1cc5f143d0396fe2b9c4178a1ca1c5d7143b14ec2358a1ca1c20b143d0381de2876db6db6db6df2e75aa3cbe210714381a4c286bf8e831d8620ad0608ce6db6db7cb9d6ab44797c420e27800cbd6f104e6db6dbe5cedd5a97c420e267007c
def z28 := o5 W D9 8 0x7118b8f00e07038db6db8cb9d6a5f238841c4ce013502a07a07a07a07a079dee80f40f40f40f2e2c81e81e103d03e6881e81e8d40f80f40f40f40f26a07a07a0793503db6db6db6db73ad4be47168841c4ee03c94441f41d07a0f41e5c3a83d07083d078ed07a0f41d07a0f2da0edb6db6db6f35a97c8e2107133009b424443c21da21c221d10f087443a81e40e887503a21d10e8874439706443a21ceef221d40ec221d10e8e221e10e887443a21c9c443a21d10e4e221d10e88727110e887271b6db6db6db6dceb54797cb44710838a200a9614447847447688e111d11c01b243c43a23a43a23c23a23b4474476db6db6db6dceb547998be470713b80a5c0f4487738a0e5072839dc6283941cedf1dae207903c81e40f283941c103cd97141ca0e507352c40f207941ca0e507283903c81e4258a0e507050728395850711cc507283941c6c283903c81f26141db6db6db6db6df2e75aa3cbe4710838a200bf624490ed3248114351c42380380e0390636db6dc39f2b54797c8e210713c0077c4890e90e76da21d21d41e41d41d21d21d21d21c843283a8384874874e243c43a43a43a4397121d21d21cb890edb6db6db6db9d6a8d2f91c420e27701db
def O49 := o5 W D9 8 0xeff1e0e214e2f1285d7803816038160380e038db6db70e73ad5565f238841c4f00207e2e8873c4d01f10f01f10f10f10f10f10e5d5a03d8072240ec43c43c43c43a7221e21c3b10f10f10e1d8876db6db6db6e1cb55597c8e210713b80e77878ba700e070381c6db6dc661cb52f91c420e26700a3f0f17466db6dc4e1cb55597c420e267007cb9f36db71989ad4be210712b0030f7f8f071079079079c5620f2872872872e6c41ec143943970a1ca1ca1cb850e23b8a1ca1ca1c7850edb6db6db6dc2dceb52f91c420e27701b78a5cb8070381c0e36db6e1d0b5a97c8e2107133804ef7fa24389d01f01f10f10f10e5c9a03d8072242e443c43c4397221e21e21e21e21c7910edb6db6db6db9dcab52f91c420e2770193
def V69 := o5 W D9 8 0x424407c21e10f0871087407a03cf3b421e10f0873cdd087407c81e10f2079039e66843c21e10f0872f3d0878439e5e843c81d8407a03c1d843c21e10f08784383b087843c21c1d843c21e10e795a10f087271b6db6db6db6dceb54797cb64710838a200c562440f88788740f9078878878878872f2d20ec207a0787621e21e21e21e21c3b10f10f10e1d8876db6db6db6df8b54797c8e210713b80d5c4890f10e90e81f20f10e90e90e90e5e3a41d84874874e243c43a43a43a4397121d21d21cb890edb6db6db6db9d6aa92f91c420e27701ab89103e21d03e21e21e41e21e21d89079072f0c81e81e2d88788788788788716c43c83c8387621db6db6db6db73ad51e7f2f8841c4ee03570a207c23c23c23c23c23c23803640f887847710e103d03c5b08f08f08f08f08e2d8478478470ec23b6db6db6db6e75aa3cd65f238389dc06de1440f84740f40f0ec23c23c23c23c2397211e11e11e11e11cb908e81f10f08f10f10e9c847847847847c6423c23c23977e88761b6db6db6db73ad51e612f91c424ee042309110e887843c21d10e887843a21da21c203d01e80f407a03d10e887443a21d10e8874439776407b0887443a38887843a21d10e88727110e88727110e88727110e88727110e88727110edb6db6db6db6e75aaad1e5f238841c51005a9e3e3c6c90e90e785921e21cf03443a43a43c43c43a079c6648740f36ed10e81e81e77d903d03d21d21e21d21d21cc3b243a43976e30dc5d9921d03c8d6121c9c176c9d48723621c47b24393890e4e02562ea4393890e4e024e2ea43938db6db6db6db9d6aab2f91c420e287035d
def T76 := o5 W D9 8 0x3bfc0e4317d600e2180e0380e36db6dbf5cedf5a97c8e210713c0067c05443c03da21c221e01e887443a21cf57221d40e80f443a81d40e7a9910e887443a21cbe7221d10e7a7910ea076110e88747110f00f443a21d10e4e221d10e88727110e88744391a887443938db6db6db6db6e75aa3cbe5c238841c51005d512243c43a43a83a07a43a43a43a4397c65076121d21d3890f10e90e90e90e5c4874874872e243b6db6db6db6e75aaa8be47108389dc06ae0548780f48740f4875075074874876141d41cbdf243b80f4875074876db6db6db6dceb547a00be210713b80abc0a88f01e88ed11d11d11c01b243a07a23b487088ee03d11d11d11db6db6db6db73ad51e702f91c1c4ee029de8e807c243d0d0878439e06843c21e10f087108738fd00f807c03e10f087843c21e10f0872f6d00f600e42407610f087843939087843939087843c21e10e0ec21e10f08707610edb6db6db6db6e76c2d51e5f238841c5100579dfe38ec4a17ae00e1180e0380e36db6dc51ceb54797c8e210713c006b77f81c6e2f4c01c0701c0701c6db6db8139db0b52f91c420e27800cf
def C17 := o5 W D9 8 0xe5f122e01c0e07038db6db7bb9d6a5f238841c4ce014724397d41e43c87244d41e8380e4917243c8790f21e439e4876db6db6db7bad4be471083899804ae12221e10ec221d10e7b9910e887443a21d20f107443a41d20e7b7910e887443a21d10e887243c9076110e88747110f087443a21d10e4e221d10e8873dac8874439388874439388876db6db6db6db73ad51e8a2f91c420e28802c689121e21d21d41e41d21d21d21d21c90b283b090e90e9c4878874874874872e243a43a4397121db6db6db6db802d51e5f238841c4ee035712243c43a43c43a43b03b487607607241c90e90e9c4878874874874872e243b03b039b121db6db6db6db73ad5408f2f8841c4ee03390a223a23a7111e11d11d11e11d11d11cb888e88e88e88e90f10e90e90e5c447447447447447447447240cdb6db6db6db73ad5228f2f91c424ee0399e8e2079ec6243921cf0b121c90e7af9921c121c81e40f207903ce47103c90e487243921c90e4872fcc40f6090e48727090e48723490e48727090e23f890e4872438b8487243921c5c243b6db6db6db6dbf5ceb54797c8e2107144016b4480f070214bef00701c4301c0701c6db6db873f56a8f2f91c420e27800e3
def n12 := o5 W D9 8 0xe531f3600382c6db6dc59ceb52f91c400e2670094e4f36db71673ad4f6470712b0030fc98f8b0370c725914249c01c0b01c0b01c0701c6db6db8739dbeb52f91c420e278010bc16025c0381c0e36db6e2ce75a97c8e2107133804cfc5a21cf87443c83c43c43c43c43c43c439246907601c8903b10f10f10e1d8878878878874e443c4387621db6db6db6db8737d6a5f238841c4ee039db7e02bc0381c0e071b6db716872d4be471083899c028f6fc48f9b6db7138737d6a5f1083899c01f2443b3d40e7bfa443ded20f20f20f20e48da81e81c483c83ad02c9105b20f20f20f20f20e2d907907907058d20edb6db6db6db9d6a5f238d0420e27701de
def k65 := o5 W D9 8 0x521cf625094300708c0701c0701c6db6db8b39d6a8f2f91c420e27800dbf9314801cee24fc01c4301c0701c071b6db6e04e76fad4be47108389e0039becc7d7a21cf971f1e8873d7d01f10e781a21e21e21ced71ce6385d20f10e7c1a41cdcb443c07c0799c6887887319d10f10f10f10e5ff8af312768879074d18188c2e0bc6160d10e964438b81098167443a3910e243a21d1c8871700fb0066887471b6db6db6db73b7d6a5f238841c50e070324399c8a126e00e2180e0380e038db6db71673b7d6a5f238841c4f001b9f163bfc7d58fa31cd63b4c7318dc718c63e7c5fd8aef12660b1807020f1700d07061f1702c120c0e03807b8780e36db6db6db71673ad4be47108389dc078f96c7d38070381c6db6dc59ceb52f11c420e267009ae5736db71673ad4f4470712b0030c9092b016130982c6db6db9d6a5f2390c420e267009f
def p77 := o5 W D9 8 0x261fb60218db6db874096a5f238781c4ce010b636db70e812d4ee470712b002d7e9981d81c207a83a839db63f3ca0ea0ea0e4ad981d81c283a839b141d41d98a0e249941d41d41e98a0ea0ea0e6c5076db6db6db6dceb52f91c76210713b80f8490957016130990c1636db6e1cb52f91c762107133805449012a602c1607218db6db73b396a5f238841c4ce014509110e8871087843a21d10e887443a41e20e887483a41cfc7221d10e887443a21d10e4a7920ec221d10e8e221e10e887443a21c9c443a21d10e4e221d10e4e221d10e4e221db6db6db6db6dceb547a30be4710838a200abe24487887487487110e90ec0ed21d81d81c94b243b8874876c0edb6db6db6db9d6aa34797c420e2770142fbf421e121f76843c21d8843c21e10f08739fd107843c41e20f087843c21e10f087843c21c947441d80390909c843c21e10e4e421e10e4e421e10f0878438b9087843a390878438b90876db6db6db6db73b7d6a8f2f91c420e28802d4
def d34 := o5 W D9 8 0x2472474e123c2908e48e48e48e48e5c2478472472472472872872872e123c4392392392392392392392f66db6db6db6db9d6eb54797c8e2127701cafbf121cff7121c90e0fbb121c90e487243921ca0e487283941ce8f103ca0e487243921c90e487243921c977141d8243921c9c243921c8d243921c9c2438946243921c90e2e121c90e2e121c90e2e121db6db6db6db6e04e75aa3cbe4710838a200c0a48010a4b980380e2180e0380e038db6db70e812d51e5f238841c4f001bbfde3ebc50e7f58fe71439439e162872872873d0c41e60e50e7eb8c1ce971dbe3a2c50e41e6ef8d9f10790794398de28728728732fc50e50e6038afb12de2873071b1828717021b174a1c4d287170627174a1c6c150c24f8a1c5c2871701030f4a1c5c6db6db6db6e04e75a97c8e210714381c5643a1c2a12d600e0980e01a0e038db6db7168139d6a5f238841c4f001b5f260229d2615096700702c0701c0b01c071b6db6e1d0273ad4be47108389e003dfe2c521f16490f071fc6214ddb1fa6375c6cd8fdf18d6490c0315ee258c16300e0a7e0e8580e042e0e81a24b81c491380e01fe0e838db6db6db6dc3a04b52f91c420e277021edbf0b095f06db6dc4e1d025a97c420e2670088
def W45 := o5 W D9 8 0x405cdb6dc5a1cb53b91c1c4ac00c501736db713872d51e770712b00316db71689ad4ee0e245004789c8078de70a8e45114263c01c0701c831b6db6e1f0e5aa3cbe47108389e003cb6fc4c58070390c6db6dc5a1eb52f91c420e267009ae120443c21d10e887401c887443a21d10e907883a41d20e801910e887443a21d10e887443930e483b0887443a38887843a21d10e8873ffc887443938887443938887443a21c9c443b6db6db6db6db9d6ab34797c8e21071440162d0f12443943983943c83943943943930630760a1ca1cb850e50e50e5c2878872872872871e143b6db6db6db6e76e2d4be47108389dc06a68789221ca1ca1e21d81d943b03b0392fe2872872e143c439439439438f0a1d81d81cd850edb6db6db6db9d90b54797c420e277019a
def Y18 := o5 W D9 8 0x264c0381c0e071b6db70e5aa94be471083899c02531ecd03702c0c01c0701c831b6db6e210e5aa3cbe47108389e003231cc57f9b6db713882d51e5f1083899c01f205e88788740ad20f10f10f10f10f10f10e811a41e41c3890443c43c43c43c43c43a35b6db6db6db872d51e5f238781c4ee0313027203e0218db6db8b4396a5f238781c4ce011902720366db6dc4e1cb54797c3c0e267007d80b9b6db8b44d6a5f0f038958018a03e88f11e23a03690f11e23c5223c4788f11db6db6db6e1cb5479dc8e0e26600fa
def a87 := o5 W D9 8 0x105b36db713872d51e760712b00316db71689ad4ec0e2450047f0f18166db6dc5226b54797c420e267007c827904b36db6e270e5aa3cbe1f07133803ec11cdb6dc5a26b52f87c1c4ac00c504736db713872d51e780712b00316db71689ad4f00e245004792207e265c02c1304c1320c0b02c6db6db872d51e5f238fc420e27800dc
def i96 := o5 W D9 8 0x9b736db6e2d135aa3cbe21071338036e8b8f0f20ee418c639906f209e327c6078b071366087c4c129c133810736db6db6dc5a26b52f8841c4cc029d07336db71689ad4bc210712b00316db71689ad4f40e24500478359b6db8b44d6a5f10038958018b6db8b44d6a7b071228023c18c82f9b6db713872d51e5d1083899c01f60b66db6e2d135a974420e2560062
def d81 := o5 W D9 8 0x20de426c007098db6db8b4396a5f238801c4ce012b06b36db716872d4f6470712b003178b820ae450c1700710c0701c0701c6db6db8a4396a8f2f91c420e27800e392211e4141b4e354c8a13b600e0380e418db6db713872d51e5f238841c4f001e72406d189d700e07218db6db8b44d6a5f238841c4ce0151087210641fc83d8f8720ce415c7899a0a640dc8158ca318ee304c58589c30a8e6255826b0446042cdb6db6db6dc4e1cb54797c420e27701b5d17137e6db6dc4e1cb54717c420e267007c81389bb06db6dc5a270e5a97c420e2670080
def v71 := o5 W D9 8 0x22448788748750790748748748748748742eca0ea0e1a438887487487487487a636db6db6db6e75aa3cbe470f0389dc05e22889e23a2744e89d13a4788e91d23b6db6db6db9d6a8f3b91c1c4cc01bb0b3215e8878873e3d10e84ba03e21e21e21cf1b443a126422c821a41cdeb4439b5e907887355d01f01e81da21d033443c43995688731fd10f10e6138b1314068879074d18404c0e8a9e12ed10e96443896688747027327621c1d08ac0b5a21d1c887074113006e887471b6db6db6db872d51e5f238841c50e07892441fc8a13fe00e2180e0380e0380e36db6dc5a1cb54797c8e210713c007378b90ab2146420c847907b1bc636ac63d909f205e329c6118b0f13f60b180702270740d07100f0742c12bc0e04de0e83808783a0e36db6db6db716872d4be47108389dc08660ee429c0381c0e071b6db716872d4bc471083899c02920e66db6e2d0e5a9e88e0e25600629213e602c26132182c6db6dc396a5f2390c420e26700a8
def g57 := o5 W D9 8 0x436c7f184c284cdb6db6dc4e1ce75aa3cbe210713c0054507836db6e2d1373ad4be210713380384488698a0b00b04c1308c0b02c6db6db73ad51e5f238fc420e27800d3a0700e07038db6db73ad54a5f238841c4ce01170cb1fbe230eb3218e0dc18db6db70e73ad51e5f238781c4f00189d5e430c00b1b6db71673ad4be470f03899c022e1863f6c4c3aacdb6db8739d6a8f3b91c1c4ce012bd4e6db6e2ce75a9dc8e0e2560061
def e19 := o5 W D9 8 0x44887da21e21e21e21e03e03c8c88788788746c43c43c43888788788746c07c07b710e221e21e03db6db6db6db73b056a8f3e1648e4ee0365305810f706db6dc09cec15a9f0b2472670085db6db9d82b53e164764ac00a722283c83a07a83a83c83c83a83a83a8395503d03dc83a83a83a1de40f90750761b6db6db6db73ad53a7c2c91c424ee02f11448e91d43c8788edb6db6db6e75a9f0b22c109330053439c85b900b1ff63fcc7e58fc31f6e3ddc7b38f5b1e963cfc7938f231de63bac7658e1f1c0637dc6db8d6b1ace357c6818cfb19d6335c6638caf1916321c6238c3f185e2c6c50f86530c8618ccc0c5e2745f30b0e15cc2af855709a609dc4e847627423302de050c4e825e27411b0076005c4eb6db6db6db6e75aa3cbe4710838a5c103744810e31f7e3ebc490feb1fee3f9c890f971e8e20a7b19029e3e437c414df321ae3afc7738ebb1c3637bc6d98d5b1986433c4910bf19ce448890c8318562c5c50d8163007055303a0b09215807062b03a0b11225825b80e2244700e045e0740e01c045c0e81c6db6db6db6db8739d6a8f2f91c420e28803b686d8eb72196285c01c0702c0702c0701c6db6db8b439ceb52f91c420e27800f0
def E23 := o5 W D9 8 0x107a07c0a50e50e50e5528740f20f20f20f641e50e41e81e50e50ec36db6db6db6fb73ad51e7c238849dc053e0f20f89083e21e21e21cab10e41e41e41ee21e21c83e21e21e21d86db6db6db6dced75aa3cf8471093b80a7d08c0ec0f40f40e81e81ec0f40e81ee81d03d81e81d81d81d86db6db6db6dceb53e16494471093b809e678a8670ce19c338670ce93c3386789e19c33a4f0cec1d23d07c28670ce83d8386749e91d23c4789e19d23a4f0cec1d238c6e6db6db6db73ad4f84a238849d807e789083e21e21c83c83c83c83e21e21e21e8b10f10f10e221e21e21d8a41e41f10ec443c43b6db6db6db6e7692d51e7c2c8849dc066284607607a07a0740f40f607a0740f607607441d40e81f40ec0ec0e181db6db6db6db73ad4f859238a0424ee02bb4460ec1e83d0741e83d83d0741f41d83b070db6db6db6f15a9f0b24710933007b40a81f01e81e81e81e81e81e81e81e103dc07a07c07a07a07b0db6db6db6db9d6a8f3e1644e21277013f
def H36 := o5 W D9 8 0x44ec91d23a4750e89b90f736db6db6db9d6a7c2c8ec424cc017db6db872d4f8591d884958014f6db6e7672d4f8591092b0029c4bd22407c83c0783920f20f20e9590790780f80f720f20f01f20f20f20ec36db6db6db6e76fad4f859238849dc05a78895836db6e2ce75a9f0b24710933803bedb6dceb53e1648621256005381503e03d03d03d03e03d03d03d03d2a81e81ed03d03d03d123207c07a07b0db6db6db6db9d6ab23e1648e21277016c8a24748e91d07c0f88e83db6db6db6dceb53e1645e2126600bc
def I72 := o5 W D9 8 0x81503e03d03d03d03d03d03e03d03d03d03d2a81e81ed03d03d03e03d03d03d03d86db6db6db6dceb5559f0b2471093b80c0c55c8a9941d41d147283c83a26650740f50780f90740f449ca0ea0e88f941c95907446d20e8aa8392aa0e4aa22e444c81e4aa07a2aa0ea0ee41d10f483a83a83a21640f40f440ca0ea0f20e87f941d41d0f3283a838c7661b6db6db6db73ad51e7c2c91c4250e066512f22862141c4141c0701c6c36db6dc39ceb5479f0b2471093c0067453d20f20f01f01e0e483c83c83a5641e41e41d2b01f01ee41e41e41e03e41e41e41e41d86db6db6db6e1cb5479f0b2471093b80cc70388a5836db6e2d0e5a9f0b2471093380406db6e1cb53e164862125600538979143107983983983983954c1cc1c83c1c20f20f30730744fc60ec83c83cc1d0fb183b0db6db6db6dc09ceb53e1648e212770198e07113b06db6dc3a04b53e1648e212670080
def l84 := o5 W D9 8 0x69140db6db8b438be59238842c4ce00e522213c83a13a13a13a13c83a13a13a1397109d09da13a13c83a83a07a83b0db6db6db6db9d6a8f369648e21277016993a2e612712752712712745bc24e24e24e05f20e24e85e84e24ea4e24ea4e24e85e24e0e893a93893a93a93a2d612742f42742f127127624e85e24e24e24ea4ea4e8b3849d09c49c49e41d41d03d0f3283a83958c36db6db6db6e75aa74be5923884a1c0c6a4e24e24e24e24e24e24e24e24e1d1271271274a893a13b12712712712756483c07c83b0db6db6db6dc396a9d2f9648e21277019293893893893893893893893a5449c49c49c89d893893ab049e03e41d86db6db6db6dcee25a97cb2471093b80acc9e2a49c9392748f11c93b2724e49e2792724e8bd1392724e49d1792724e89c9392764e49c93c4748e91d27a4724e91c78db6db6db6e75a97c96471093b00f6678e0670ce19c338670ce99c338674ce19c338670cec9c93927a4e19c938670ce49e2386748e87783392744edb6db6db6e75a97cb22c1093b00e2405407c03d01e80f807c03d01e80f23501e80f407c03d01e80f407a2be407a03d01e80f807a03d01e80f25501e80f27101e80f45501e80f25501e80f455a03d01e80f407a03c8d407a03e01e80f407a03c203d86db6db6db6db73ad51e7c2f9648e21288031f
def O84 := o5 W D9 8 0x127465c49c93a2705e89c93b2724ec9c93a2f24e9c24e8bd13a2f24e49d9392745e49c93a2724e89e83b0741e883913b07b213436db6db6dbc56a5f2c91c424ec040127127465c24e24e24e24e24e24e24e9c1271271274e093913893893893893893893c83c07c83c8386db6db6db6dcec45a97cb2471093b80db44e49c9392724e49d7093a2724e49c93d0781f41e8386db6db6db88ad4be592388499804566441e22231e883c41d16f441e20f00f883c03e01e05620f10723620f10745620f107883a59107883c41d15807c03dc41dc41dc41e20f1078838883c03e01e87fa20ec36db6db6db6db9d82b54797cb24710944014dcc4502c1502c462cc21f60db6db70273b056a5f2c91c424f00185c087b9b6db6e760ad4be591d88499c01de42484460ca07903a03d40ea07903c81d40ea07503a6880f407b903a81e40f2070a07407a81d8503a81d4c503a81d40e66281d01e80f45eca07503a81cac503b6db6db6db6db9d6a8f2f9648e210b144013fc5fd01f01e1a503d03d03ad203e03dd03d03c07d03b140f01f40f40edb6db6db6dc391e5f2c91c42162770153
def v14 := o5 W D9 8 0x614e14e14e14e14e14e14e14e14e9c0a70a70a74e053853853a7029c89e21d88870a780f6db6db6db6e1cd25aa3cbe591093b80ca53b0a70a70a70a70a70a70a70a74e053853853a7029c29c29d3814e24e14f10ec443c07b6db6db6db6e76fb496a5f2c8849dc064627113a366113889c44e227113889c44e227113889d2c11380bd889c44e044e227113a35e113889c44e8d5844e02f903889e01f2076240f2076db6db6db6db73ad51e5f2c91c6021288024ace0ce0ce0ce0ce0ce0ceac06706760ce0ce0cf01f40ec503b6db6db6db70e4797cb247180849dc04da4e24e24e24e24e24e24e24e24e24e24e5c127427624e24e24f01f20ec36db6db6db6f55aa3cbe59238849dc05724e24e24e24e24e24e24e24e24e24e24e5c127427624e24e24f01f20ec36db6db6db6e75aa84be59238849dc057227468c44e44e44e05e84e44ec4e44ec4e44e85e44e96113a17a13a17913913b13913a17913913a13913b13b13a33e227227466c44e44e85e44e44e44f40ec0e81e885909d81ec4234113b13913b6db6db6db6e75a97cb24714084a1c0b822722722722722756113a13913913913913913a32e227227a0780fa07a07044edb6db6db6dc396a5f2c91c50212770172
def M88 := o5 W D9 8 0xa70a70a70a70a70a70a74e053853853b0a70a72270a780fa07a0761b6db6db6db8723cbe592711c424ee029f271271271271271271271271271271272e093a13b12712712780f90761b6db6db6db7d2d51e5f2c91c424ee02b9271271271271271271271271271271272e093a13b12712712780f90761b6db6db6db73ad54e5f2c91c424ee02b913a39e22722722702f42722762722762722742f22747089d0bd09d0bc89d89c89c89d1cb113913a17913913913b22742f227227427227227627227227a0760740f445c84e44ec4e44ec0e6630db6db6db6db9d6a5f2c9288e2128702d989c89c89c89c89d3844e84e44e44e44ec89c89c89e81e03c89e81d86db6db6db6e1cb52f96494471093b80a8c9c49c49c49c49c49c49c49cb824e24e24e5c127227624e24e24f20f01f20ec36db6db6db6e769ad4be59238849dc05c77c7533a674cf19e33a674de99e33c6f4ce99d37a6764ec9e93e3633a678cec9d33a6f4cec9e27c6749e889933b2745ac99d938c7e6db6db6db73ad4be4a23884a1808329c29d853a37e0a70a722f0a70a70a722f0a746ec14e14e14e14e44e05e44e14e45e14e14e45e14e45e14e45e14e45e45f4d0a722f0a74720d014e45e14e45e45ecd0a722f22722f0a70a70a788765188878870a722f0a720f443c44edb6db6db6db9da4b54797cb2212870356
def d68 := o5 W D9 8 0x12747ec24e24e85e24e24e8fb849c49c49c0bd09c49d0bc49d0bc49d0bc49d1c12742f12742f42f4e893a17a13a17893893b12742f12712712742f12742712712780f40f12742f42740f457c84e81e46b0db6db6db6db9d6aab2f9648e2128702f993893893893893893893a7049c49c49d3824e84ec49c49c49e03c49e03e03d86db6db6db6e1cb55597cb2471093b80b8c9c49c49c49c49c49c49d3824e24e24e44ec49c49c49e03e03d86db6db6db6dcee55a97cb2471093b80a26722f06742f06783419c19ca9c19ca9ca9cba0ce54e0ce0ce85e0ce0ce45e0ce45e0ce0ce0ce0ce0ce45e0ce0ce14ec29c8bc19c19c19ca9c29c89c19c29d03c19c19ca9c19c83d11f113853943b6db6db6db6df6e75aa3cbe4710943817253917853917853a3d60a70a722f0a70a722f0a722f22f2e853a3ce0a70a70a70a722f22722f02f2270a722f0a70a70a7614e45e14e14e14e45e14e44e14e14f10f10e14e45e14e41e88d889c29e21db6db6db6db6e76bad51e5f23884a1c0bb69c29c29c29c29c29d3814e14e44e14ec29c29c29e21c29e03db6db6db6db70e6bad51e5f238849dc05029c29c29c29c29c29d3814e14e14e24ec29c29c29e21e03db6db6db6db6e76fb5d6a5f238849dc04d227113a3be113889e40e227113889c44e22747044e227113a38227017889c44e8ed844e227113a3ae11380be40ec44e22707444e227113958227903889e01f207903c81d86db6db6db6db73ad51e5f2c9388e2128802a6
def r42 := o5 W D9 8 0x49d21b093893a42612712712712747dc44e05f20e24e868938b824e2e093a3890793a24e8f3849d1c12717089d1c127127624e24e905849d1bb093893913893893893a2de90790790780f44cd20f20e9630db6db6db6db9dbeb52f9648e2128702ff9389391389389389397049c49c49c49c49c89c49c49d217093b12712744bc1630db6db6db6dc59ceb52f9648e212770178ce19c3392724e8959b6db6db6dceb52f964862126600a893893893893893893893a7049c49c49d3824e44ec49c49c49c49e41e03e41d86db6db6db6e1cdf5a97cb2471093b80b8c4e44e44e44e44e44e84e44e44e44ec89c89e03c89e81d86db6db6db6dceb52f964a2471093b809844e44e44e44e44e44e84e44e44e44e44e903889c89e03e81e81c113b6db6db6db6e75a97cb2471a0849dc05464e49c9392724e49d1392724f03e83d070db6db6db6f75a97cb247109330075de02f01780bc05e02f47dc02f01780bc05e005e02f01780bc05e4e00bc05e8e00bc05e02f01780bd1c01780bd80bc05e02f01780be01e02f807c03d86db6db6db6db73b616a8f2f9648e212880263
def Z79 := o5 W D9 8 0x9391389389389387449c49c49c49c49c3a24e44e24e24e91d849d893893893a2fe453c1630db6db6db6dc5a1cb52f9648e21277019cce19c3392724e19c33a2966db6db6db872d4be592188499802fa4e90d849c49d23309389391791389389381791389399389399399397449cc9c49cc9c49c8bc49c1d12722f22722f12712732732748bc24e64e24ec49c8bc49c49c89c49cc9c89c49c49d18f183907a28e2273071b186db6db6db6e04e75a97cb247109438191c9c49c49c49c49c49c49c49c49c49c3a24e24e24e1d127227127624e24e915849c49c49d44450c1630db6db6db6dc3a04b52f9648e2127701bbce9158338670ce19c338674ce19c33a670ce19c3392764e49c93a44e0ce49d1392724e8c5833a4744fc89c93a276db6db6db73ad4be591d8849d8074b38670ce49c938670ce89d9b6db6db6e1cb52f964762126600bea714e29c538a714e29d13a26e6db6db6db73b396a5f2c884998032a4e127093849c24e1276024e427093849c24e127093849c9c093849c9c093849c24e12717024e12747024e4276127093849c24e127093c41c24e127807c41d86db6db6db6db73b7d6a8f2f9648e21288027e
def A81 := o5 W D9 8 0x31e250c70c748f0c70c788f0c70c70c70c70c70c748f0c7507487907c1431c31c31d23c31d03d21d21e21e23c31c31d23c31d41d21c64f063a47863a47863c47863a47863a47a47a4ae0c748f507493c18e91edb6db6db6db9d6a8f3e11c4210287030adf1d4ce99d37a674cf1bd33a674cf19e33a674de99d53aa794f8d8ce99d33a6f4cf19d33aa789f19d33a6f4ce93d25726754e3259b6db6db6dceb54a97c8e212860208cf150ce19d278670cf13c338670ce19c3386749e19d43a4790f850ce19c33a4f0ce83d23a4788f13c3386749e19d43a47191cdb6db6db6e75aa54f8471093b00fcc9e4c12712752712712792712712712782712712742f1271275271275271279271279271275271275275272e893a17a13a17893893b12792712712712752712742742f12712790712712752712740f493c84e24ea4ea0e4a893a83b6db6db6db6dceb54797c92471094381a8488a0f20e81ea0ea0f20f20ea0ea0ea0e5540f40f720ea0e81f20ea0ea0ea0ea0e4d50761b6db6db6db73ad51e7c2491c424ee032d247248652752748dca4e911921f293a17a93a40642f42f47fca4ea4e8f9949c9d42f47bc8f191d52727549c9d474c8e390bc9d42f47549d49da17a38646dca4ea4e8d390bd0bd49d49d193230e52745dca4e8b1915b2178c8618ccc36db6db6db6e75aa3cbe5923884a5c0d4f0938093849d21b049c24e12748cc127093849c84e127093849c24e12723424e12727024e12743424e12707424e12709383a127093849c1d093909c24ec24ec24ec24ec24e127093849ca2049c24e91024e8ab81630db6db6db6db70e73ad51e5f2c91c42510065b2748fc24e24e909849c49d09c0be41c49d1fb093893a1a24e0e893a3d61274711df27449d1c1274711cf27449c1d42747049c49d893a37e12746cc24e24e8d1849d09c49e41e41e41d183093a2e612780f454d20f20e9630db6db6db6dc396a8f2f9648e212870335
def x72 := o5 W D9 8 0x1b6dc15f2b53e0c8914011e2911e23a4ee90f11e43836291b11e23c4788edb6db6db6e760ad4f84716133007dedb6df2e760ad4f82c2560053c789431c31d23c31c31e23c31c31c31c31c31c31d23c31d41d21e41f050c74870c748f0c740f48748788788f0c7487691e141d21ca23063a47863a47863c47863a47a83a4de0c748f6db6db6db6dceb5479f08e2109943815cc88a0f20e81ea0ea0f20f20ea0ea0ea0e5540f40f720ed41c207c83a83a83a83a8393541d86db6db6db6dceb5479f098471093b80ce67c6a98e98e99e98f18f19e98e98e98f18f18e98e99e98e89e89e89f8ac63a27a63a67a27c63a47a27c47c63a47a4ce4c748fa5525f044f194c98e99e98e99f18f19e98e99e98e99e99e92d931d33d13d253263a67b6db6db6db6e75aa3cbe4710840a5c0c763e2548748748f48748788f48748748748788748748f487507487907c1621d21d21d263243c43a43a43c43a43a43a47a47850748748748f48748f88788f48748f5072b121d23db6db6db6db73ad53a5f238842050e054b22303d03a83a83a9641d41d41d41c303a83a83a83c83a83b03b039b141d41d41cd8a0edb6db6db6db9d6a5f238b04210277018d
def E53 := o5 W D9 8 0x49d1392724e49c9392744e49d29b25264a1d246db6db6db82b9d82b53e11c99803f631b6db73b056a7c238f09580172623129304a0c93b9b6db6f973b056a9d3e11c99c02823024fe6db6e0af960ad4f847256006e98db6db73b056a9d3e11c6e4ce00cf144a1d11e23c474a0d21e23c5223c4788f11db6db6db6dceb54e9f08e3226600f993f9b6db82b9d6a7c238c8958018a4fe6db6df2e75aa74f8322560062
def T55 := o5 W D9 8 0x21f2421e43f1643e0790f21e43c8790edb6db6db6e7692d4f82c109330071c9183d0790ea1d43a8750f21d83a8750ea1d4383366db6db6db792d4f8471608499804367caa8ea3a8ea3c8ec3a8f43e2c8ea3a1ea3a8ea7c8f27a8ec3a8e0cd9b6db6db792d4f84710932809dd6292b1488f11d2af48788f21e23c4788f11e23c8788edb6db6db6e762ad4f84710933008c6db6df2e762ad4f821256005381503e03d03d03d03d03d03d03d03c207a07c5503e03d03d03d03caa81f01e81e81e81e81e81e05f9b6db6db20a9539b73ad53a7c2389c424ee039702a07c07a07b6d03da07880f681eda07b6db40f6d03c340f0d03db73ad53a7c23884122ee02497c2744f0d44e89d29f22744f0be13c2f44f0bd13c2f44e89d13c2785e89d13c2f44f0bd13a52e4a3d11e13a51688f8544e89e13a4f644f03db6db6db6dcec15aa74f8472760229
def D47 := o5 W D9 8 0x43e2843e23c47c0e43e23b6db6db6db9da4b54e9f0304cc017512243a43c43a43a43a43a83c83a83a8384874874aa43c43a43a43a43c43a83a43a43a43a43817e6db6db6db6dceb54e9f08e2c1093b80d74b4c967943a8750f21e43b074b1ca1e83a57e90e83d07a872aa5764adca1e43a56650ea1caaa1d43a8790e93d943b0743bca1c19f2872aa87067cdb6db6db6e75a9f08e2c1093b011c544b0c150ab6db6e1ce75a9f08e2c1093380444874b2d41e43856492b21e43c8790f21e83c8790f21db6db6db6e1cb53e11c58212660113db6dc4e1cb53e0b0424ac00a7474b0c51cc3a55e28e51ca3a4ee30edb6db6db6f973ad4f82c10933006f6db6e1cf95a9f058212560053
def W94 := o5 W D9 8 0x71b6db6e7712d4f8471b88499c019781c10c6db6db9d94b54e9f08e21267007a83c83e2420f8878878874bcd10e41e41e41e41e41f10f10e221e21e21d2bf107907c43c43c43a5de887887887887289cdb6db6db6db9da4b54e9f08e2127701f48a24748eab11d23a8790ea1d23c4748e91d43a476db6db6db73ad5307c23884998041a2891e23a4750f21d23a4788ea1d23b6db6db6db9d6a9d3e11c304cc01bb0f21e89f0a89d13a5ce44e89e23a5c644f83d13a2744e89c87a2744e89f07a2721f11e23c474b7d11f07a276db6db6db73b496a9d3e0849d8070e3c4792724e49c9388f60edb6db6db70573b496a7c10933005dc3e2843c87e2c47c0f11e23c4788f11db6db6db6dced25aa60f82126600e3
def Z42 := o5 W D9 8 0x20f07131b143943943954a1ca1d317262620f20f20f20f650e083ca1ca1d2c7107943943943934a1d29714394394766db6db6db6df2e75aa74f8471093b80f5f03898792812c3230a3736db6e1cf95aa74f84710933805861cc3aaa61e21e43c8798730e08790f30e9498c398728ccdb6db6db7057cad4f847109330090544c3c130b0b0a2f36db6df2e7712d4f8471093380505405159b6db8c3e56a7c2388495801b76db6f973ad4f8351092b0029cc0c90e97f921d21da83840f4874bec90e90e90e554874874874a3cd21d21d21db6db6db6db73ad53a7c238dc424ee02edc6db6dc396a9d3e11c6e212670065
def d46 := o5 W D9 8 0x4a36db70e5a9f08e3c1092b002e4a06db6dcecf5a9f08e21256005fce9998338678a8670ce19c33c4f0ce19c33c4f4c4c97f833c474cad21f0a19c33c0f28e51e23c4f0cf21e2394866db6db6db73b896a7c238849d8074b38670ce19c33a65e4c3d0c48e51f9b6db6db6e30e75a9f08e2126600daa8db6db9d6a7c23910424ac00b72490e985a83952492b21e43c87a0f21e43c876db6db6db73ad4f8471a88499803ef3c543386749e19c33c4f0ce19c338670ce83d23a0fc28670ce83d32306741e91d23c4789e19d07a47024cdb6db6db6e75aac8f8471093b00ddc1507a0f41e83d07cac0f41f03d07a0f41e83db6db6db6dceb53e11c5e2126600fb
def F70 := o5 W D9 8 0x338670ce19d35b26a68606748e19ca5736db6db6dc621cb53e11c424cc01cb28db6dc396a7c23910424ac00b9289a982a12cb230a5336db6e270e5aa74f8471093380554a0a8293cdb6dc6226b53e11c424ac00edc0e36db6e1cb54e9f08e3f109338037674ccc19c33a68e0ce19ca78670ce19ca78670ce19ca3a68630e98b8a390f4b9c19c3390f28e51d23a53e0ce61ca394966db6db6db82b9d6a7c238849d807a738670ce19c338670ce454cfd0c0cf11c33948e6db6db6db874156a7c23884998040267e50ec1d83841ea1d43aaa67650e94d983a8750ea1db6db6db6dceb53e11c78212660116
def T20 := o5 W D9 8 0x33c543386749e19c33c4f0ce19c338670ce19d2786750e91e43e14338670ce93c33a0f48e91e23c4f0ce19d2786750e91d37b36db6db6db9d6a8f3e140424ec03f31448f11d23a8790e91d23c4748edb6db6db6e75aa3cf8500c13300696785419c19d13c19d13c19e13c19d13c19d13c19d13c19e13c19d13c19c19c19c19c19d13c19d13c19d13c19d13d21d11e21f0506706744f4474dcc0ce89e88e89e0ce81e88e88f08f09e0ce88ed13c243a2394d66db6db6db6dceb54ea3cf84710943818c44890e90f10e90e90e90ea0f20ea0ea0e121d21d21d2a90f10e90e90e90e554874872aa43a43c43a43b4870a0e90e90e90e90e00d9b6db6db6db73ad51e7c238b0424ee043536b26c649e93d34b24f89e99b927a4f49f13e27a4f4c9c93d31f260e4bdc975a27a4f4b6c96b927a55649e93e27a54649e8798a6714c66db6db6db73ad53a7c23884a18086f06700ce0ce999819c19c19d34703383383383383383383383383390a9b3931b260683019d2d302782782782782783394be6db6db6db6e1ce75aa74f8471093b80fff038db6db73ad53a7c238fc424ce00dd9d35f0670cf13c33c4f0ce19c3386789e19e278674d5c9a7a43e1433c4f0cf11d2cf06781e13e23c4789e19e27c8788e52d9b6db6db6e1cb54e9f08e2127601f5
def L35 := o5 W D9 8 0x638c718e9cd93930c72a0d1418edb6db6db716871f08e210b133006868db6dc38f847218842c4ac00b5a27261284a14fe6db6dc4e1c8f3e11c42162670099d09414f66db6e2d133e11c42162560074d038db6db8723cf8471f8842c4ce00df9e2a19c33a4f0ce19e278670ce19c338670ce93c33a8748f21f0a19c3386749e19d07a4748f11e278670ce93c33a8748e53b9b6db6db6dd8b5479f08e2127601f9cf150ce19d278670cf13c338670ce19c3386749e19d43a4790f850ce19c33a4f0ce83d23a4788f13c3386749e19d43a4729ccdb6db6db6e75aa68f8471093b00fcc88a0f20e81ea0ea0f20f20ea0ea0ea0e5540f40f5075079079075075075072aa07a07c83a83a83a83a83871e50750750729bcdb6db6db6db9d6a8f3e1408e21277020b
def N16 := o5 W D9 8 0x9db81301a2c6db6d3ab409cec15a9f08e2726700989db948db6db7cb9d82b5479f04e4ce00efa36db7027cb056a7c1392b002d45123c4748e83e43a4748f11d23b6db6db6db9d6a8f3e11c4a4cc01a502a75680f80f80f80f80f6e03db80f701e1b815b80f6db6e03db80f0e03c39d82b5479f08e09177013dc36c08139d82b53e11c122ce00bf8f12c4a9d1831c31d23c31c31e23c31c31c31c31c31c31d23c31d41d21e41f050c70c70c748f0c740f48748788788f88f018e91e18ea0e90e545831d23d23d38b063a47863a47a47a70e0c748f5074e0d42a6fe0c748f6db6db6db6dceb5479f08e210b143819563a73e18e31c638c791e31d397271e18e31e478c781e23e438c791e31e83c872a1c31e478c7a0f8518f23db6db6db6e1c8f3e11c421627601bb
def a89 := o5 W D9 8 0x2636db6e760ad4f8471d92b002dcf1cdb6dbc5ceb53e11c644ac00c57c4e93c6a4e93a4e93c4f17a4e93c5e9e993cf48f13a79691f152749e0f6db6db6de2c15a9f08e4ca0289604f1cdb6dbe5e2c15a9f08e4ac00d9b6db78b056a7c238ec958014e52474f1d43ca48f23b6db6db6f15a9f08e32255009edb6df2f15a9f06448a008f02a77e80f80f80f80f80f4eed01f01f01f01f01f01f01e00d8161b01f01f01f01e9d9a03e03e03e03d1b01edb6db6db68153af39d82b5479f08e2727701e5
def s65 := o5 W D9 8 0x231b6db73b4992c15a9f0958017230051e256db6e2702693056a7c25600769f11d23c5523a4748e91e23c4f48e91e27a7e64fbd21e23a7d690f8548e91e07a474f8d154f5c91e23c4f48e91e27a4748f13d23b6db6db6db9d82b53e11c504ec040f5027ce4f4cdb6db7cb9d82b53e11c504ce0111289ef9b6db6e760ad4f8471b8a099c01de4921d3e75079248790e9eda489e5a43c8790edb6db6db6e75a9f08e3214133007dcf1cdb6dbe5ceb53e0c8504ac00c5782f05e49c9392724e49c9382f24e9ef93d31313db491b6db6db6de2e760ad4f8472660119
def m70 := o5 W D9 8 0x118058025823141b36db6df2e7693056a8f3e133804f460011cdb6dc09f2d260ad4f84ac00dd91b6db6e7693056a8f3e0dc99c019e8f1428e51e23e0728f11ca3c476db6db6db73b496a8f3e0c89980342816501c83e13c2784e14d983e1613b07500d09e13c27c1f09f07c2784f83e13b0760ec1e07b0784f83d83c27c1ec1f07c276db6db6db73b4982b5479f09d807d2302972313fb115b6db71373b4982b5479f099c0263236db6dced263b056a8f3e1338033cffc9fd8c3852630e61cc398760e61db6db6db6e04e7693056a7c26600df
def Y52 := o5 W D9 8 0x1b6dc25f2b53e0c8914011e86e50cd08f08f08e029a1450bd08f08f08e8d84784780f80f84784780f507ca0ba11e11e11d413423c23884784784762c07c07b6db6db6db6e7693056a8f3e11c9dc08423098a1381a058db6db89b9d82b5479f08e4ce012b30231b6db6e763b056a8f3e11c99c01ce856509c027942328360e06db6dc09ced260ad4f84726700b6981b6db73b2582b53e11c958017a60681c6db6e270260ad4f847256006e8c6db6dced260ad4f83b256005c
def F14 := o5 W D9 8 0x144728b60a8ca27836db6dece75aa3cf84719133804f53e6db6e04f65a9f08e32256005f8a28a688f11e23a89e90f11e23c4788edb6db6db6f65aa3cf847191330072d0fcdb6dc25ecb53e11c644ac00c543f36db6f97b2d51e7c1912b003145144744788f11d44348788f1488f11db6db6db6dceb5511f08e3226600e3a1f9b6db84b9d6a7c238c8958018a87e6db6df2e75aa88f8322560062
def Y10 := o5 W D9 8 0xdb6e2cf95a9f06448a008f46b36db6ff7cad51e7c1912b003151ccdb6dbe5ce8f3e1a0644ac00c5b6dc09f27c340c8914011e8d66db6df2e75aac8f8322560062db6e1af95a9f06448a008f46336db6dceb5479f08e371913380376db6dceb5521f08e322560053
def M29 := o5 W D9 8 0x1281b6db813e56a7c238c8958017ea292e524ca47948b290e520ca3d947728de513c0259443291b6db6db6df2e75aa3cf832266012aa3f9b6db873e56a8f3e0c8958018a78e6db6df2e75aa34f8322560062db6dc09f2e75a9f0644ac00a7b6db813e56a8f3e0c8958014e78e51fc68a359473287e011c68db6db6dc09f2b53e0c895403028fe6db6df2e76fad4f8322560062
def I32 := o5 W D9 8 0x52dcdb6dc096a7c3791c644ac00c54b736db6e75aa3d0e7c1912b00316db7025aa1cf8322450047a57a23c5223a8ee88f41e2911e23c476db6db6db73a3cf868238c8998038a8e66db6e04e73e1a08e3225600628a294e88f11e23a8de81f03e2911e23c4788edb6db6db6e75aac8f84719133007cd1acdb6dc35ceb53e11c644ac00c528a4f827ce6db6dbe5ceb5479f08e322670089
def O83 := o5 W D9 8 0x29166db6dc09ceb5479f08e32267006ea6594d7294e52fca5794d3291e527ca43868a23945b009e1636db6db6dc09ceb53e11c644cc0257a36db70e812d4f8471912b002d4a36db6e75a9f08e3b1912b002e532d1488f11d48344790f1488f11e23b6db6db6db9dbeb53e11c644cc01c547f36db71673ad4f8471912b00314a294e0a3d898db6db7fb9d6a8f3e11c644ce01254bf04a29766db6db9d6a8f3e1bc8e322670089
def B67 := o5 W D9 8 0xa7d9b6db7cb9dc4b53e0c8958018b6db8c3e56a7c191228023d3cca77a23a9be536d11e23a99e88ea6394c344788ea59a23a95688ea51949b28ce90ea09a23c8788e9f5a07c0f517ca2ba23c47014d11e23a89688f11e23a7666db6db6db73ad51e7c238c89d809a6996535c54525cdb6db8739d6a8f3e11c644ce012b4eb44788f11d4e748788f11e2911e23c4788edb6db6db70e5aa3cf84719133007d538cdb6dc5a1cb53e11c644ac00c54e336db713872d51e7c1912b00316db71689ad4f8322450047
def P90 := o5 W D9 8 0x151b423c28a8ba11e11d513423c23c23c23c23c23aa16710e221e11c0d8521b08f08f08f08f08e8d8478478476db6db6db6dcec15aa3cf8471913b80eb543c150736db6e20e75aa3cf847191338040543ca81813218db6db8139d82b53e11c644ce012550f45223c4753fd11e43c5223c476db6db6db73b896a7c238c8998035e9f66db6e30e75a9f08e322560062a83950329fe6db6dbe5cec15aa3cf832267008ca7d9b6db883e56a8f3e0c8958018a9f66db6e04f960ad4f8322560062
def P86 := o5 W D9 8 0xb1b6db6e760a3cf868238dc99c019a636db6dcec15aac8f8471b9338033c6130231b6db6e7653056a8f3e11c99c01f76db6dcec15aa90f8471b933802fc4e89d13a2744f09d13a2706a8c6a227be6db6db6db73b056aa43e11c99803b603c8c851527423c23c23a3611e11e03e03e11e11e03db847108f08f01edb6db6db6db9daec15aa3cf847277015e98a91836db6e04e76bb056a7c23933803cedb6dced760ad4f83b2560053
def z98 := o5 W D9 8 0x8c0a359b6db86be582b53e11c95801bb6db6f973b056a7c1792b0029d54caa7954b2a8e550c42aa7e54ecc150d467282e4fbc86218a9b88c2315332a5e2308c431b6db6db6db73b056a8f3e11c6e4ee033531b6db70e60ad51e7c238dc99c019f6db6e04e760ad4f8471b933802fcc6db6db9dc4c15a9f08e37267006798db6db73b7d82b53e11c6e4ce00cfc08c6db6db056a8f3e1bc8e372670071
def Q19 := o5 W D9 8 0x11814fb36db7187cb056a7c2392b00376db6df2e760ad4f835256005398ab9858148336db6df2e76fb056a7c239338048cc0a3f9b6db8b3e582b53e11c95801b618aaf8051ecdb6db7fbe582b5479f08e4ce011bc262ace26051dcdb6db7cb9d828f3e1a08e4ce013130b028e66db6e04f9609f0d0472560075980d557c146f2ab66db6dbe5cec15aac8f84726700a0
def b31 := o5 W D9 8 0x218157f0541cdb6db883e582b5479f08e4ce011b188c0e2ae6260525cdb6db873e582b5479f08e4ce0149313d30524cdb6db7cb9d82b5469f08e4ce01113059440a479b6db7027cb9d82b53e11c99c022e300522cdb6db813e582b5479f08e4ce00fb313d346aafe561cab994272abe068955673101a1503293e521ca0d93b736db6db6dc09f2c15a9f08e4cc02a1600a7cdb6dc09f2bc5a9f08e4ac00d918abf858157b29fe6db6dbe5cee260ad4f84726700a1
def w24 := o5 W D9 8 0xa714e49c938a714eadd9567295e8a36db6db6dc09cec13e1a08e4cc01b731b6db73b04f868238ec958016ef84e89e1a89d13ab6644e89e17c2785e89e17a2785e89d13a2784f0bd13a2785eab1953b40f84ea55a07e1513a2781ead5913c0f6db6db6db73b056ab23e11c9d808224e89c9392724e49d1392756bcaaf94a7491b6db6db6e1ae760ad4f84726600f28c6db6dcec15a9f08e3e256005c82c0f81eaada07c0f81f03c1b058d81f03e07c0f6db6db6db73b056a7c238bc998041a0aad190c46ab3e50dc462b362315971188d564cac7958b2b0655dc4601aab784555acab1981a150b2946526ca0f93f327766db6db6db6df2e760ad51e7c2393b8101d8ac3805466db6dbe5cebc5aa3cf8472670087
def M86 := o5 W D9 8 0x2f427427427576c84e84ed09c017a13a13817817a13a13a13a13a3509d5432986a1109d5d3218db6db6db6db9d82b5479f0de4727701a6ce19c338670ce89d5d7297e862b9e6db6db6db813056a7c3791c998036a636db6c15a9f0de471d92b002dd73c8c2613029766db6db9d82b547a1cf847267009b9814b736db70260ad50e7c2392b0036e7868670ceae383386785e19c338670cf0bc3386785e19c17c2784f0bc3386785e19d07a0f90f850ce19c33c2f0ce83e43c274eccdb6db6db6e75aa3cf86b2393b0104670ce19c338670ce19d1390f21e43c87b6db6db6dc09ceb53e1ac8e4cc01cd4e29c53ab7e14e29e538a744e89d13c2714f0bd138a7960a714f29c53aad654fd21e13a96614e89e17a2781f21f2829db6db6db6dcec1479f0d04727601e5
def t66 := o5 W D9 8 0x24e49c9392744e49d5fb2afe543d246db6db6db8c39d82b53e11c998037231b6db73b056a7c2391095801722911e23aaf690f11e43836291b11e23c4788edb6db6db6e760ad4f8471a933007dc9d5ef12705f09c93c2f24e49e1a49c9392724f0bc9392784f0bc9392785eabb954712724f0be23c27533d11f0a49c93c0f6db6db6db73b7d82b53e11c9d807c64e49c9392724e89c93abd655cca65a48db6db6db71673b056a7c239330073cc6db6dcec15a9f08e43256005b89d09d09d1a44e44e44e8d22722722756cc44e44e44e44ec89c213913913913abc655bca63a442276db6db6db6dfee760ad51e7c2393b80dac30984c6db6db9d82b5479f08e3a267007b
def Z38 := o5 W D9 8 0x230984c6db6db9d82b5479f08e3b267007a93abfe44e0bc1792757bc49c93ac2e24e49d5b312724e49d5db12744eae389392756fc49d6132c1e564cac5954f2a4e545ca6d942f280624e49d3bf36db6db6dc09cec15a9f08e4ec04872724e49c9392724e49e13927509cb0594d749093b6db6db6dc3a04c15a9f08e4cc0211842636db6e04e760ad4f8471d9338039582caeb88aadd918150a9194d3284626279e8d462c0e2636db6db6db9d82b53e11c764cc023d31b6db873056a7c238ec958016e606db6dcece60ad4f847256005e93abfe24e0be139278692724e49c93c2f24e49e13c2f24e49e17ab06552c49e13abee88f09d513447c292724f03db6db6db6dcee260ad4f84727601d4
def L31 := o5 W D9 8 0x1184c6db6db9d82b5479f08e3f2670071be13a2758dc89d13c2f44e89e17a2744e89d13c2785e89d13c2f44f0bd13ac5e589d11e13a9de88f8544f0bd13a2785e89e07b6db6db6dc3982b5479f08e4ec03f72724e49c93a2724eb19962b29d6921276db6db6db8b43982b53e11c998039e636db70e60ad4f8472192b002dc613162b03429ce6db6dc4e1cc15aa3cf847267009b981a14e336db71689b056a7c2392b003af098db6db873056a8f3e11c7e4ce00dd13a139139139139139138227227227227227227227427227227227227587cac794df48844e44edb6db6db6dc09cec15aa3cf84727701a9
def B46 := o5 W D9 8 0x430984c6db6db9d82b5479f08e38267007b8604a4c165336db6df2ee60ad51e7c239338046ca1c1653131b6db6ee73ad51e7c238c899c02264fe6db6df2ee5aa3cf8322560062b25a17ac8658ed0bd6232c3685f0bd60342f85eaf9a17abce577d0be17ab9685f0bd5c342f56dd0bd5a72aae54aca8f94f72876503d0be17c2f4fdd0bd3c336db6db6db9d82b5479f08e50c04b7817802f02f02f57fc05e05e05e05e05e05e05e05e05e05e82ac8e567ca8da0502f6db6db6db6e20e760ad51e7c2393b80bf431184c6db6db9d82b5479f08e40267007bbc0bc0bc0bd913822722757bc44e44e44eb0b889c89c89c89c89c89c89c0bc89c89d4372c7e566caa994f348844e44edb6db6db6dc39cec15aa3cf84727701f0
def V40 := o5 W D9 8 0x944c3c015266db6dc41f2b5479f08e21267008c8a261e0b33929302a3cdb6db813e582b53e11c424ce01572ff068a1288a04a3cd0c431b6db6dcec15aa3cf8471b8849e0031e2459bd10f10f10eb35a41e21c948922b10f10f10f10f10e95887887887595d10f10f10f10f10e945a21e41d888788788746c43c4380366db6db6db6dceb5479f08e321093b8115d99c1c2a250e02c1636db6e04e75a9f08e32109338052599c165325061636db6df2e75aa3cf83210933804c49fc38db6dc09f2b53e0c8424ac00d57817817935817802f02f02f005e05e05e94f80bc0bc0bc0bc0bc0bc0bc0bc0bc0bd05597cb2d965740a05edb6db6db6dbb9cec15aa3cf84727701cd
def r89 := o5 W D9 8 0x49183d0750ea1d5643a8790ec1d43a876db6db6db73ad4f8471588499803964450790740f5075079079075075075072aa07a07b90750740f50790750750750750726a83a83954e6db6db6db6dceb5479f0a8471093b80dbcf5a4d08f09e09f0ac23c23ad1684784784f84f4cdd08f09f08f09f08f08e09f08f09f08f09f08f08f09f08f09f08eb419677443a23684759cd10f82c23c23c23c27c23c07827acc684784f84784f84f108f09f09e951a11e13e21d0ff42395466db6db6db6dcec15aa3cf8471094381bc4f04f04f4ccc09e09e09e09e09e09e09e09e42ad1e59fd02827b04f009e09e09e54f9b6db6db6db8839d6a8f3e11c424ee030d281c2636db6dceb5479f08e4010933803d4474474ccc88e09e09e88e09e88e09e88e88e88eb43967b08ab37a844474474a7c88e09e09e88e88e10fb15366db6db6db6e04e760ad4f8471093b80ec548a25021ee4636db6dcec15a9f08e3b10933804a42928b3f91459ec98982cd64150c596c1297152e6db6db7cb9d82b5479f08e21278010b
def L70 := o5 W D9 8 0x450381c4636db6e1cb5479f08e38109338042540e231b6db6e76fad4f8471c08499c01e6281c10c2636db6dcecb5aa3cf847109338043d0e50e9520f59fc50e50e50e98b96af107907907943943820f28720f2872870b2d8a1ca1ca1cab736db6db6db6f9772d51e7c238849dc06c6a261e00ab336db6df2ee6fad4f847109338045c3c43c43c83c83c83c43c43d2e7087887887907887887887887b10f021e41e21edb6db6db6dbb9ced25aa3cf82127701778f89521d21d23d21d21e23d21d21d21d21e21d21d23d21d41d21e41f0588748748748f48740f487691e221e23d21d21d23d21d41d21caaf443c47a43a47a43a47a47ad4648748f5075a6c90e2ad9b6db6db6db73ad51e7c238843250e05c79e2a19c33a4f0ce19e278670ce19c338670ce93c33a8748f21f0a19c33a475a7c19d07a4748f11e278670ce93d23a8748e5559b6db6db6dceb54e1f08e2127601fd
def I35 := o5 W D9 8 0x1056da47103da0f6d23b6da470d2386dceb53e11c440916600bd81503e03db681f01e81ed03d03d03da078681e103d03d840f40fa2b9d6a8f238841205177012481503e03d03db681ed03c207a07c07a07a07a07d1503d03d6d33681edb6d03db40f0d03c39d6a8f3e11c4609177016c9e13c2784f613d07b09ec27b09e1b9d6a8f3e03c122cc01673d693123927827ad9624724724f24f4d2c48e49e48e49e48e48eb63891c91c93c91c93c91c91c93c91c13c91c93c91ca1d11f123ad862875acc48e41eb55813c91c91c93c91c83c91d927804f598c48e48e49e48e50e48e5619b6db6db6db7739d6a8f3e11c4250e06813c13c13d2a09e09e09e9504f04f04f4d1c09e09e09e09e09e09e09e42a0ab5fa0504f04f609e013c13c13cabf36db6db6db70e772d51e7c238849dc076e8e28e999851c51c13c13c13c51c51c51c51c13d055aecb57813e05628e051c13cabb36db6db6db6ee73b7d6a7c238849dc0622d7e4875aec90e90ea0ea0e103d21d21d21d2a90eb5b921d21d21caa90e90e90ed65f243b487487487487006cdb6db6db6db9d6a8f3e11c702127701d6
def M43 := o5 W D9 8 0x17817b605ec0bc017817b02f6db02f6c0bc302f0c0bdb816055bed01ee03d6a8f3e11c4209040bb809d5bdcb79a07b703dc0f0b75a07b81edb703db81e1c0f0e07b6b6479f08e21048b300825bbc180dc0b63e11c4209156005fb7782dcec4602d91e6923884122ac00e780e03491c42091450041c45b9c1b0184b6479f08e091560068c3091e692382451400fa056da07880f681eda07b6da078681e1a07b681f01e81ed03d03d03d6df39d6a7c2388412071770136
def S61 := o5 W D9 8 0xd81165a9cc8e21048ab0026dc3cb8b883c83d907b20f6d907820f4eacc83db20f6d907b6d9078641e1907b70273ad4f847108245dc05262b0db01c3a04b53e11c4209167006ab87a0580f80f6e03db80f101f01ee03db815b701edb701e1c078701edb9dbeb53e11c42091770130c36038b39d6a7c23884122ce00bf02a07c07b6d03da07880f681eda07b6da07b681e1a078681edb9d6ab23e11c42091770115815b681e103d03d703407a07a07d9203da07a07b681edb681e1a0786d03db40f6dceb53e11c5021048bb80a8c15b683c40f683db41edb683c341e1a0f6de2b53e11c420916600cb
def G55 := o5 W D9 8 0x101501f00f407b6d01ed01e101e80f5cec80f807a03d01e80f5cdc80f807a03da03d01e80f4078cae6d01edb6d01eda03db407b680f6dceb5479f08e2710824620080e0540f80f40f6da07b40f081f01e81ed03da07b6db40f6d03c340f0d03db782d51e7c23884122ee027302a07c07a07b6d03da07880f40f40f681eda07b6da07b681e1a078681edb9d6a9f3e11c42091770139b97972b207a07ae3640f80f5c4c81e81e81f01f01e81eb85903d03da07a07b80f40f681eb83903d94a103d03d03e03d3af207a07a54e40f40f681e32b903da07b5bfcd03dc07b40f681ed6e3340f6b6d8207b234207b5b5cd03db9d6a8f3e11c4209187031cb87971710ad86db6c070e73ad51e7c23884122f0013f727407ae4680f80f6e03dc07b80f101f01f01ee03db815b80f6db80f6e03c380f0e03db872d51e7c23884122ee02d171f30db01c5a1cb53e11c42091670071b8f83604396a8f3991c42091670068
def o79 := o5 W D9 8 0x158162b01f02aeb680f80f4ac07c07c07c07c07c07aeae80f80fc2c07c07c07c07c07c07c07c07c07871e80f80f80f80f80f6d02ae9e6db6db6dcec35aa3cf8471093b810b702aba9a182c6d74b36dc09cec35a9f08e21267009bba9858db6db7cb9d86b5479f0424ce00efc6db6e04f961ad4f821256005981574b407b80f701edc07b80f701ee03db815b61b80f6db701e1c07b6e75aa3cf847108005dc04bb6c070273ad4f8471080059c01720540f80f40f40f40f40f40f40f40f081e81f1540f80f40f80f40f40f40f40f40f40f40f196cdb6db6d9055cdcdb9d6a9f3e11c4e2127701b6cf150ce19d278670cf13c338670ce19c3386749e19d07a4741f850ce19d07a6460ce83d23a4788f13c3386749e91d27a0f48e32d9b6db6db6dceb54f9f08e212760208
def G75 := o5 W D9 8 0x20a83d07a0f41e107a0f9541f03d07c0f41e83d07a0f41e0399b6db6c855c0cdbc56a7c2389c424cc02833c13c13c13c13c13caa09e09e09ebbb813c13c13c13c13c13c13c83c83c83c83c83c13c13c13c13c9a09e09e09e09e41edb6db6db6dbc1ceb5479f08e2127701f99e13c2784f09e13c8790f21e13c2784f21edb6db6db702782d4f847109330078c0a81f01e81e81e81e81e81e81e81e203d03d03d03d2a81e81f01e81e81e81e81e81e81e32f9b6db6db20ab9d9b782d51e7c2389c424ee036d3e2b11c27aed688f11e27c4709e13e23c4788f13e23a0f41f21f0b11e43c4789e83d0784f90ebb3a23c4f88f11e27c4790f21c65f36db6db6dbc16a8f3e11c424ec04193c2784f09e43c8790f09e13c2784f21edb6db6db707782d4f8471093300734f09f21c27c8790f21e43c876db6db6db782d51e7c2386c998031624487887487681e90f10e90e90e90e55487887487690e90e90edb6db6db6db9d6a8f3e11c4c212770142
def f59 := o5 W D9 8 0x20540f80f40f40f40f40f40f40f081e81f1540f80f40f80f40f40f40f40f40f024cdb6db6d9055c2cdb9d6ab23e11c4e21277019283d797107907907907af265e3c41e41e41e41ed757107907907907a77620f20f20f023cdb6db6db6dbe5ceb5479f04e212770190bc5808b36db6e1cf95aa3cf82710933803ec3d78b10f60ec1d83aea660ec1d3b730760e0439b6db6db6e04f95a9f04e212660103bc5808336db6df2e76fad4f82710933803eff36db7167cad4f8271092b002e41f02907907907c07907907907907e1483e03e03c83c83d8a41e41e41f01e41e41e41e41e03d9b6db6db6db73b496a8f3e09c424ee034d02a07a07a07a07840f40f5dfd01e81e81f6440f40f92a07c07a07a07a07a64640f80f40f40f40f40f40f40f01dcdb6db6d9055c1cdb9d6a7c238a04e2127701f5
def s36 := o5 W D9 8 0xbdd800ab6db5c8ce1cb5479cc8e27109338044d5b6d71f38b2d4e647138849580196f6602acdb6db89c396a8f3e09c424ce00fb4e6db6e2d135a9f04e21256005dbd197ab107907907907907907af2620f20f20f041e41e5520f20f20f5ddc41ebad883c83d3bf10790790790790781466db6db6c42ae366e04e75a9f08e271093b8102c52280a8703804f9b6dae2e70e812d4f8471388499c02a6f4681603e03d78f407c07c07c07c078056058ac07c07c07a5603e03e03e03e03e03e03e03e03e03c09b36db6db681571336e76fad4f847138849dc0762f1601c0a812e6db6b879c59ceb53e11c4e21267009e
def A48 := o5 W D9 8 0x6785419c19d13c19c19e13c19c19d13c19d13d13d7db033a27833c27c27afae06744f06744f44f5f4c0ce0ce0ce0ce0ce89e0ce81e81e81f82833833833a27a0792a4a844744784784f06706744f06740f40f19ccdb6db6db6db9d6a8f449f08e212870317ce53c338678a8670cf13c338670ce19ca78670ce19c87c94338670ce53e43c470ce43ca394f0ce19ca786788e51e4394719bcdb6db6db6b547a18f8471093b00fce729e19c33c543386789e19c338670ce53c338670ce43ca38670ce53e43e143386721e51ca386729e19e23c4f0cf21ca38cd66db6db6db73a3d087c238849d807e73c543386749e19c33c4f0ce19c338670ce19d2786750e91e43e14338670ce93c33a0f48e91e23c4f0ce19d2786750e91c66736db6db6db9d6a823e11c424ec03f37cb2f8e40f40f5ebc81f01ebd3903d03d03e03e03d03d79f207a07af3640f40f5e1d01e81e4aa07af0640f254a5081ebbd97732ede40f5d8d01ebaf903c9540f2557472e8640f25503d03e03d3c3207a07a55640f40f440c81e331903d1540f198c06180bb36db6db6b9f973336e75aa3cf84713884a1c0edef465eac4290abcb802a4a02a8a0380e016e6db6d72f38739d6a8f3e11c4e212780106be1a03d7bf407c07af6e80f80f80f80f80f80f00ac0b1580f80f80f80f4ac07c07a5603e03e03e03e03e03e03e03e03c0b336db6db681572b370e5aa3cf847138849dc085af765ecc038150e015e6db6b939c5a1cb53e11c4e2126700b6
def C76 := o5 W D9 8 0x35fecdb5a9d08e43109228029da91c8621010a2801c717f307023067f36db6df2e7622d4f84710933804c7070260cf66db6e22f95a9f08e21256007bb02fd66db6db9d88b53e11c6e212670078e06db6dcece5a9f08e21256005ccf150ce19d278670cf13c338670ce19c33a0f48e83f0a19c33a0f4c8c19d079d123a4788f13c33a0f48e33b9b6db6db6dceb5419f08e2127601c49f1548e91d23a4788e91d27a4788f13d23a4749e91d83a47a0f8588e91d07b0748e0a5923a4788f13d23b0748e5639b6db6db6dceb53e12c8e2127601dc
def C77 := o5 W D9 8 0x33b0368ab0260ce19e2a19c338670cf13c338670cf13d7f72fde90f850cf13e43e1433c4f0cf03c27c4788f13c33c4789e19e27c8788e34b9b6db6db6dcec45a9f08e212760226ce19c338670ce19c33b02e5fcc1c8606709e13c2784f0ce3499b6db6db6e22e75a9f08e212660130e36db6e75a9f08e431092b002ce719d80f0ce33c9ec03980350f8a33c9e33c1e27c8f23c9e33c9f43c8e3479b6db6db88ad4f8471093280a6675ffd183389e278ce278d166db0e30166db88ad4e8471092a80645fed286391e4798e343998e0c77115a91c420215500a3a84c1a0cdb6dc4e22b53e11c424ac00e77ff01c6db6e22b53e11c8621256006d
def T95 := o5 W D9 8 0x43c38bf988790f21e61cc3821e43cc398730e5a61d3d318730e34f9b6db6db6df2f15a9f08e21266013fc1b943b0760e107b06650ea1d43a79e60ea1d43a876db6db6db78ad4f8471d884998043a600db6dc456a7c238ec424ac00c3c118db6dbc59cb53e11c424ac00c90f21f2421e43c8790f90f21c10f21f21e43c8760ad21e43c8790e34d9b6db6db6de2d25a9f08e2126601499461e8751e4761d476db6db6de2b53e11c304aa01371e47a4f8a93a4e93a4e47a4e9391f23c8f23b04691f0f49db6db6db78b496a7c10932808b47ca11f23b6db6db6f1692d4f818255007b
def b77 := o5 W D9 8 0x38db6dc396a7c238ec424ac00b31e23c4792724e49c9392724e23c4788f11e43db6db6db6de2e7692d4f82126600fda7928a714e29c538a760ea1e83e14538a741e29e478a751e29d478a751ea1d43c8791e29d83a871aaca1d478a751edb6db6db6f15a9f08e281093b00ece13cc0994f53d4f93e4f60fcc1d982f304e93d4f5dfca7a9f27a7ae53d10715961a9cdb6db6dbc56a7c238849d405a73867019c33867612c19c3386722b0865fccc1ba1819c2784f09e13c278671a8cdb6db6db71178ad4f8471093300b3e719d2749c6713c4f13d0f6db0e308e6db78ad4e8471092a806063a8ea398e4791e8798ede2b523884042aa0115c6db6de2b53e11c86212560059
def Z72 := o5 W D9 8 0x582181c5facdb6db73b296a7c238a0424ce011507907c8841e41e41e41f20f20e083c83c83c83d82f483907c83c83c83b0ee9079079079071add20edb6db6db6db9da4b53e11c502127701b592307a0ea1d43b05690ea1d43c8760ea1d43b6db6db6db9d6a7c238a0304cc01ef0f21e89f0a89d13a2744e43d13a2744ec2db0ac13913a27c1e89d13e0f44e43e43c8790ec37a43e0f44f21f07a276db6db6db73b496a7c140849d8075e1f2421e43d823487c0e43e43c876db6db6db73b496a7c1406099803533b0360ce19d86706729e19ca78670ce53c3394f0ce19cc3947618c61d83f1472a90f616c19c3390f28e53ca394729e51ca784f4f8c19cc39471accdb6db6db6f173ad4f8471093b011fe70cf2a19c338670ce19c338672287185f4303384f09e13c278671abcdb6db6db70e78ad4f8471093300a4617ca1d83b07083d43a87555faca1d3df30750ea1db6db6db6dceb53e11c7621266010b
def Q37 := o5 W D9 8 0x250c039283639b6db713872d4f8471408499c0242c1631266db6dc396a7c238fc5021267007ece19c338670cec4998070721819c2784f09e13c338d866db6db6db88c396a7c23884998046b8db6dc396a7c2390c424ac00b307858c45883c83c83cc1cc1c107907983983b07e5fdc41e60e60e60e553074fcc60e60e35f8c1db6db6db6db7cb9d6a7c238a0424ee035960b02fe64a0d766db6dc39f2b53e11c50212670099c41941d81d81c207b0fe50750750750750752afde507507507618ca0e9f7981d41d41d41d41db6db6db6db73ad4f8471b8a0424ee0347630be6db6dc396a7c238dc50212670075
def W34 := o5 W D9 8 0x33c2a0ce0ce89e0ce89e0ce89e0cf09e0ce89e0ce0cf09e0ce0ce0ce0ce0ce0ce89e0ce89e0ce89e0ce90e90f10f82833a43b254033a07d0a88e88f08f09e0ce0ce89e88e89e89ec5d819d13d11d21d21c6df36db6db6db6e75aa991e7c23884a1c0c233c543386749e19c33c4f0ce19c338670ce19d2786750e91e43e143386748e550ce83d23a4788f13c3386749e91d43a47006cdb6db6db6e75aa3cf8470a93b00fbd3c4a14e14e91e14e91e14f11e14e91e14e14e14e14e14e91e14e91ea0e90f20f82853a83b294053a07853a47a47b1660a748f0a788f0a748f0a748f0a748f48748788788f0a748748f0a748f5074871b6c90e91e14e91edb6db6db6db9d6a8f3e11c5021287032fcf150ce19d2786749e19e2786749e19c338670ce19d2786749ea1d23c87c286750e550ce93c33a0f48e91e23c4f0ce91d2786749ea1d238dae6db6db6db78ad51e7c238849d808bb156628ca3d47a8f91f23d88f310e61ecc39a47a8f5e0ca3d86b30ae614ca3e47b03e51ea3d7e728f51ea3e47a7ee51e8858acf0da651ebf1947b6db6db6db9d6a7c238a04250c046b85380a70a70a70a70a72158a73116620d06053853853b0360a70a70a7619c14e14e14e11e11e11e11e11e14e367823db6db6db6db8739d6a7c238a0424ee03e160b181736db6dceb53e11c7e2810933803f538a714e29e47b13e626d41f0a29e478a781e29d8974958130a714f23c538a791e29c47c8790f23c53c8fa0f21c6cb48791e29db6db6db6e1cb53e11c502127601ff
def x30 := o5 W D9 8 0x1c03719b6db843e56a7c2388495801af8db6db73ad5427c238dc424ce00cb9e1a19c33b1a60ce19e178670ce19c3386785e19e1786744e89e13c2f0ce19e178670ce89e17b196630d21f0a19c3386785e19e07c8784e1559b6db6db6dceb5479f09e472760231ce19c338670ce19d13927633cc63a181539b6db6db6e04e75a9f09e4726600f0e36db6e75a9f09e471d92b002cf18c713005466db6dbe5ceb5479f09e47267008fe00a7cdb6dc09f2b53e13c8e4ac00d7c6db6db9d6a8f3e13c8e372670065
def U41 := o5 W D9 8 0x33c543386763ec19c33c4f0ce19c338670cf13c33c4f0cec7998ef487c28670ce19e2786781e91d23c4789e19c33c4f0cf21e238df66db6db6db7aad51e7c238849d8084338670ce19c33b1ee637d0c0ce91c6f736db6db6dc21eab53e11c424cc01cbc6db6deab53e11c86212560059e31be04c1bccdb6db7cbd56a8f3e11c424ce011fc6db6dbd56a8f3e11c7e212670065cf150ce19d8e70670cf13c338670ce19c33c4f0cf13c33b1c6636d21f0a19c3386789e19e07a4748f11e278670cf13c33c8788e3779b6db6db6dceb5509f08e212760210ce19c338670cec0b98df43033a471bacdb6db6db70873ad4f847109330072f18df0260dce6db6dbe5ceb5509f08e21267008f
def l70 := o5 W D9 8 0x3236002c0b190331b6641c0e31866db6db73ad51e7c238dc602127800dab036db6e1c8f3e11c6e30109338034cf04f90704f04f90708f9079079079079076db6db6db6dced2479f08e301093b808067067067067067067639c0ce0ce0cec87819c19c19c19c19c19c19c19ca4641cc7999034180ce48e48e48e48e09e0ce3819b6db6db6db7ab9d6a8f3e11c424ee03fd9c338670ce19c33867642c648606748e37f9b6db6db6e04f55a9f08e2126600f5e36db6f55a9f08e3b1092b002cf038db6db73ad51e7c238fc424ce00ddc6db6dbd56a8f3e11c6e212670065
def J97 := o5 W D9 8 0x584a071736db716899f08e301092b003a58db6db8723cf8471f8c0424ce00cd4e14e14ec99829c29c29d92f324683015014e14ec73829c29c29d90f053853853853a438e26487487634c14edb6db6db6dc09ceb53e11c602127701d5a714e29c2ac958538a714e29c70f48714edb6db6db70e811f08e30109330076e4ac00b058c859817319e6db6db9d6a7c238ec602126700b3b1b6db871f08e3b18084958016ab22058c918063ccc719141c2cc659b6db6df2e75aa3cf847180849e00382c0a80c6f8707318e6db6dc09f2b53e11c602126700a2
def i39 := o5 W D9 8 0x10f8a10f88f11f03c4788edb6db6db6ed692d51e7c0c133005d43e2843e23c47c0e43e23b6db6db6db9da4b54d9f0304cc01754eca9a25653c14e14ec9b829c29e23c29c29c29c29c29e23c29e23c29d927323e907c1591700a70a788f0a780f0a7644d12b1fe0a788f0a788f88f63ac14f11e14f11e14f11e11f10f10f11e14e14f11e14f20f10e395a21e23e23d8d7053c47b6db6db6db6e75aa3cf84718084a1c0dde9c29c29d93305385385385385382aa232360a70a7614e029c29c23c23c29c727047853b6db6db6db70e73a3cf847180849dc06429d94b0a714e29c53c8f14eca1993b0a714f23c53c0f14f23c538a714f23c47c8714f23c53d0790e391a43c8f14f23db6db6db6e1c8f3e11c602127601dea714e29d947327e14e29c71f28714edb6db6db716871f08e3010933006ed8db6dc38f847218c0424ac00b56327e1284a0e366db6dc4e1c8f3e11c60212670099
def q32 := o5 W D9 8 0x256db6e1d02692d4f818256005a87c508790f65dd11f0390f88f11db6db6db6dced25aa2cf81826600d48f9423e476db6db6e02d25a9f0304aa00f796f32d688f14a0f11e2911e23c476db6db6db73b7da4b53e060998035f2ce6db6e2ce7692d4f8182560062cb39b6db89b9dbeb53e060958018b6db8b44d6a7c0c1228023c3f0843c87e0721f81db6db6db6dced25aac8f81826600af
def R50 := o5 W D9 8 0x43d99b10f665ccc9a2390f661d11e23c4765ed11d97344721e43c8790fc0f11f03b2c688e43d95f44788e14da23c47656d11db6db6db6dced25aa3cf81827601f7cc788790f21ecc1996b10f21e43c87852e21edb6db6db71373ad51e7c0c133007cc5663c196f32fe6db6dc39ced25aa3cf8182670097cc7998b44788f11f03c5223c4788edb6db6db70e692d51e7c0c133006ce59cdb6dc4e1cb5479f0304ac00c596736db716873496a7c0c12b00314788f11ecc1996f32fe11e23c4788f0a4cdb6db6db70273b496a7c0c133007647b2ce23c8f23c28f36db6db713812d4f818255009b
def n44 := o5 W D9 8 0x83e0520f20f20f80f20f20f20f101e41e41e41f8520f80f80f20f20f62907907907c07907907907907b3766db6db6c42b36e6dced25aa3cf86c1093b80f0c3e2843e23c47c0e43e23c476db6db6db73b496a8f3e060998031781483d907c07907907b101e41ec83e03c83db20f6c83c36d907b641e1907b6e7692d51e7c108105dc05121e43d13e1513a2766bc89d1390f66ac89f07a2744e89d1390f44e89c87e0721f81d963607c1e89db6db6db6dced25aac8f82127601a28f11e49c9392711ec1db6db6db6e1ae7692d4f82126600b087c148790fc581e43c8790f21f03c8790f6db6db6db73b496aad3e08499803ba1e21ee1410f84784784762c23c23887887887887c23b108f08edb6db6db6db9daed25aa3cf821277014283e2420f887887c0720f8878876221e21e21e21d2df443907907e1621e21e21e21e21d8b10edb6db6db6db9da4b5479f0421827701a0
def d95 := o5 W D9 8 0x676cce989392724e49c9392765bcc1c93b6db6db6dc59ced25a9f0424cc01d531b6db73b499cb53e084958016e633a60254632d66db6dc4dcedf692d4f821267009a9809596736db71689b496a7c1092b003acc6db6db9dbed263ad4f821267006789c43c43c89c89c89c89c89d9af113913913913b227044e21ec0e44edb6db6db6dbfdced25aa3cf821277015483d09d09d09d9c3213a13b427041e84e41e41e84e84e84e84ec542720f20f40f42720f20f6db6db6db6dced25aa3cf86f1093b80ccc3d13a2721e43d13a2721e91db6db6db6e04d25a9f0de2126600c7
def S36 := o5 W D9 8 0x11e8791e4791e8791edb6d8959fb3702692d4ea2125500ad8f43c8f23d0f23c8f813496a21008aa803ec9c938959f312724e49c9392724ecbfa839276db6db6db87409a4b53e08499803e6636db70e693256a7c1092b002dc3c87a27c2a2744ecf5b0acf3913a27c1e89d13a2744e43d13a2744f83d1390f88f11e23b2f688f83d13c47c1e89db6db6db6dced25aa2cf82127601d78f11e23c9392724e49c9392711e23c4788f21edb6db6db70173b496a7c10933007ec791e93e2a4e93a4e9391e93a4e47c8f23c8ecbba47c3d276db6db6e02d25a9f0424ca022d27677c49d9d7339e24e49e87927a292724e49c93d0f24e49e0792724f43c87c4724f43c93c4788ecb9a23d0f24f43db6db6db6dcedf692d4f82127601dd
def n69 := o5 W D9 8 0x1319d311518cc79b6db713873496a8f3e08499c025e636db6e1cd2652d51e7c109338033e84cce989392724e49c93b31660e49db6db6db6e2d0e692d4f82126600df98db6dc39a4ce5a9f0424ac00b713887887913913913913913822722722722722722722722722722760710f6072272276db6db6db6e04e7692d51e7c1093b80c549c47b40e11ed01847927677c49c93b3ee24e49d9af12724e49d9c312711e49c939274b9cc1c4788f11e23d987307500c49db6db6db6e04e7692d4f82127601f38f11e04788fc567ccced84788f11e23c47a7fe6db6db6db73b4992b53e08499803fa3c47e288f11e19d308f11ecff84788f11e23c4788f660c9fd9b6db6db6e2702692d4f821266012e
def I50 := o5 W D9 8 0x21e83c8790f67fc43d0790f21e43c87a0f21e43c87b6db6d88ad1d9b73b496a8f3a88499804821e83c8790f67ec43d0790f21e83c8790f21ec87873b496a8f10804598039310f0d139a2b087887887887887b46610f673c21e21e21e21ec43c43c43d407087b6db6db6db6e76931d6a8f3e0849dc05f24e23c4792724e49c9392711f41db6db6db6dcee3692d4f82126600d28ad159a1f344e644e089c89d9df113913913b3ee22722722722722722722722722720f20f20f20f665c41e44e44edb6db6db6dc39ced25aa3cf82127701e48c2636db6dced2652d51e7c109338038cc6db6dc39a4c75aa3cf8212670067d0f9a1b227685c89d13a27c1e89f07a2744e89d13c0f44e89f07a27c1e89d07c4788f11d993447c1e89f07a27c1e89db6db6db6e1cd25aa3cf82127601e0
def L95 := o5 W D9 8 0x1a5336db70e7cad51e7c0c12b003163b4a623d8731cc731c04736db6db7027cad4f81825500afd299b6db7cb9dbeb53e060958018b6db8b3e56a7c0c1228023c5123c4748ea1e43a4788e91d43a476db6db6db76ad51e7c2386099803762891e23a4750f21d23a4788ea1d23b6db6db6db9d6a9b3e11c304cc01bba43346e68bcd11b07b41e682d83f07e0f67bd83d9e360f672cce3b07b37ec1f83f07b366c1eb55b07b34e668cccfb07a81ec1f83d2eb60f6db6db6db73b496a8f3e084a18088f10f0d0f843c43c43d8a21e21ed01843d9d7087887887b47e10f10f10f10f10f10f62887887887b336502c21edb6db6db6dc4dced25aa3cf82127701d6
def p48 := o5 W D9 8 0x69ed11e23c47663d21e23c478a44788f11e43c476db6db6db872d51e7c2386099804172ce6db6e2d0e5a9f08e182560062d359a7314728e51cc3987696c43ca3947013c61ca3b6db6db6dc09ceb53e11c304cc021f2b6db70e812d4f8470c12b002d69ad1488f11da5744790f1488f11e43c476db6db6db73b7d6a7c2386099803b74a66db6e2ce75a9f08e1825600628a24788e83d07a0f48f11d07a476db6db6db73ad5647c23860998034a1ed2f8a394728ed2d9a57507a0e51ca3947012c51db6db6db6df2e75aa3cf818266010e
def Y54 := o5 W D9 8 0x4c6db6db9dbed25a9f06e21267006787a2744e43d13a2744e43f03a276db6db6db73b496aa43e084998034a0f20f89083e21e21e21da93443907907907907907c43c43888788788761bc41e41e41f10f10f10f10f10e03d9b6db6db6db73b496a8f3e11c304ee03b31448e91da8f44748ea1e43a8748e91e23a4750e91db6db6db6dceb5459f08e18266010d9461e8751e4761d476db6db6e02b53e11c304aa013712243c43a43a83c83a43a43a43c43a43a43a43a5de4875076121d21d21d2a90f10e90e90e90e55487507507a2a43b6db6db6db6e75aa3cf847108609dc079f50669fc91d23b4ee48f11da6f24748e91e23c4748ed33923a87698c91e43b37688ea1d23b0ee41e83d23b49e48f11c05324748ed25923a874dec91c01b36db6db6db9d6a8f3e11c304ec04a3a6b34e622b4be6db6dc39ceb5479f08e182670095
def T84 := o5 W D9 8 0x10f8290f21e43f160790f21e43e0790f21edb6db6db6e7692d4f82f10933007743c43c43e8ac43c08788a4606adc21e21e21ec510f10f6acc21ed57843c43c43c43c43c43c43c43d8a21e21e21ed31941f087b6db6db6db6f973b496a8f3e0849dc082630430355626231a5f36db6e1cf9692d51e7c109338053c788fc511e23c08f11ed558479504788f11e23c4788f11ed2d941b36db6db6dc09f2d25a9f0424cc027d31aab43004634ae6db6dbe5cedf692d4f821267009d981a5336db7167cb496a7c1092b0036e41e1aa3107907b53e20f20f68ac41e41e41ed4d883c83c83d907a82e20f20f20f6db6db6db6dced25aa3cf8371093b80be4c6db6dc39a4b5479f06e212670067
def t30 := o5 W D9 8 0x2fd66b5c256aac1a6b0e6e6db6dc59ced25a9f08e2126700b6e35ae0a8160e666db6dc4dcedf5a9f08e212670098e0a8029cdb6dc5a26b53e11c424ac00e7c10c6db6db9dbec75a9f08e21267007181503e03d03e03d03d03d03e2a81f01f01e81e81e5540f40f40f80f40f40f40f40f081e81f8540f80f40f40f40f40f0e3c81e81edb6db6415acb36db9d6a8f3e1b08e21277022881503e03d03e03d03da07c07b40f681e203d03da07b681edb6d03db40f0da078681edb9d6a8f3e11c4204177016083c83e0520f20f20f20f6b0d01e41e41e41e41f01f01e083c83c83dabf107907907907907b4ce80f20f20f20f1cbcdb6db6db6db9da4b5591f08e2127701e882a0f41f2b03d07a0f41f03d07a0f41f03d07a0f41e83db6db6db6dceb5569f08e21266011c
def z11 := o5 W D9 8 0x381b6db873256a7c2388495801721e43c35ee21e43c87e2b3b621e43c87a84621edb6db6db6e7692d4f83b10933007fcc6db6e1cd25a9f07621256005b83c83e2420f20f6bbd10e41e41e41e41e41f10f10e221e21e21d8a41e41f10f10f10ed49a21e21e21e21e21c74336db6db6db6e7692d5167c238849dc078a1e43e4843c8790f21f21e43821e43e43c8790ed47a43c8790f21c73f36db6db6dc05a4b53e11c424cc02939e2a19c33a4f49ed7383386789e19c338670ce19c33a4f0cea1d23c87c286750f450ce93c33a0f48e91e23c4f0ce91d2786750e91c76b36db6db6db9d6a8b3e11c424ec04399e546719c6719c6761d47a1f146719d0f51d4791e4f19d8751c76736db6db7015a9f08e212650131d6f9adb35a68878878874ac4901f01f01f10ed579a9f443c43c43b1621e21c407c07c43c43c43c43b4de8878878878878871cecdb6db6db6db9dbed25a9f08e212770210
def p44 := o5 W D9 8 0x131b6db873496a7c21884958016e636db6e1cd25aa3cf83f109338033c3c43c43db13087887b61e10f6b7cd81843c43c43c43c43c43c43dafb087887b56610f13015021e21e21e21e21e21ed3b942f0878878878e9e6db6db6db6e04e7692d4f8471093b811e51ca3aab5fe5fac51ca398730e0c394721e51d42b18728edb6db6db6e764ad4f84710933009043c87aab5ae21e43db0b10f21e43c10f0a90f21e43d42710f21e3a59b6db6db6e27025a9f08e2126601439e27a1e8789e2789e27a1edb6156c1cdb7025a9d48e2125500c08f43d0f23c8f23d0f23c8f812d48e21008aa8048c56bfc256bdc1a730e8e6db6dc3a04d25a9f08e2126700af
def H45 := o5 W D9 8 0x42b6766cbcd9b835be6c0c0e08a22b56e6a8c04c6a0c3ad9b6db6e1ce7692d51e7c238849e004a781c10c6db6db9d94b5479f08e21267007ae08636db6e1cc75aa3cf847109338038ecbcd959b27443c43c43a5621e03e03e21e03da1f3636887887110f10f10ec580f80f88788788769fd10f10f10f10f10f10e3ab9b6db6db6db873496a8f3e11c424ee0425c6b5c1508c02acdb6db89c396a8f3e11c424ce0131c10c6db6dc3994b5479f08e212670071d919ad7363e674c1a7b0ea66db6dc5a1cd25a9f08e2126700bce06db6e1cce5a9f08e21256005c
def X51 := o5 W D9 8 0xce19c338670ce19c2b0c0cec2fa238670ce3bb9b6db6db6e1cb5521f08e212660100ce19c338670ce15605d0c0cf11c77336db6db6db9dc8b53e11c424cc01bf3d4384f09e13d07a8750e13d43a876db6db6db7cad5487c23884998036e0f6d3c41eda19b3f366688720f6c5d10f10e4ac43b5e6255aeb443b5c688720f20f20f25483dacf407c43907b58e88720f6aec41ed53a21d85645c221d8588761587b30e620f61483d787107c43c43a2368876a5cd459a87443a8768878874bdd10f10e887a21c76f15a61d8cdb6db6db6db9da4b5479f08e2128703dad97883c83c83caa41e41ed879adb107907907b69620f20f641e083c1520f20f20f20f20f26907a86e20f20f20f1d7cdb6db6db6dc4dceb5479f08e2127701ec9e13c27b61609e13c27a0f41e13c2784f09e13c2784f41edb6d82ada39b6dceb5479d48e2126601348f11e23db0708f41e83c4788f11e23c47a0f11e23d88f0e75aa3c8e21008b3007cecdcd9d891c91c91c91caa48ed69891c91c91c91d9438287287a2923907923923923a866247648edb6db6db6db9d8eb5479f08e2127701af
def o29 := o5 W D9 8 0xe07036db6d94b5479f0de47109338038f0381b6db6e76523cf8682388499c01c781c10c6db6db9d94b5591f08e21267007adb7921db6b243a43b507081e90edb3921d21d21d533243b4874874876db6db6db6dceb5521f08e371093b80aaedb6dc396aa43e11c6e21267005fdb6db73b916a7c238dc424ce00bfc0e08636db6dceca5aa90f84710933803d676d7c19c33a4f0ce19db5b0670ce19d278670ce19d2786750edab923a0f6a6c19c33a47618c19d07a4748f11d52f0670ce93d23a8748e3bd9b6db6db6dceb5521f08e21276022b
def M31 := o5 W D9 8 0x1c6db6db9dccb53e11c6e2126700658f50708f08f08f40f50708f5075076d5c11ea0e11ea0ea0ea0edb6db6db6dbe56a8f3e11c6e212770140dc99b6b0215b6ce6db6db73b296a8f3e11c6e2127800a8e36db6e1cb5479f08e37109338032f1b2b454946cacdb8b370e071b5b038dc19b7f0388a36f66ddcc150d15924c2b20e68ac0e30fe4509454dc4a25f663bf9b6db6db6db73b296a8f3e11c424ee03edc0e08636db6e04e7652d4f84710933803d70431b6db6e7723296a7c2388499c01c781c10c6db6db9dbeca5a9f08e21267007a
def m84 := o5 W D9 8 0x6eed10eddba21e03e21dd0386dfd10f10e958876221e21d2aaa1a21dc43c43b6db6db6db6b5479f0de471b8849dc05b78038db6db6fad4f86f238dc424ce00e3c0e36db6db2b5479f08e37109338037491b9f000e1280e36db6db9db4b5479f08e371093c0054448dd5820a520215b7b03842838a9f8856db6db73ad51e7c3411c6e2127800efe36db6dcedf3e1a08e37109338032ee8c90e90edcf921da07840f40f6ddc90e90e90e5548748748754ecd21d21d21db6db6db6db73ad5647c238dc424ee02edc6db6dc396ab23e11c6e212670065
def S10 := o5 W D9 8 0x36db6e2d0e5a9f08e3710933802fef2cdeb8a1ca1ca1d983820f6e2c50e50e50e50eaa79943943943b6db6db6db70273ad4f8471b8849dc05276db6e1d025a9f08e3710933802ff01c0701c6db6db73b7d6a8f3e11c6e21278008fde59bc737766e7cdd5984a1bc3353e071b6b36b6071b830380e22897f954731e0c2a228db6db6db6db9dbeb53e11c6e212770190db6db8b39d6a7c238dc424ce00bfc0db6db8737d6a7c238dc424ce00d16302e6db6db9d6a7c238dc68212670075
def t43 := o5 W D9 8 0xe37f600419b6db6f973b7d6a7c2386c99c021b8007f36db7167cad4f8470d92b0035cc0e131bf300a8cdb6db7cb9d7eb5479f08e4ce013530053e6db6e04f95fad4f847256006dcf150ce19d278670cf13c338670ce19c3386749e19d43a4790f850ce19c33a4f0ce83d23a4f48f11e278670ce93c33a8748e00d9b6db6db6dceb5479f08e1b2760204df39be3243a43b7b64876f4cde7921d21d21dbbf37666ebc90edd3921d41db736081ed53991f283a43b10e40f40f6e5cdc7921c95487255b7336c648725521c954875d8c90e90eb3b9557243a43a60e487507690e3c5921c95487156cdb6db6db6db9d6a8f3e11c6e212870358dbcb37ae6d838db6db70e73ad51e7c238dc424f0013fbdf378e415246e8cc250d51991b31066cac0e300e36de6d7c0e0388a2aa649130331e1c8a228db6db6db6dc396a8f3e11c6e2127701a5
def O16 := o5 W D9 8 0x4a01e3cdb6dc69f2b53e11c424ac00ddb6db7cb9d6a7c1b084958014e8ee098a394721ee078a394728eaad887b6db6db6dbe5ceb53e0bc424cc01d3b6db873e56a7c17884958014f6db6f973b196a7c1092b0029c1e0e380e2872872872a943943b8066ffc41e41e41e41eca1c107943907943b7ee287287287023cdb6db6db6dbe5ceb5479f08e1b27701afe071bfb07001166db6dc39f2b5479f08e1b2670098c3987556fec43c8790f30e61c10f21e61dbf318730e0439b6db6db6e04f95a9f08e1b2660120
def g95 := o5 W D9 8 0xe386e0a8229140955670947ab36db6e04f95a9f0d047109338062f1c370540707a736db6df2e76f9f0d04710933804c70540f466db6e2cf93e1a08e21256007383c1c70bc41e41e41ee15883c83dc27384620f20f20f641e083c83c83dc1710790790790793483d5631079078f3e6db6db6db6df2e75aac8f8471093b80f2f038e0f82a1c1323079b36db6e1cf95aac8f8471093380584f09e13e542784f09e83d07a0f09e13c2784f41edb6db6db6e75aac0f84710933008243c87cab83e21e43c8790f043c8790f557c43c878f2e6db6db6db86be56a7c238849980456ae0f83836160f266db6dbe5cee65a9f08e21267009e
def y59 := o5 W D9 8 0x228e0f801f0cdb6db7fbe5beb53e11c424ce011bc055c57038e299c2300e2784c1efcdb6db6f973b696a8f3e11c424f001c114707c07bb36db6e2af95aa3cf84710933804571c1f0540712c3db9b6db7027cb696a7c2388499c02878961636db6df2e75aa3cf83310933803bf1b6db813e56a7c1988495801678e2181c70fce1d8150428384288a04543156b08a3d99b6db6df2e75aa3cf868238849e004738e1b838150e0460f5e6db6dc39f28f3e1a08e2126700aa
def L44 := o5 W D9 8 0x1c003f9b6db8b3e56a7c2388495801af8ee4a10666db6dbe5ceb53e11c68212670086b07d336db6f97bad4f8471092b0034cf04f04f71bc09e09e09e013c13c13c13e2a09e09e09e09e09e5504f40f40f04f40f40f40f04f04f04f04f04f04f26a07b6db6d81571acdb6e75aa3cf871238849dc0836784f09e13c2784f41e83d07a0f09e13c27a0f6db6c15719cdb7025a9f0e247109330087c7847847b8ce08f08f08f011e11e81ec23d03c23c23c23d03db08f0db611ed84786d847b6e75aa3cf8471080c5dc05b63c4788f41ed0788f11e83d88f0d88f0c47c096a7c23884062cc019b07907c55c57107907907b84e20f717c41e41e083c83c83c107907907907aade20f20f20f1f1cdb6db6db6dbfdf2b5479f08e2127701a5
def Y98 := o5 W D9 8 0x38e3f801facdb6db813e5beb53e11c424ce0113c725c0e255c93391e722cd6d81c720c0e02ae2f9c23387660a871ecd57978f20adff85446ad5e4c4cabb883b15b61f9cdb6db6db6dbe5cedf5a9f08e2127701f5e3b80b07e336db6df2e76dad4f847109338044f2880583ef9b6db7167cb9d6a7c2388499c0227800fb66db6dc59f2df5a9f08e21267007ae38ee956b5ce0f9c87055c373102a1aab2f164c3cdfd9573106e2b5c3eb9b6db6db6e2cf95a9f08e212660154e01f3cdb6dc59f2b53c91c424ac00d7c71fc1c0e0460f966db6dc39f2df5a9f08e2126700a1
def D22 := o5 W D9 8 0x33ca8ce338ce338cec3a8f43e28ce33a1ea3a8f23c9e33b0ea380e66db6db6de2b53e11c424ca0263c0e016311883fd9b6db716813e56a7c2388499c026f815637c0a83472cc3fb9b6db7027cad5687c2388499c02c2c014f9b6db813e57ab53e11c95801b30f8421f81cc3987c0e61db6db6db6e04f95a9f0762126600ba8f11e83c4788f60e23d83b076db6db6db7cad4f8471d884998031b80e39460701c727c00983f99b6db6df2e76fad51e7c238849e00333800fde6db6dc59f2b5479f08e21267007a
def F75 := o5 W D9 8 0x7038bf9823081336db6e1cf95aa34f84710933804c717f307023080f36db6df2e76f2d4f84710933804c678a8670ce93d27b97e0ce19e278670ce19c338670ce93c33a8748f21f0a19d4386749e19d07a4748f11e2786748e93c33a8748e4219b6db6db6dceb5469f08e212760213c38c38c3955c93087838e67861c43c43c43c43c61c61c61dccb3187021e21e30e30e30e30e2d187187564c30e30e4059b6db6db6db813e5ceb53e11c424ee03e7c7f114381c0e0c243080736db6e1d027cad4f84710933805b51e2861d0794728e91db6db6db6df2e75a9f0762126600afa1ca1d2ae51883ca1ca1ca1c393e28720f20f20f287287287041e50e50e41e50e50eac78a1ca1ca1ca1c80336db6db6db7027cad51e7c238849dc074b0e61caac1f9cbf3976722c61c87b61e72dc43dc2718721e43dc6f38a670fc61cc3b95e72ac087b566648c43c87af2630e98b8c398730ee01967b2b1630e61cc3907e2b7c3ff9b6db6db6e04f95a9f08e212760296
def N47 := o5 W D9 8 0x107b69e73ec8ab9de73ac50e50e4a943b9c6255cd7143b9a6731ce618a1dca7393628720f25483dc73107b8c6287716ce23883dc33143943b6e6c083dabb324e287287623c41e41ebcd8a1d11f143b816255bef143ad662875a0cad38a1ca1d31f14394394390962b9c4179b6db6db6db7cb9d6a8f3e11c4250e079958918f3038e5b9cf7011454431cf310566db6db7cb9d6ab4479f08e2127800f1e31be02c209cdb6db7cb9dbab53e11c424ce011f3058e59805466db6dbe5cebd5aa3cf8472670091850701c0e4981c733cdc184119b6db6e1cf973ad51e7c238849e0034b65e0718f3455b2f2480e255ce73946722c0e39be0712ae419c570380ab88670bcc150d5b924622cbcb967f20ae0391446ab3649131b108e2b8c40f9b6db6db6db873e56a8f3e11c424ee04a3c6b5c1c0e61043081b36db6e2d0e7cad4f84710933805541e0e39be28728760fce6d883c83c83c83d943820f28720f28728728726943ab2e287287287205cdb6db6db6dbe5ceb5469f08e2127701af
def C23 := o5 W D9 8 0x40f746d03e07c0f0ac165607c0f81f03e07c0f81f03e07b6db6db6dc396a7c238bc424cc023db6db89c396a7c17884958014e784f09e13c2784f21e43c8790f09e13c2784f09e43db6db6db6de8e75a9f08e21266011282a0f41e83e07a0f41e83d07c0f41e83d07a0f41e4299b6db6db6de8b53e11c5e2126601189f2b2389e27c8f23a1e87d0f8b23a1e8789f43ba1691e4f91e87a1c85336db6db6f45a9f08e2126501409f43d0f43b6db6db6f45a9f08e1b255007cac16560b03e07b81e81f03e07c0f81f03e07c0f81f03e07b6db6db6db9d8cb53e11c424cc02479e1506706744f06706784f067067067067067067689e019d13c19d13c19e13c19d13d41d11e41f0506706706744f06740f06744f06744f44744784784f06706744f06706744f06744f507447213cdb6db6db6db9d6a8f3e1948e2128702e5
def o52 := o5 W D9 8 0x4a06db6dced15a9f08e21256005fcee9b8338678a8670ce19c3386789ee119b9f06781ee97a07e143386781e51ca3c4789e19e07c47217cdb6db6db6e7732d4f8471093b00d8e70ce19dd33383e86247216cdb6db6db71a73ad4f8471093300624a36db6e75a9f08e461092b002e41607b83681f03c2b059581f03e07c0f81f03e07b6db6db6db9d6a7c238d8424cc020d02a07a07c07c07a07a07a07a07840f40f40f8aa07c07a07a07a07c07a07a07a07a07a0781266db6db6db6dceb5591f08e2f1093b80d1748ce8f907a0f41f03e07a0f705c83d07b57e81e83ce883d07ba2e744ce87907c0f741c83d0795507a0f41f03d5ab20f41e89190790ae41e9541e42b9b6db6db6dceb53e11c5e212760247a8e0982a156db6dc39ceb53e11c5e212670088
def v59 := o5 W D9 8 0x128db6dc396a7c23918424ac00b95755c150e8d9184379b6db713872d5647c2388499c029e505410d66db6e35135a9f08e212560076e071b6db70e5aac8f8471f88499c01bb3ba6e0ce19dd4b0670ce19ca78670ce19c87ba8e21ee138a390f66bc19c3390f28e51d23ab660ce43ca390ce6db6db6db86b9d6a7c238849d8072338670ce19c3386722ba868606788e19c86336db6db6dc3a1ab53e11c424cc01ebd4320f41e83c20f41e83d07caba7e41ead7907a0f41e83db6db6db6dceb53e11c7c212660121946db6e1cb53e11c7c21256005c
def h84 := o5 W D9 8 0x45107c4741f11e23c4790e83e23c476db6db6db73ad51e853e06099803773c2a0ce0ce89e0ce89e0cf09e0cf09e0ce89e0ce89e0cf09e0ce89e0ce0ce0ce0ce0ced13c207a23a07e0a0ce0ce89e81eebb819d13c19d13c19d03d11d11e11e13c19c19d13c19d13d03d11c88336db6db6db6e75aac91e7c23884a1c0ba20540f40f80f40f40f40f40f40f40f40f081e81e81e81f1540f80f40f40f40f2aa07a0795503d03e03d03d03d03d03d03d03d03c01b36db6db6db6e75aa3cf847178849dc0883ade759c93d27ba9e49f13dd3b44f49e93e27c4f70ccdd39ac7336689e93dd2b3a4e49ebcf927a4f89eadb927a24e2bac43f9b6db6db6dceb5591f08e2128601f6c19c033833ba6e067067067752c0ce0ce0ce0ce0ce0ce0ce0ce42bad670bcdd1a0c067748c09e09e09e09e09e0ce43d9b6db6db6db8739d6ab23e11c424ee03e7c0e36db6dceb5591f08e3f10933803767758c19c33c4f0cf13c338670ce19e27bab6754d03f0a19e2786781ee8f833c0f09f11e23c4f0cf13e07c4721dcdb6db6db70e5aac8f8471093b00ea670ceeaf9d5743033a470ce4399b6db6db6e350e5a9f08e2126600cf
def u97 := o5 W D9 8 0x670670670670670672a833833833bb3606706706706706706706720f20f20f20f20f06706704f04f04f04f04f06720f6db6db6db6dfce75aa3cf8471093b80f8670ce19c338670ce19c8790f21e19c33a4721edb6db6db7027f2d4f84710933007e678a8670ceec983386789e19c338670ce19c33c4f0ce83d07c87c286789e19c33c4f0ce83c27c4788f13c3386789e19e43c47223cdb6db6db6fe5aa3cf8471093b0104670ce19c3386721e43c878670ce91c87b6db6db6dc31fcb53e11c424cc01cd9e2a19c33a4f0ce19e278670ce19c338670ce93c33a0f48f21f0a19c3386789e19d07a4748f11e278670ce93c33c8748e4459b6db6db6dceb5571f08e2127601f989103e21d03d03e21e21e21d2b10f10f10e5540f40f40f40f40f887887887110f10f10ea540f40f8878878878878870e3d10f10f10e4439b6db6db6db73ad51e853e11c424ee045f4f2514e29dd830a714f23c53a0f41f11f0a29e478a714f23c538a714e29c53c8f14e29d0788f88f11e478a714f23c53c4788eebf9b6db6db6dceb547a14f8212760209a714e43c8790f14e29c538a750e43db6db6db6e04e75aa14f82126600dc
def H46 := o5 W D9 8 0x7054113e6db6e2d133e1a08e212560073e071b6db70e479f0d0471f88499c01bb3833bb4e0670678a83383383383383380670672a833833833bb3606776cce1fa0c06783045760c0ce0ce88e88eadf911d11d5c703391366db6db6db6e04e75a9f0d0471093b8117c9021411438ed788aadd88adb6db73ad4f868238ec424ce0175c0db6db9d9c7c3411c424ac00b99dda70670ce19c33c4f0ce19e2a19dc3b37560ce19e2786781f41f0a19c638c70cf13c33c4789e19e83c47225cdb6db6db6e76f9f0d0471093b00e7670ce19c33bb4670dd0c0ce91c89336db6db6dc59ce7c3411c424cc01b5c6db6dce7c3411c86212560059
def v68 := o5 W D9 8 0x6d870273ad4f8471081859c01673bbae855dcf033833bb6e06706784f84f76ac0ce0ce0ce0cf09f09e019e13c19c19dd9f42aecb819e13c19e13e13dd8f033c27b88e6ebd20f82833c27833833c27833c07c83e0aec59d87033c27827c23c23c27c27ab8606706784f06784784f84f572c0cf09f20f08e4599b6db6db6db73ad51e7c3411c4250e07a39c19dda7033833a5419c19c19c19c19c19d8338067774ce2191406783019c13c13c13c19c13c19c8af36db6db6db70e73a3cf868238849dc06ff81c6db6db9d1e7c3411c7e21267006eceee58338670ce19e278670cf13c33bb8676ec19c33c4f0cf03e83e1433c4f09f11c33c4f0cf11e2786789f41e2391566db6db6db8723cf868238849d8079b38670ceee39dbf4303386748e19c8a736db6db6dc5a1c7c3411c424cc01cbc6db6e1c7c3411c86212560059e3b7e0a84611466db6dc4e1c8f3e1a08e212670098
def J34 := o5 W D9 8 0xceefd819c9506785419c19ddf3033833c27c27ba7606784f06784f06706706706784f84f00cf09e0cee2d9bb3033c27c07bbd680fc1419c19c19e13c19e03c91c91e11e13c19c19e13c19e03e11c8bf36db6db6db6e76d2d51e7c23884a1c0bcb3833833ba6e06706706706706706706777dce2ba0c06744706722ecdb6db6db6dc55ceb5479f08e2127701528a07098db6db73ad51e7c23908424ce00f79c19dd3703383383383395419c19c19c19c19c19c3bde714c0ceef3a0c06744722dcdb6db6db6dc09ceda5a9f08e212770185a400381c6db6db9db4b53e11c76212670080815de7407c07c07b89e80f80f80f80f056058ac07c07c07c07c07a5603e03e03e03e03e03e03e03e03e03c01b36db6db6815de336e75aa3cf847198849dc07bb8960e05458db6dddf38139d6a7c238cc424ce012b02bbbe80f701edb80f701f01ee03db815b6dc07b6dc078701edb9d6a8f3e11c42061770119
def J45 := o5 W D9 8 0x71b6db6cad4f8471d88495801673c543386749e19c33c4f0ce19c338670ce19d2786750e91d07e143386748ef0b833a0f48e91e23c4f0ce19d27a4750e91c8d736db6db6db9d6ab13e11c424ec03fb2460e83d43a875590ea1e43b0750ea1db6db6db6dceb53e11c5c2126600e5f07921d21de0b3c0e4874874874aa0783890e90e90e5540f40f40f40f690e103d21d03d21d5d3243a43a43a4393521d21c8d336db6db6db6e75aa3d0e7c238849dc082bc060e070381184679b6db70e5aa3d0e7c2388499c0293c0650ea1d5507a0f41ea1d43841e83d43ab9e50ea1d4391966db6db6db812d50e7c2388499804b3c060e0700b08c736db6dcedf5aa1cf84710933804df011866db6e2cb5439f08e21256006b
def J20 := o5 W D9 8 0x33bc5e0ce19d278670ce19c33bc460ce19d23bc7641ece183386741ec1de0b2470ce93c638c7576c19d23a4760e91c8eb36db6db6dc096a7c3791c424ec03d3e1f40fc0f81c3c6e90f21e43aaabaec0f21e43b6db6db6dad4f86f238ec424cc0201c0db6db396a7c3791c424ac00b99c19de2f033b06700ce0ce0ce0ce0ce950670670676eec0cf063c0e45091c19c13c91c91c8e736db6db6db6e76fad4f86f238849dc069f38670ce19de2b431e0306718e4719b6db6db6e2cb53e1bc8e2126600dae36db6b53e1bc8e431092b002ce70678a833833b067067788c0ce0ce950670670670670670670676edc42a290603383382782782782783383391be6db6db6db6dced95aa3cf8471093b80f2670ce19c338670ce19de1f1161819c33a470ce46d9b6db6db6e04d95a9f08e21266010b
def m33 := o5 W D9 8 0x6706774dc0ce0ce0ce0ce0ce9506760ce019c19c19de5338be06783019d11c8f736db6db6db6ff73b7d6a7c238849dc05e7cae40f794c81e81e81e81e103d03d03d03d03d03e2a81ef27903d03d03caa81e81e81eaf1903d03d03d03d03d03c01b36db6db6db6e75aa3cf8471d0849dc07d2281c0e231b6db70e5aa3cf8471d08499c0212281c4636db6dcedf5a9f08e3a10933803dc50382184c6db6db9d9ab5479f08e212670087cef23819c19d13d13de3f033833bc66067067689e019c19c19d13c19c19de27033a27833a27a27bc3606744f5074476efc81ece3819c19c19d13c19d03d41de13223aec644744f44704f577c0ce0ce89e0ce88e89e88e89ea0e88e4799b6db6db6db73ad51e7c3791c4250e06b79c19de2f033833833833833833b00ce0ce95067790d06033833bc1e45013c13c19c19c13c13c8ef36db6db6db70e5aa3cf86f238849dc06cf81c6db6dad51e7c3791c7e21267006e
def w21 := o5 W D9 8 0x112243a43c43c43a43c43a43a43a4395503d03d03d21d21e21e21d21d21d21cca81e81f10e90e90e90ef3d921d21d21d21c90736db6db6db6e75aa811e7c238849dc082e2891e23a4750f21d23a4788e91d43a476db6db6db73ad51e7c2385099803a24f4524e91d23c47c292724ec3c93927a1e49c9392761e49c9392724e49d0792761e49d23a4788f43c93a4748ef39893b0f24edb6db6db6e75aa811e7c1093b00fdc5123c4748f11d23b0748f11d23b6db6db6db9d6aa0479f0284cc01a5278692744e89e13c2f24e49d1792724f0bc9392745e49c9392724e49c93a2745e49d1792748e89d23e1493a4744ef3589392745e49d07b6db6db6db9d6a97479f08e4ec04391448f11d23a8750e91d23c4748e91db6db6db6dceb5479f08e2a26600ddceefd819d15067798c0ce0ce49e49eea7819c93c19c93c19c19de5f033833b24f00ce0ce0ce49e0ce0ce49e41ef2d883dc63123907b39606706706724f06720f247247447579c0ce0ce49e0ce41e48e47f9b6db6db6db7fb9d6a8f3e11c4250e05ff9c19c19e2a0ce0ce0ce95067067067752c0ce0cec19c03383390a0cef2ba0c06706784706706723ecdb6db6db6dc39feb5479f08e2127701b9
def w63 := o5 W D9 8 0xe35ae0a846123e6db6dc4e1cdf5a9f08e212670098e071b6db70e6fad4f8471f88499c01ba9e4a29c538a714e29e47b8f66f0d41f0a29c53c0f14ef49a4af478538a791e29c53c8f14e23e43c8791e29e83c87246d21e478a76db6db6db73ad4f8471a0849d8082338670ce19c338670cec0b9c770721851ca394709e48b9b6db6db6deee75a9f08e21266011acf2a338ce338ce33c9ee3b9e8b50f8a338cf07a8ea3c8f278cf43c8e4899b6db6db7bad4f8471093280a2edb6deeb53e11c86212560053cf0a833833a27833833c27b00ce89e89ef41819d13c19c19c19c19c19d13c19c19d13c19d13d21d11e21f0506706706744f487a15e7f3cee06744f06740f44744784784f06706744f06744744f44f79bc0ce89e90e88e4879b6db6db6db73ad51e8a3e11c4250e066f9e2a19c33a4f0ce19e278670ce19c338670ce93c33a8748f21f0a19c3386749e19d07a4748f11e278670ce93c33a8748e4859b6db6db6e00b5479f08e2127601f9
def f72 := o5 W D9 8 0xf5d861038db6db8b39d6a7c2390c424ce0107c6db6dceb53c91c86212560059c499e2b3b464a09411438f45a557eb0715eb225624ac546db6db6db73ad4f84721884998047b3833bd5e0670670677a8c0cec19c033833833833833833b5b67aace419bc7033c180ce09e09e09e09e0ce09e0ce4939b6db6db6db8739dbeb53e11c424ee03e39c338670ce19d81738fe8606748e04b9b6db6db6e2ce75a9f08e2126600e5e071b6db6e76fad4f8471f88499c01bb3bd460ce19c3386789e19c3386789ef4f9e9b0670cf13e43e1433c4f0cf03c27c470cf13c33c4789e19e27c8788e4919b6db6db6e1cdf5a9f08e2127601e6ce19c33867624cd6ba1819c33a470ce0579b6db6db6e2d0e5a9f08e2126600f0
def B80 := o5 W D9 8 0xe07038db6db73ad51e7c2390c424ce00ef9c19deaf03383395419c19c19c03383383380670670670670670670670677b5ce4f819c19e0c06714706706744724fcdb6db6db6dc09cedf5a9f08e2127701f1e07038db6db73b7d6a7c238ec424ce00efecf3d8e89ef599ea744f797cf19a27ba7689f13e27bb56726cde7a27c4f7a5cd7199e344f89ebd396c744f89e99ba27c4f57cd13d13315e624ecdb6db6db6e76fad4f84710943011b6706700ce0ce0ce0ce950670670670670677b2ce47819c19e0c06714706706744724dcdb6db6db6dc59cedf5a9f08e21277018be07038db6db73b7d6a7c2390c424ce00ef9dea30670cee9b833bd860ce19de2f0670ceed3833bd7e7adce499c8b37966b7ccef8338675e8c19d33314728e51d23abde0ce8978aef12666db6db6db8b39d6a7c238849d808af38670cef5d9c8743033a470ce4979b6db6db6e2ce75a9e48e2126600da
def D59 := o5 W D9 8 0x71efb4ab64678dc1c76bcc40a8676cc0b99db07128b038a889b895336db6db6db9d9cb53e11c424cc0285ef708c6db6e22ce5a9f08e21256006ddbde66d9cb53a11c4248a00a79cb5238840428a00719e1506706744f44f00cf09e0ce0cf09e0ce89e0ce0ce0ce0ce0ce89e0ce0ce89e0ce89e90e88f10f82833833833a27a43bdd606744f06740f44744784784f06706744f06744744f06744f487447253cdb6db6db6db9d6a8f461f08e2128702f189121d21e21e21d21d21c443a43a43a4395503d03d03dc43b487081f10e90e90e90e4d487487487252cdb6db6db6db9d6aa3479f08e2127701c0cef71819e13c19e150670677b6c0cf09e0cf09ec033833833c27833c27833833c27833c27833c27b94e6f4c0cf09e0cf09f10f82833833c27833c27833c07923923833c27833c27c23c27833833c27833c27c43c23928e6db6db6db6dcedf5aa3cf847109438196e706706706700ce0ce0ce0ce0ce5c0670670670670677b7ce51a0c067067067247447067067250cdb6db6db6dc59ceb5479f08e2127701af
def z96 := o5 W D9 8 0x7c6c50ef8b8a1ca1ca1cc1cc1c183983b95e20f2872872a943be26287287287287287584c60e50e50e50edb6db6db6dc09ceb53e11c762127701c7983081c6db6dc59ceb53e11c7621267007ca44a61007038db6db874096a7c238ec424ce011fc2a0700c2431b6db70273b396a7c2388499c023fe167c1ca1d43a8778ecef79db3307732ce55828741ed7d992f20f41ea1caac1d9cbf2877c0cf7f943a872aa8750ea1d6872c1e50ec1d13f287256ca1caaa1db6db6db6dceb53e11c7621276025ea8940e071b6db70e73ad4f8471d88499c020a1548941286bdcc95838c1ba55b2325038b0594889d8957251b6db6db6e1cb53e11c7621266012ac1b811583306db6db9d9cb53e11c7621267008c
def S77 := o5 W D9 8 0x6706700ce0ce0ce0ce3c0670670670670677cec0cef8d9cbb4180ce28e0ce28e48e4b59b6db6db6db8b409ceb53e11c424ee031d840e15038db6db8139d6a7c2390c424ce01099c19deaf033833833b06700ce0ce0ce0ce0ce0ce22be667c2ce679bd74180ce09e09e0ce09e09e09e0ce4b39b6db6db6db87409ceb53e11c424ee03a9c0e36db6e04e75a9f08e3f109338037677a8c19caa19dea30676a0670cef95833ba960ce19c33a55f27361e7c8c19df173e0e6c0ccfb833b2660cebd582784f0ce9a3a23c47585c19d2a8a18af712c66db6db6db874096a7c238849d8099738670ce19c338670ce83d0786741e83c338c741edb6db6db7025a9f0e647109330083f1ad7054512184af9b6db713874096a7c2388499c028781c6db6dc3a04b53e11c7e21267006e
def r22 := o5 W D9 8 0x49c93a278692784f0bc9392725e49c9392f24e49e1792724e49c9392725e49d1392725e49ca392728e49df5b147c2a2724e49c9792721edb6db6db6e75dad51e7c2393b010e45123c4748ea1d43a4748f11d23a476db6db6db73ad51e7c238c499803773bdc606724f0677d4c0ce0ce49e49e019dedb033927833927833927833833927833833833927833927833927923be9e287731c48e41ed07819c19c93c19c93c19c83c19c93c91c93c91c91d11d62303383392783392794392392ee6db6db6db6e04e75aa3cf8471094381a7e70670674a833833833806706706700ce0ce0ce0ce0ce0ce0ce0ce42833be9683019c19c19c19e11e11c19c19c19c97336db6db6db70e812d51e7c238849dc07d7e964874877b5c90e90e90e90ea0ea0e103d41d41c243a43a43a5521df47243a43a4395521d21caa90e90eb0f921d21d41d21d21d21db6db6db6db73ad51e7c238ec424ee0443c01c0e36db6e1cb5479f08e3b10933803d70381c10c0db6db73b396a8f3e11c424ce010df3f3d8e29ef9b9f2f14f29eea78a794f29ef1f9df33b6e29ef8f9f0f39a6730cded9b17341664dc53d7af14f4d2c53ca794f5a2cb0d8a7a28e2bec4b79b6db6db6e04e75a9f08e21286024d
def b28 := o5 W D9 8 0x2281c0e231b6db70e5aa3cf8472008499c0212289a982a015fe6db6dc4e20b5479f08e212670096cee1500ce89e0ce0cf09e0ce0ce89e89efb9819d13c19c19c19c19c19d13c19d13c19d13c19d21d11e21f05067487a15f6f3ece06744f06706744f06740f44744784784f06744744f44f7d7c0ce89e0ce89e0ce90e88e4c39b6db6db6db73ad5668f3e11c4250e066f9ca78670cf150ce19e278670ce19c3394f0ce19c3398728e19c3394f90f850ce19c8794728e19ca786788f13c3398728e4c19b6db6db6dcedc5a9f08e2127601f9a1ca1e248878872872872872872ac43907907907943943c43c4394394394399483c83ca1ca1ca1df6b44394394394394392fe6db6db6db6dcec85aa3cf8471093b8104c5123c4748ea1e43a4748f11d23a8748edb6db6db6e75aa3cf8470b933007451ca3a27c2a2788f8544e89d87a2744e89d87a27c1e89d13a2744e43d13a2744ec3d1394728e51ca3bec688f83d13a2761e89db6db6db6dcec85aa3cf82127601fba3c522394728f11d8394788e51db6db6db6dcec85aa3cf81726600d0
def s59 := o5 W D9 8 0x1c7e6c1500559b6db713872d51e7c2387c99c023f82a00a736db71689ad4f8470f92b0039fe4cf4d9f8f3b76754cc250d8d993b31366cac0e32764a838fc59f870380e228b13938f269e64cb914451b6db6db6db872d51e7c238fc424ee038dc6db6dc5a1cb53e11c7e212670065e00e36db6d6a8f3e1cc8e3f109338038f1b6db70e5aa94f8471f88499c019738670ce19c338670ac3033b12688e19c3393266db6db6db872d54a7c2388499804027827a6be04f04f04f04f04f04f04f04f415f7f3ef681413c13d827804f04f04f2c0cdb6db6db6dc421cb5479f08e212770186
def U93 := o5 W D9 8 0xa80d269cdb7edcdc5a26b53a91c424ac00ff2bf6e015268cc44e1cb54791c42011670081940a933e6045a26b523884022ac00d73c27bf5e09e13c2784f1a4142784f09e13c2784f09e13c9d336db60abf566db872d51e752388499804fe789e279a4289e2789e2789e4e79b6c2afd39b6e2cb53a91c424aa01ab1e23dfa708f164144788f11e23c4788f272c23c4788f623c4396a8f23884022cc020964291e4791e47938e647823c8f8b2d48e21008aa8051451d5705413366db6dc5626b5479f08e212670093
def B41 := o5 W D9 8 0xe0a804ef9b6db8b2d5107c2388495801db8feb81c4abfa67f3cfe59e9f038fe18157eccfd19dc33ab660a8687cca1989f2f6e415f9f2288d7decb17939726ae276c58589c336db6db6db713872d51e7c238849dc086300e0a846137e6db6dc4e1cb5471f08e212670092e056882184dd9b6db71689c396a7c2388499c024b802a09b736db6e2d135aa3cf847109338041f18074abaae7f1cfdf82afd79dbf3102a19d3327e5ecc9a99f9b2c564e4c4eb8b0713666db6db6db8b44d6a7c23884998060783809af36db71689ad4f2471092b0039d5fbf00693566db7eecdc4e1cb5479d48e21267009b
def X43 := o5 W D9 8 0xe36db70e5a9e48e431092b002cff9cee3928250d8f99470718034ab646651c1c58cc9cd914b13e64a36db6db6dc396a7c2390c424cc02859c19dd63033833833b06700ce0ce0ceff99fa34180ce0ce88e0ce0ce4f79b6db6db6db8ac396a8f3e11c424ee02c9140e07118db6db872d51e7c23908424ce01099c19dfeb033b06700ce0ce0ce0ce0ce0ce0ce950670674a833bf1e83019c19d7bf3fc645013c13c19c19c13c13c9eb36db6db6db70e5aa3cf873238849dc07bf38670ce19c338677f9d0c0cebdd9fdf06718e19c9e736db6db6dc596a7c3991c424cc022bc6db6d6a7c3991c86212560059fef8381c0e05404613c66db6dc396a8f441f08e2126700b0
def S82 := o5 W D9 8 0xe36db6dceb5529f08e3f109338032e70ce19c338670ce1586302e88e19ca0736db6db6db9d6aa53e11c424cc01d5009a00b44f89ef53a27bfee7fbd13e27bb9e89eeb3a27bfb67e5cd999a2344f653d13e27b14689ebe39f8344f89eb1da27a74689e9b1a27a2a62c4c5019b6db6db6e1cb5479f08e212860251ce0ce019c19c19c19c19d2a0ce0ce0ce0ce0cf0079fcf4180ce0ce0ce0ce88e88e0ce0ce0ce4ff9b6db6db6db8b4396a8f3e11c424ee035fc0e07038db6db872d51e7c2390c424ce01019dd63067801c19c33bfd60ce19ddcb067800cffd9fd33f967e4cd939a17067652c19d7c30674d7c91c2784f48eb1b833a73e453c58789fb36db6db6dc5a1cb53e11c424ec04499c33bffe7f1d0c0ce19d238670ce4fb9b6db6db6e2d0e5a9e48e2126600e5fff8610381c6db6dc5a1cb53e11c8621267008c
def A53 := o5 W D9 8 0x2a250381c6db6dc39ceb53e11c86212670082ce0ce0cef95819d83380670670670670678a83383383383383395419d03d03c19c19d03d03d03c13c13c19c13c13d03db6db6db6db73ad51e7c3991c424ee03e7c80ccf938156e0c284cdb6db7138739d6a8f3e11c424f00171c0ac900b0a0f36db6e2d1373ad4f84710933804940567c8cd838dc981c071b6db6e1ce75aa3cf8471f8849e002f78db6db8b39d6a7c238fc424ce00cb0119f333d56790cee99d6b309410ac5381c63bd15251b3b0380e403e806c0e0384a2c7e4d9cca0b1284a36db6db6db6e75aa3cf8471f8849dc071f81c6db6dc396a8f3e11c7e21267006e
def r77 := o5 W D9 8 0x102b9b6db7ebe56a8f3e0c8958018e05736db6f973ad5567c1912b0031edb70b7cad4f8322450047cf0a833833a27833833c27833833a27833a27833c27833c27833a27a2797419d13c19d13c19d13c19e13c19e13c19d13d13d327033a27a07a23a07e0a0ce0ce88f027819d13d03c8d06744f84784f44744784784f06744744f44f081e88e6199b6db6db6db73ad53a7c2f91c4250e06e712243a43c43c43a43a43c43c43a07a07a07a07a07a07a43a43a5621d21d21cb890e90e90e55487887487487081e90e90e90edb6db6db6db9d6a7c2f91c58212770205811d00b9f773eae7d0cf779ee73da67a1cf339e4b3bfe776cebd9d733a0673fcdf59b53348e655cc5f98b7315e5f7cbe796cf2d4e5a5cb2793a726ee4dbc939915b1636287cdb6db6db6e75aa3cf8471094b0148e768a8067810cf719ec703392a0cef9b9f533e5e06745419deb3033833bbf606780ec0cef31819de47033833bbae06775bc0cf01b9b4f405e809ce779ceb37ce6f8cd9f9a2f033b2a606706762ac0cebe5813d69302792a09eb65813d1504f590c0ce8a833a6d6067455c58b8a1b36db6db6db70e73ad51e7c23884a1c0f9706700ce0ce0ce0ce0ce0ce0cf01fa0334056739cdefa0c06706704f04f04f04f04f067285cdb6db6db6dc5a1ce75a9f08e21277019e
def w96 := o5 W D9 8 0x131b6db6e760ad5567c238dc99c019e1481dd08f08f08f039a03e11e11e11e11e06f423c0ce80f84780f80f85211e11e11e11e11e11c36db6db6db6e75aa3cf85f238c89dc06b206b40c60db6db8139d6a7c2f91c644ce0103035a05f06db6dbf5ceb5479f08e3226700818a40d688f11e23c0b681f03e2911e23c4788edb6db6db6e75aaacf84719133007cc0ae6db6e16e75a9f08e322560063818d02fa05b36db6df2e75aa3cf85f191338046c0ae6db6e04f95a9f0be322560063
def l58 := o5 W D9 8 0x93a2724e49c9392744e49e09b410e81ad246db6db6db85b9d82b53e11c99803ca31b6db73b056a7c238f49580172308c824d0602310c823c208b0819cdb6db6f973b056a8f3e17c8e4f001c3190c104380818cdb6db813e582b53e17c8e4ce01310c821c205f36db6dfaf960ad51e7c2393380454c46410e102d9b6db6f973b056aab3e11c99c02463040ae6db6e16f960ad4f847256006e890081fc08c2310c6db6db73b056a8f3e17c8e3727800ac
def l98 := o5 W D9 8 0x13c2784f09e43c8790f09e13c2784f21edb6db6db70677ad4f847109330073678a8670ce93c3386789e19c338670ce19c33a4f0ce83d23a0fc28670cf11e2786741e91d23c4789e19c33a4f48e93d07a472c7cdb6db6db6e75aa78f8471093b01025f04e84f06a13a13c16642742782f42742782f42742742742782782f82fc6a13a13c17c17842782f42742782ac84f05e84f05f04f05f05e109e0bd09e0bd09e0be0be0a3213c17c12e820d01f04f03da03f0542742742782f42780f42782f82782f6db6db6db6dcec15aa3cf85f2394381c044e44e44e44e44e84e84f0d227227044e44f04f889c89c89c89d09d09c113913c15e824d03ba4422702f6db6db6db6e04e760ad4f85f2393b80e2490008c2636db6dcec15a9f0be471d933804244e84e84e089c89c89c89c89e09f113913913913913913913a13913913913c14e823d039a442276db6db6db6dfae760ad51e7c2393b80d6430131b6db6e760ad51e7c238e499c01d6f84e89e1a89d13c13e44e89e17c2785e89e17a2744e89d13c2785e89d13c2f44f0bd13c11681fd03e13c0de81f8544e89e13c2f44f03db6db6db6dcec15aaacf847276021a
def s46 := o5 W D9 8 0xcf0a833833a27833833c27833833a27833a27833a27833c27833a27833a27a27c1b606706706706706744f06706744f06744f44f2ea07a07a07e0a0ce0ce0ce89e0ce81e4a91a111d11e11e13c19c19d13c19c19d13d11d13d13e0d7207a07965e6db6db6db6dceb547a04f8471094381bee78a8670ce93c3386789e19c338670ce19c33a4f0cea1d23c87c28670ce19d2786741e91d23c4789e19c33a4f0cea1d2396566db6db6db73ad4fa7c238849d807e73c543386749e19c33c4f0ce19c338670ce19d2786750e91e43e14338670ce93c33a0f48e91e23c4f0ce19d2786750e91c01b36db6db6db9d6a8f3e11c244ec03f31f12c43847c19e88788788f88708f08f88788788788f88740f40f40fc1621d03e21e23d03c8d40f08f832d12c18688788f88788f88788f88788f88f82ed10f11e11e11f10f11f10f10f11f10e81e81e593a21e23e21e23e23c36db6db6db6e75aa3cf84712084a1c0cfe3c23c23c23c83c83c83c83c23c23caa11e11e11f063823c23c23c23c23c83c23c23c23c36db6db6db70273ad4f847120849dc0652782782782782782795413c13c13e0c7027827827827827827827907907907907907827827827827804f04f04f04f20f6db6db6db6ddee75aa3cf8471093b80f9cf09e13c2784f09e43c8790f09e13c2790f6db6db6db813bd6a7c2388499803c67c562384f82fd11e23c4f88e13c27c4788f11e27c4741e83e43e1623c8788f13d07a0f09f21cab11e27c4788f13e23c8790e5919b6db6db6ddeb5479f08e212760206
def n31 := o5 W D9 8 0x2272270e91391391391391397089c89c89c89c89c89c89c89d3844e44e05e44e44e44e44f01e05e44f01e44ed88c83ecdb6db6db9d86b54797c8e2127701e688e88e88e88ed11db4476d11e03db688edb0da23b6db4470db9d6a8f2f91c4200177011081503e03d03d03d03d03d03d03d03c207a07c5503e03d03d03d03caa81f01e81e81e81e81e81e81e00d9b6db6db20b0719b73ad51e7c2389c424ee03af12243c43a43a83c83a43a43a43a4380365076121d21d3890f10e90e90e90e5c4874874872e243b6db6db6db6e75aa3cbe47108389dc06ae7c1d644744744f447447839c88e88e88e09e09e88e89e88e88ed11c13d827a23b44744f447689e111c13d11e03c13d11d13d11d03e0e3207a07b40f447688ed13d827b04f688ed11da27b447688ed13c223b44f081ed03db9d6a8f2f91c4209187030a9e09e09e09ed827b04f609e013c13e03db609ed827b6d827b6c13c304f0dc396a8f2f91c4209177013c91c13c91db2476c91c123c07b6c91db648edb6c91c32470db9dbeb52f91c4209177010c81503e03d03db681ed03c407a07b40f6d03db6da07b681e1a078681edb9d6a8f3e11c42091770130
def u85 := o5 W D9 8 0x405407c03d01e80f807c03d01e80f23501e80f407c03d01e80f407c236407a03d01e80f407a03d01e4e203d01e4aa03d01e80f85501f00f407a03d01e4aa03d01e80f25501e80f45601e80f407a03c203d01e80f407a03c12336db6db6d902c22e6dceb5479f0be4713884a200d860540f80f40f40f40f40f40f40f40f40f081e81f1540f80f40f40f40f2aa07c07a07a07a07a07a07a07a07823e6db6db6c82c2266dceb5559f08e271093b80f7c05407c03d01e80f807c03d01e80f25501e80f407c03d01e80f407c226407b6d01ed01ed01ed01ed01f00f407b4078680f6d01edb6d01eda03db407b680f6d01e1a03db73ad51e7c2f91c4209188026f81503e03d03d03db681ed03c407a07b681eda07b6db40f6d03c340f0d03db73ad5567c23884122ee027f7c21642742742f427427841c84e84e84e05e05e84e85e84e84e85e84e05e46817a13a17a13a17a13a17a17842742742f42f840c84e85e05f07f80bc9c42742f42f2ea13a17a13a17a1797509d0bc0bd09e03c0bd09d0bd09d03e0f7207a0791a81e81e8aa07c1e66db6db6c86c1de6dceb54797c8e271094381e35e05e05e05e05e05e05e05e05e05e05e00bc0bc3a05e05e05e05e9c02f02f0e8178178178740bc0bc0be03e03e03e03db6db6db01b0759b872d51e5f2389c424ee040d1381791391391391381791391382272270e91391391397089c0bc0bc89c89c7844e44f01f01f01f01edb6db6d88c839cdb9dbeb52f91c4e2127701d1ce1bc338670de19c3386f0ce19c338670ce19c378670ce29c53a2f0ce19c3386f14e89c33c8788e19c3386f0cf11e27c4714f21db6db6db6de0b54797c8e212760204
def U30 := o5 W D9 8 0x113887887913913913913913c26e22722722722722722722716b227044e44ec0ec0e043d81c89db6db6db6db7eb9da4b5479f0424ee03510f21e89f0a89d13c26e44e89f03e0f44f83d13a2744e89c87a2744e89f07a27c1e43f0390fc0f097b03e0f44e89f07e07c1edb6db6db6e7692d5567c1093b00fb4788f24e49c9392724e49d8388f60edb6db6db70b73b496a7c10933006e41f82107e03e03907907e03e03907907907907e03e03e03e03c25ec0720fc07c07c07c07c070db6db6db6db9da4b5479f0be1827701a387e108790fc0f81c87e07c0f81db6db6db6dced25aaacf81826600d0a789429c29d23c29d23c29e23c29e23c29d23c29d23c29e23c29e23d03d21d03f050a70a748f40f23429d23e21e23c29d23d23e127053853c47853853a47a4797429d23c29d23d23e123053a47a43a43c43c47853a43a47a47840f4872cec90e91e14edb6db6db6db9d6a7c2f91c5021287038ccf150ce19d2786749e19e2786789e19d2786749e19e2786789e83d23a0fc28670ce93d0793433a4f88f13d23a4788f13c33a4749e93c20f48e59b9b6db6db6de2b53e17c8e21276023ccf150ce19d278670cf13c338670ce19c3386749e19d27a0f48e83f0a19c33c4789e19d079d123a4788f13c3386749e91d27a0f48e5999b6db6db6dceb53f1f08e212760218
def d11 := o5 W D9 8 0x83c83e0520f20f20f20f4ac07907907907907907907c07c07820f20f20f62907907907907907c2ae80f20f20f20f20f20f2cfcdb6db6db6db9da4b5559f08e21277020c85111e11d11e11d11d11d11e11e11d11d11e157223a07a07a23a07a07a07a23c23a23a23a23a23840f4476db6db6db6dceb5479f0be470c13b80e4c5123c4748e83d07a0f48f11d23a4741e91db6db6db6dceb5559f08e1826600f383c83d09f05427427853c84e84e84f81e84f81e84e84e26a1389a84f81e41f0a5909f03d09f03d09f03f03e143213e07a13c27e427c0f427c0fc07c0f427c0f427c0f427c0fc0f84ec84f81e41f80e41f80f099b01f03d09d09f03d09f01f03f03c36db6db6db6e7692d51e7c2f884a1c0e0a1e21e44e44e44e44e2d22722722722716913887913913913913c26e22722722722710f22722722710f6076076070db6db6db6dc09ced25a9f0be2127701e6bc0bc0bc0bc0bc0bc0bc0bc9a05e05e05e05e05e2d02f02f02f02f005e05e05e05e4d02f20f80f02f20f20f20f6db6db01b0a39b6dced25aa3cd85f1093b80f8e09e09ec13c13c13c13d804f04f701e09e41ed827b609e1b6c13db609e1b73b496a8f2f884082ee02759c3386745e19c3392f0ce19c3392f0ce8bc338670ce19c93a270ce19c33867c0f81c33a27c1f81db6db6db6dced25aac8be2127601a1
def g16 := o5 W D9 8 0x42f648785dc90e90e90ed03c207a07c2de4874874872aa43a43a43c0fe487487690e90e90edb6db6db6db9d6aab3e11c6e21277019be36db6e1cb5559f08e37109338032f1b6db6e772ad4f8471b88499c019780e0580e058160580e2290b784181b6db6dceca5aa3cf85f238849e0038381c10c6db6db9d94b5559f08e21267007a81e40f80a40f207903c81e4ac03c81e40f207903c9c207903e167403e01e40f20789a40f207903c81e40f25481e40f45601e40f207903e15f103c81e40f807c03c103c81e40f61481e40f13481e40f13481e40f61481e40f61481e40f207c2b6807903c81e40f040f207903cb4336db6db6db6db9da4b5479f0be471094401f8de05e05e05e05e1d02f02f02f02f02f2e0178178178178178178740bc0bc0bc0bc0bc0bc0bc0bd3805e05e05e203c0bd03d03d03d03db6db01b0b19b6db73ad51e6c2f91c424ee046d3c13c13c13c13c13d827827b04f609e203c13d03db609edb6c13db609e1b04f0db9d6a8f2f91c42041770151
def w34 := o5 W D9 8 0x70390c99281185a99b6db70e7cad5567c2388499c02861e43e5619310f21e43c8790f21e08790f21e43c87c10e21e43cb4f36db6db6dc2df2b53e11c424cc0283290c980b0b4b36db6df2e772ad4f8471093380494a02d1cdb6dc65f2b53e11c424ac00dd0c5910f0c3910e887443a9843026221d10e46a21d10e887860c80f443a21e17f221da03c203d10e80f407a03d01f0b9910e88744392a887443a21c9c443a21cac443a21c95443a21c95820c887443a21c3443a21d10edb6db6db6db6e75aa3cf85f238dc4251006690c1304c85ec00380e0580e2281b6db6e1cb5479f0be471b8849e0034e60982642ee00e038160382a06db6db73b7d6a7c2f91c6e2127800ce85dc46000e1280e06db6db73b616a8f3e11c6e2127800ac
def h43 := o5 W D9 8 0x1c86ec0e0980e0380e0388a4366865c02c13016e66db6db7cb9dbeb53e17c8e21278010de070981c864c0580b6f36db6e2cf95a9f0be47109338056c1e41f1586ac41e41e41f0cd883e1b3107907907907820f20f20f041e41e41e41e41e41f047883c83c83cb6b36db6db6db6fd7cad51e7c238849dc0756290c9802d9cdb6db7ebe5beb53e11c424ce011bc4521ab0390d3a19703800980b6336db6dbe5ced85aa3cf8471093c006f45219302d7cdb6db8a3e56a8f3e11c424ce0115c864c1c0016b66db6dc09f2d85a9f08e21267009583c1c867c41e41e41e9520f20f866d0cb883c83c83c83c83d907820f20f20f20f20f20f26907c11620f20f20f20f2d5cdb6db6db6dbe5ceb5559f08e2127701f4
def U32 := o5 W D9 8 0x4a36db6e75a9f08e451092b002e47c964388f11f21e43a0f41e83f0b21d07a0f11f0eba4b0e9a43c8791f21e43c8f90e23c47c8791f21d07a0f2e2d21e47c8791edb6db6db6e75a9f08e2d1093b01004f09e13c2784f09e43c8790f21e13c2784f09e13c87b6db6db6dbcdceb53e11c424cc02253e564713c4f91e4743d0fa1f164743d0f13e873591e4f91e87a1cb8736db6db6f35a9f08e212650139cf0a833833a27833833c27833833833833833833b44f00ce0ce89e0ce89e0cf09e0ce89ea0e88f20f82833833833a27833a07833a27833a27a23a23c23c27833833a27833833a27833a27a83a2397066db6db6db6dceb5479f0b447109438178c0f0390e3881e40f20792a40f207c38686fc40f20793840f20791a40f20791a40f11807081e40f13481e40f20792a40f207a2a40f207c36e207c35e207903c81f0d1881ec81e081e40f207903c81e26903c81e40f207903c8d207c12e207903c81e081e40f2dfcdb6db6db6db6f973ad51e7c2f91c425100775c0721bb0380e038068380e435607114867c20c43016f66db6db873e56a8f3e17c8e21278012183c83d2b0dd883c83c83c9a41e41e41e41e4d1301c20f20f866c41e41e41f0d3883c83c83c1079079079078b483c83c83c83e093107907820f20f2ddcdb6db6db6dc09f2b53e17c8e212770258
def j38 := o5 W D9 8 0x1c0e36db6e1cb5559f08e3f10933803767878c19c33c3ee0ce19ca786729e19c3394f0ce19c3390f87cc43e19b14721f09b83386721e19ca794729e51ca3a47827c19c879472e6cdb6db6db70b73ad4f8471093b0110670ce19c338670ce19c339161ef4303386788f11c33972e6db6db6db8742d6a7c2388499804861ef20f41e83c20f41e83d07cac3d641f04d907a0f41e83db6db6db6dceb53e11c7a212660122946db6e1cb53e11c7a21256005c940db6db9da0b53e11c424ac00bf9e1e30670cf150ce19c3386789e19e278670cf13e19742ee0cf11e27c0fc28670cf03ca39470cf13ca3c4f88f13c33c0f88e5c99b6db6db6dcee55a9f08e212760205ce19c338670cf0efa1934303394748e5c79b6db6db6e32e75a9f08e2126600f0
def k44 := o5 W D9 8 0x221b442649e93e1fb24f89f0f3a27a4f49f13e27a4f4c9c93cbb0d1a17f42be84ed13d27c4f876c93e11b24f49f13e0a324f49e9939278f515f186e2eccdb6db6db6e75aaacf847109430127e0ce019c19e1e3033833833c3ee067067067067067067067067067216217433e85ed06033827827827827827827833833827975e6db6db6db6e1ce75aaacf8471093b810a7038db6db73ad5567c238fc424ce00dd9e20f0670cf13c338670ce19c33c4f0cf13c33c4f881d0ffa07e1433c4f0cf11e2786781e13e23c4789e19e2786789f11e27c0f88e5d59b6db6db6e1cb5559f08e21276021dce19c33867882d101a1819c33a4748e19cba736db6db6dc661cb53e11c424cc01f728db6dc396a7c23914424ac00b92910182a1185d19b6db713872d5567c2388499c026e5054173e6db6e33135a9f08e212560076
def V10 := o5 W D9 8 0x678a8670ce93c3386789e19c338670ce19c33a4f0ce83d23c87c28670ce19e2786741e91d23c4789e19c33a4f0cf21d23978e6db6db6db73ad5527c238849d807e62440f88740f40f8878878878878872aa07a07a07a07a07c43c43c43c43c43a9503d03e21e21e21e21e21e237443c43c4397866db6db6db6dceb5479fcf8471093b8105c5123c4748ea1e43a4748f11d23a8748edb6db6db6e75aa3cf84708933007453c94538a788bc29c53c8f14e83d07c47c28a714e29e478a714e29c538a791e29c53a0f11f11e23c8f14e29e478a788f11e22b36db6db6db9d6a8f3f9f0424ec03fd4e29c8790f21e29c538a750e43db6db6db6e04e75a9fcf82126600d18a24788e91e23a4750e91e23a476db6db6db73ad51e7f3e044998034b3c2a0ce0ce89e0ce89e0cf09e0cf09e0ce89e0ce89e0cf09e0ce89e0ce0ce0ce0ce0ce89e0ce89e89e5d06744f067689e103d11d03f0506706744f84784f06744f06744f06740f44744784784f06706744f44744f44f00ce89e0ce89e81e88e5dd9b6db6db6db73ad5568f3e11c4250e07039e1506706744f06706784f06706744f06744f06784f06784f06744f44f2e833a27833a27833a27833c27833c27a07a23a07e0a0ce0cf08f09e0ce89e81e46833a27c23c27a23a23c23c27833833a27a23a27a23a27a27840f4472edcdb6db6db6db9d6aab3e17c8e212870355
def u74 := o5 W D9 8 0x33833c3c60670670670670670670670670670671e0338338896d0d3819c13e0c067067147147088e5e99b6db6db6db8139db0b53e11c424ee03833000e07036db6dced85a9f08e3b1093380416785419c19e253033833c27833833833833c27833833c27833833c49e856247033c27833c27c27c47e06784f40f40f907c1419c19c19e13c19d03e41f0588ed119819e13c13e11e11e13c19c19e13c19e11e13e13d5cb033c27c83c23979e6db6db6db6dceb5479f0b6471094381b4670670670670670670670672a833833833c49606720f20f20f20f20f88bc0ce0ce88e88e88eae3819c83db6db6db6db8139d6a7c2d91c424ee038d9c19c19c19c19c19caa0ce0ce0cf125819c19c19c19c19c19c19c83c83c83c83c83c19c13c13c13c13c13c19c83db6db6db6db7e39d6a8f3e11c424ee03c99c338670ce19c3386721e43c8786748e43db6db6db6e04fc5a9f08e2126600f1cf150ce19e2430670cf13c338670ce19c3386789e19d07a0f90f850ce19c33c4f0ce83c27c4788f13c3386789e19e43c472f2cdb6db6db6fc5aa3cf8471093b00fee70ce19c3386721e43c8786748e43db6db6db6e14fc5a9f08e2126600db
def U56 := o5 W D9 8 0x2281c0db6db73b7d6a7c238e4424ce00eb140e08606db6db9d98b5479f08e212670081cf0a833833a27833833c27833833b06706706706744f06706784f06744f06744f44f89cc0ce89ea0e88e81f82833833833a27833a07a83c4de44744f44744784784f06706744f06744744f44744f5074472f9cdb6db6db6db9d6a8f3e1708e21287030ccf150ce19d278670cf13c338670ce19c3386749e19d43a4741f850ce19d23a4f0ce83d23a4788f13c3386749e91d43a472f8cdb6db6db6e75aaa8f8471093b00fcc0a90f01e90e90e81f01e90e90e90e5540f40f40f681e90e81f01e90e90e90e90e4d4874872f7cdb6db6db6db9d6a8f401f08e2127701abcf133819e13c19e15067067897c0ce0cf09f09f0f3819e13c19e13c19c19c19c19e13c19e13e13cba0ce0cf09f09e019e13c19e1af430606784f84784f80fc1419c19c19e13c19e03c91c91c19e13c91e13e13c423c27833833c27833c07c2397b66db6db6db6dced85aa3cf8471094381c0e7067067878c0ce0ce0ce0ce0ce0ce5c067067067067898d0d5a0c067067247247088e0ce5eb9b6db6db6db8a39d6a8f3e11c424ee034d140e06db6db9d6a8f3e11c82212670075
def K83 := o5 W D9 8 0x12724e49c9392724e3a49c9392724f03c939276db6db6db872d4be471788499803ef38de338ce338ce338ce5394e978ce53a4e33d0f238cf23c9f2394f43b6db6db6f45a97c8e21265013aa714e3a29c538a714e29c538a714e29c53c0f14edb6db6db6e7632d4be47109330082e7899c0ce8a833c51e06706724f24f87ec0ce49e0ce49e0ce0cf145819c19c93c19c93c93cba0ce0cec93c033833833927833833927907c50e20f86dc48e41f09f819c19c19c93c19c83c19c93c91c93c93c123923a23c15606706724f06720f2472fccdb6db6db6dbf5ceb5479f08e21287038fce0ce0cf1506706706700ce0ce0cf0fb819c19d83380670670670e83383390a0cf141a0c067067067847847108e0ce0ce5f79b6db6db6db873f56a8f3e11c424ee040f9c19e1e30338338338338338338338338f1833806706706789fd0d9819e0c06714714700ce88e5f59b6db6db6db7eb9dbeb53e11c424ee0371141903e27f207a07a07a07840f40f40f40f40f40f8aa07c4f640f40f40f2aa07a07a07c14e40f40f40f40f40f40f0db6db6db6db9d6a8f3e11c722127701e98a00e06db6dc396a8f3e11c72212670078
def C30 := o5 W D9 8 0x4474474474476da23b44780f6da23b6db4476db4470db9d6a8f2f91c420617700fbcf0a833833a27833833c27833833a27833a27833c27833c27833a27833a27833c27833c27a07a23a07e0a0ce0ce81f15b819d13d03c8d06744f84784f44744784784f06744744f44f081e88e5fb9b6db6db6db73ad5647c2f91c4250e05c702a07a07c07c07a07a07c07a07a07a07a07a078f103d03d03ce881e81e81f1580f40f40f2e207a07a0795503e03d03d03c207a07a07a07b6db6db6db6e75a9f0be47178849dc08bf7c55e4ce99d37a674cf155837a674ce1bc37a2f45e8be14306f4ce8be2a326745e99d17c4f0de93d32724f45e61d9b6db6db6dceb55917c8e2128601dace1bc338670de19c378670ce19c3386714e29e1a19c3786714f14f833a270cf11e238670de19e27c4714f11db6db6db6e1cb55917c8e2127601c4ce59c338670de19c338670ce19c338a70ce29e2a70a7868670ce49c338a788e19c33c4f28e29e23b6db6db6db9dccb52f91c424ec03472724e49c9392724e3a49c93c0f24e49db6db6db6dceb52f91c6c2126600e593c53e24e49c9382f24e49d1792724e8bc9392745e89c93a2f45f14d8939278a5c49c93a2f44e49c93c0f24e83d32320f24e8bd0792745e83db6db6db6dceb52f91c5e21276022c
def G17 := o5 W D9 8 0x116d921d21d21d984609890e90f12d903d03d03c207a07a07a07a07a43a43a562d7243a4397121d21d21caa90f057921d21c207a43a43b6db6db6db6e75a9f0be471d8849dc089e30980381c0e06db6dc396a7c2f91c76212670092e0b0382c0e00db6db73b396a7c2f91c424ce011f9e2cf033833c2a0ce0ce2e0338b80cf09f09f155819e13c19e13c19e13e13d3a0cf145819e13c19e13e13e1e7033c27833c27833c27c37e861c0ce0cf09f01f82833833c27c07c20e06784f84784f24724706784f06784784f06724784f84f101f08e5ff9b6db6db6db73b7d6a7c2f91c4250e07319c19c19cb80ce0ce0ce0ce5c0670670670e833833c3c60670670670670678b2d0dda0c06713019c13c19d11c91c91c17f66db6db6db6e2ce75a9f0be471093b80ff4c2600e070381b6db6e75a9f0be472188499c02473933833933833837833833933833833933933c55606726706726706706706706706706f0672670672272270672672278b0c44f06833833833933833913913913c23833833933833833c27923913c23b6db6db6db6e76d2d51e5f23884a1c0bc213a13a13a13a13a13a13a13a13a13a1387509d09c0bd09d09cb884e84e84e84f01e84e84f01edb6db6d90c8afcdb9d6a8f2f91c662127701ba
def f57 := o5 W D9 8 0x3917d81c0541c0701c071148bdd1038418860304cdb6db713872d51e7c2f91c424f0021bc0e054391018430181e6db6dc5a26b53e17c8e2126700ad8a44060a8302cdb6db8a44d6a8f3e11c424ce012717784c1321ff00701c0702c071140db6db70e5aa3cf85f238fc424f001c1c0e06db6dad51e732f91c7e212670071cf167819c19e2e703383392792797419c93c19c93c19c93c93cba0ce2e03383a0ce49e49f0fd819c93c19c93c19c93c19e25f033c4a60672478b7c41f0e1891c83e14f03383392790789a0ce49e09f067819c93c91c91c91d11e0b3033923927927820f247301cdb6db6db6dc09ceb53e17c8e2128703acce0ce0ce0ce0ce0ce0cf171819c19c3a0ce0ce0ce0ce9c06706706706787dc0ce0ce0ce42c5b683019c19c0d06704f06784706784784706019b6db6db6db874096a7c2f91c424ee04779c338670ce19c338670ce89d1386744e89c339470ce83db6db6db6e04b53997c8e21266011d
def x79 := o5 W D9 8 0x19e31b033833c2783383383a0cf189819e13c19e13e13d3a0cf09f09f157819e13c19e307033c27833c27833c27833c27c27c42606784f8bfd179a03f0506784f06706784f06784f80f842c0cf09f08f09e09f08f08f09e0cf09e0cf09e0cf08f09f09e203e11cc2736db6db6db70e5aa3cf85f23884a1c0edf383387419c19c19c19e30f03383383387419c19e20f033833833833833c62e8bed0603383381a0ce09e0ce88e0ce88e88e0c2336db6db6db716872d4f85f238849dc084230b130070381c0db6db872d4f85f2390c424ce01339c19e30f033833833833a7019c19d380cec19c033833833833833a5419e2ef4180ce0ce1605809e09e09e0ce0ce09e09e0ce60f9b6db6db6db872d51e732f91c424ee04299c338670ce19c33c616860671604f0ce51c33867306cdb6db6db7165a9ccbe4710933008b71b6db5a9ccbe472188495801673833c41e0670670670670670674ab06700ce0ce0cf181a2f74180ce0ce0ce88e88e111c19c19cc1736db6db6db714872d51e7c238849dc06e2281c0e06db6dc396a8f3e11c8221267007e
def f85 := o5 W D9 8 0x9392724e49c938e92750f21d43b0750edb6db6db6e75a9b48e2c109330072e7c6a98e98e99e98f18f19e98e98e98f18f18e98e99e98ea8ea8f28f8ac63aa3a63a67a63c63a63a27c47c63a47b2d4247a4e64c7547311c98e99e98e99f18f19e98e99e98e99e99f19b931d33d51e333263a67b6db6db6db6e75aa3cbe471084ca5c0c477c7533a674de99e33c6f4ce99d33c678ce99d37a6754ea9e53e3633a674ce9bd33c674cea9e27c6749e5d4ce93c02726754e6219b6db6db6dceb54799c8e21286020693c9824e24ea4e24e24f24e24e24e24f04e24e24e85e24e24ea4e24ea4e24f24e24f24e24ea4e24ea4ea4e5d12742f42742f127127624f24e24e24e24ed49c093a13893893c83893893a93893a07a4de42712752750725449d41db6db6db6db6e75aa3cbe4c23884a1c0d2a32b463e44f44f8bac89f09f169913d13c9d44f27613e2c7427a3a89e4ec5768acc89e4ea27c52644f89dd09f135a13e257227c44e888d10f913e1cf4396863d0b5a153427a27a27c25644f27611f421e44f837d09f069913d13e13e0b7227a27c0a644f44f2b525f0458c61f8c2f36db6db6db6e75aa3cf85f23884a5c0fa30338033819e2cf019c0ce0678b9c067033819c0ce4e019c0cf19380ce0670740ce0670740ce06703383a06703383a067033819e267019c0ce8a819c0cf14780ce0674540ce067033819e21b019c82c646871d0c5a06019c0ce06701a067027813c09e04f027813c0ce067027813c18566db6db6db6db8739d6a8f3e17c8e212880406ce0ce0cf171819c19c19e380ce0ce0ce0ce0ce5c06760ce019c19c19c19c19cb80ce84e84e0ce0ce84e84e84e09e09e0ce09e09e0ce81edb6db6db6db9d6a8f3997c8e21277022c982609910b80380e038160384a06db6db73ad51e7c2f91c7e2127800d8
def J95 := o5 W D9 8 0x9910f12443c43c6b69079072e443c8382b1245621e21d2b10f10f10f10f10e221e21d27b483c43b6db6db6db6e760ad4be47160849dc06bb81c093b9b6db6f973b056a5f1608499c02031c33c33e3530638638678638638678638638638638638638678638638a38a3c2a18e18e28f1a7831e21c31d21e21e23e23c063a47a43a83a43863867867a7431c33c31c33c33e3430638678a39590ad3431c33db6db6db6db73ad53a5f238842c50e06238e33c638c718e31c678c718e51c639478d2c31e438c790e31e47c87a0f21c638cf18e51e2a31c67b6db6db6dc393a5f238842c4ec034923923c6962472472472471a923923c68e5079079070a0ec0ea0e48e48ecc2475075078cfc48e48e48e6c24724724736123b6db6db6db6e75a97c8e2c108589dc07fe4748e91cd683d07c0f41e83a4748e91d23b6db6db6dc38be47160842c4cc01e34728e6a51ca3c8750ec1ca3a8728e51db6db6db6dcec52f91c421626600e5ce1bc338670de19c3386f0ce19c338670ce19c378670ce29c53c343386714f19f833c470ce91e23c4f0ce19d27a4750e91db6db6db6dceb54e9b48e2127601f0
def S11 := o5 W D9 8 0x672ce19c3386f0ce19c338672ce19c338670ce29c338a7058c29e1a19c339270ce29e238670cf13ca38a788edb6db6db6e7712d4be471093b00e27094071148ddc0e08d9d1ad8252e6db6db7cb9d82b54e97c8e2127800db8a07046c609499b6db7057cb056a5f2388499c025a606160588a04a3cdb6db6e760ad53a5f238dc424f001531246d68878878d9d20f10e0e4489c8878878878878872e443c43c43c43c43a516710f10edb6db6db6db9d6a9d2f91c642127701958d8c1c0e250e6db6dc15ceb52f91c642126700908d8c9419b6db6f973ad53a5f1908499c01fa4fe6db6e0af95a97c64212560062
def t72 := o5 W D9 8 0x44e44f1cd889c89c89c89c5a44e44e2d22722722766113a83913a83913913a83913b6db6db6db6e75a97c8e2c148849dc060738670ce5a19e838670ce89db6db6db6e1c5f238b0522126600c284f12a13a13a17a13a13c47c43a13a13c43c43a13a17a13a13a13a13a17c43a13a13a17a13a17a17842742f42f8e4c84e85f10f11f10f11e84e85e85e5d42742f42742788788788788f88742740f88788f88788f6db6db6db6dceb54e97c8e2410943818ae70de19c3386f0ce19c378670ce19c338670ce1bc3386714e29d178670ce29d178a744e19e43c470cf11e27c4714f21db6db6db6ddeb54e97c8e2127601e3a3c4a28e28ea8e28e28f11e28e88e28e90f10e28e89e88e28e28e28e89e28e28e28ea8e28e88e90ed23c443a43a43a47a438a3a438a3c478a3aa3a23a27a2797451d51c51d51c51d51db6db6db6db73ad53a5f238843250e057f3c1d84784f04f85611e11e387423c23c27c27c6fe84784f84784f84784f84784784784f84784f84784784784f8478ded1b9a21c8d8478dbd10f82c23c23c23c6be84784704f84784784f84f108f09f09e951a11e21e11db6db6db6db73b056a9d2f91c4250e065911d11cb888e09e09e88e88e09e88e88e88f1c1a3770591b5a84447447088e88e94f9b6db6db6db82b9d82b52f91c424ee0309c8a0b025366db6db9d82b52f91c78212670089
def n59 := o5 W D9 8 0x89c9392724e49c939271d24e89e4392790e49c93c876db6db6db892d4be4716084998044a9c538e8a714e29c5392714e29c53968a714e29c53c4714f11c53b6db6db6dbc98ab52f91c424cc02734e1d8ecd1d78538a78eac29c538a714e5c24f11c538a78e9c29c53c74614e0b1853c74614e1d14e49c538a714e9588f11c53c68e88e959a238a74e4476db6db6db73b156a5f238849d8092e4e29c938a714e29e34538a714f11c53c4714f11c53b6db6db6dc498ab52f91c424cc02239c671bc6719c6729ca78d19c6f29d2719e4793e4719c6f91e4f91ca791db6db6db892d4be471093280a1538a71d14e29c538a714e29c538a788e29db6db6db6e1cc55a97c8e2126600efce19c338670ce19c338670ce19d2af36db6db6dbe5cec55a97c424cc01bf9c338674d0ce19c338670cf81db6db6db6dced262ad4be2126600cd
def g21 := o5 W D9 8 0x29c538a74d14e29c538a714f81c53b6db6db6dc39a4b52f8b0424cc01b313913c7ae227227227044e44f1e9889e41c89c89c89c5a44e44e2d227227227058c44f20e44f20e44e44edb6db6db6db9d6a5f238c0582127701c9a714e29cb4538a744f41c53a2714edb6db6db70e2f91c602c10933006cc9c9392724e49d709392790e49c93b6db6db6dbd56a5f238b0424cc01b5278efc49c93a2790e49c93b2724e49d1792724e89c93c77624e1d24e8bd13a2f24ea1e4392750e95d94392764ea1c93b2750e0f79b6db6db6de4b52f91c58212760209df1d786f59d671bc6f69da74be3c70de97a5eb3a9f278dea7a56e53da707bcdb6db6dbc96a5f238849d4053b38ce33a5e338ce538ce53a4e338cf238cf23c8e33e0f8794edb6db6dbc9a4b52f88499404724e24f1df849c49c49c89c49c49c49c9a24e24e24e24e24f1dd849c49c49c3a24e44e24f10e24f10e24e24f10edb6db6db6db9d8ab52f91c582127701da
def O53 := o5 W D9 8 0xc49c09391389389389389397049c49c49e3e709389389389389387449c49c49c3a24e24e24e24e24e52093893893a5a61271276db6db6db6e1ce75a97c8e2c1093b8106c9d13c8724e49e3f712724f1ef893c7ae24e89c938763bf475e24e49e3ab1278e6c49c3a89c93c8790e49e34b4874b3d21c93a72439274ac876db6db6db872d4be47160849d808b738670ce29c33867860670ce9659b6db6db6e270e5a97c582126600d2bc0bc0be21e21c01781781781781781787621e21cb910f10f10f10f10f10e05f10edb6db6db6db9db0b52f91c5821277018089e21e21c113913a3489c89c89c89c89c9a44e44e44e1d22788722722726913c43c43c43d1489e81e21db6db6db6db73ad4be5b238b0424ee03879cb38670cf1f38338670ce19cb38670ce19c339a714e29e3a706714e49c3396728e19cb38a78d6c19ca3a58e28e29cc3b6db6db6dbe5ceb52f8b0424ec03d19c338670ce19c338a70ce19c338674b0cdb6db6db70e7cad4be2c1093300755392f14e29e3df0a714e29c53927c0e29c5392f25f1e38538a78e8c29c5392f24e29c538a725f21e438a7c0e95f8938a725f21db6db6db6dced25a97c582127601ff
def S95 := o5 W D9 8 0x93c836127127527127527127905c24f209849c49e21c49c49d0bd09d0bc49d49c49c49d0bc49c49d49d49c093a13893a93a93a7449d49c49e40b09383a24e85e84e85e24e24f10e24e90e96d921c49d49d21c49d49d21c1eb36db6db6db6e75aa74be4716084a1c0cea4e24e24e24e24f207849d09c49c49c49c49c49c09389387449c49c49c49c3a24e84e24f10e24e24f10edb6db6db6dc396a9d2f91c582127701c29389389389391389389389381271271271270e893893893893913c43893893c43b6db6db6db6e7712d4be47160849dc05ea4e24f207849c49d9824e90e24e24e24e24e24e6c1271271270e893893c80e12712736093893c43a43893a43893893b6db6db6db6e75aa58be47160849dc07b24e49c9392724e3a49c9392724f21c939276db6db6db87258be471608499803c29c29c3a14e14e14e14e14e14e5c0a70a736053853853c80e0a72270a72270a70a70a72685385385385385380a70a78470a78470a76db6db6db6dcec55aa74be471093b810dd38a71d14e29c538a714e29c53a4714edb6db6db6e762a58be4710933007247fe8fecc9d17b278fcd1f7993c7d664e8be3e347b645e8bd939763cf479664f1e1a3b7473e45e5d45ec9d93c6be8d3d02792d724c664e8b381f332745ac0f99b6db6db6dceb52f91c58212860263
def b74 := o5 W D9 8 0x670ce19d34338670ce19c33867c0edb6db6db70e692d5305f10933006c6719c674bc6719ca719ca749c6719e47c3c6791e4719f07c3e476db6db6e08d25a97c424ca024d9c978670ce19c338678e8c19c978670ce19c3392f14e19c539270ce19c3386788f11c3392f24f43e23b6db6db6db9dc4d25a97c424ec036107c4841f10f10f80f10f10ec443e03e03a5be20f20f26c43c43c43e03e0393621db6db6db6db73b496a9d2f884304ee02f94e15e15f215829c29c2bc29c29c2bc29c29c29c29c29c29c2bc29c29c49c49c8d074053893c7b60a78870a70af0af909c14e15e14e15e15f211829c2bc29c2bc29c2bc29c49e21c29c29e23e21c49e21e21e23c29c2bdb6db6db6db73ad53a5f238c04250e06519c578670ce19c338af0ce19c338670cf1eb8338670ce2bc538af14e29c33c8714f23e4386790f21c538af6db6db6db87274be47180849d806ef386f0ce19d338670ce99c338670ce19c338674ce19c338a714e4d0ce19c53c7a60ce89c338a788e19c33c4f48e29e23b6db6db6dbd56a9d2f91c424ec03cb9c378670ce99c338674ce19c338670ce19c33a670ce19c538a7268670ce29c16306744e19c53c470ce19e27a4714f11db6db6db6dceb55417c8e2127601e5
def g97 := o5 W D9 8 0x29e45b0a714ea9d53ae8a714e0a98538a714f11c538a745e89c53aa714e29d178a714ea9c53aa714e89c538a788e29c53aa748e91d2f324714ea9d23b6db6db6db9d6a982f91c424ec048b4e29c74538a714e29c538a714e29c538a788e29db6db6db6e1cb54c17c8e212660105a70a70a70a70a70a7054c14e14e14e24e14e14e14e14e14e2d0a70a7014e24e14f10e14f01e14f10edb6db6db6db9dc4d25a97c8e2127701b889121e21d21d41e41d21d21e21d21d21d2ef283b090e90e9c4878874874874870ea43a83a8397121db6db6db6db73ad53a5f23884304ee036f2f25e8be44b12f25f22389792f25f221917c86e45e4bc9792f25e8bd1792f850c4bc9792f25f219b07a2fc1e975b07b6db6db6db9da4b54e97c4250c03c19c3386745e19c3386790fc19d1786745e19c9386724e89c3386745e49c33c470cf11e2386745e89f07c476db6db6db873496a9d2f8849d806ef386715e19c578670ce4bc3386725e19c338af14e19c3386714e49c338670ce19c47b070ce49d2e73076db6db6db82b9da4b52f8849d806c3392f0ce19e43f0670ce4bc97c8760ce19e3a30670ce19c33927c0e19c3392f24e19c3386725f11e238670ce4be23e074b8d11db6db6db6dced25aa60be2127601fe
def h79 := o5 W D9 8 0x338675c0ce19c338a714e053a61e313cdb6db6db7187cad4be47109330071e70ce19c338a70ce19d30b36db6db6dbe5ceb52f8d4424cc017d2791cc24e24ea4e24e24f237849c49c49c0bc49c49d0bd09c49da93812742f12712712752712742712791ac24ea4e24ea4ea4e5d12752712742f1275271271278dcc24e90e983921c49da43893a93893a93b6db6db6db6e75aa74be471b884a1c0c0e4e24e24e24ec49c093893893893893b024e24e1d1271271271274c0cc49c49db6db6db6db872d53a5f238dc424ee02e327127127624e049c49c49c49cb824e24e24e24e24e97f9893893b6db6db6db6e7712d4be471b8849dc051e9c29c3a14e14ec29c29c29cb814e14e14e14e14e14ec29c05385393429c29c29c29c29c29c29d2fb36db6db6db6dceca5aa74be471093b80ddd3917853917853c8c60a70a722f0a70a722f0a722f22f917c14f22b829c29c29c29c8bc89c8bc0bc29c29c8bc89c29c8bc29c8bc29c4d074053917853917917c7c60a722f22722f0a70a70a722f887914d10e14e41e97ba21c29c8be21cc4b36db6db6db6e7692d53a5f23884a1c0db69c29c29c29c29c29e45b05385385391385385385385385380a70a70a78f7c14e44e14f10e14f01e14f10edb6db6db6dc39a4b54e97c8e2127701ca
def q75 := o5 W D9 8 0xce0de0ce0ce0de0ce0ce0de0ce0ce0ce0ce0de0de019c1bc19c19c1bc1be49b03383783383783797419c1bc19c49c49e0d0670671278fbc0cf08e24f0691b24b819c1bc19e11e11c19c19e13e11e11e13e13e493033837c83c23b6db6db6db6e75aa74be5b23884a1c0d1b386f0ce19c378670ce1bc338670ce19c338670de19c338a714e8bc3386714e8bc33a270cf11e238670cf13e238a788edb6db6db6fc5aa74be471093b00f1e715e19c338af0ce19c578670ce19c33a2f0ce19c33a2f0ce19c538670ce2bc5386744e19c33c470ce19e238a791f11db6db6db6dceb54e9fcbe2127601e3a715e29c538af14e29c578a714f09e138a714e2be13c2f14e29c538af14e29c578a714f0be138a718e31d478a714f09d47c4784e29e13b6db6db6db9d6a9d3597c8e4ec04379c8bc19c1d067922c0ce0ce54e0ce54e54e5d0672a72a7921c0ce0cf241819c19c8bc19c8bc19c8bc19c19c19c19c8bc19c29d95380a722f0670670a72a72a78fac14e44e0ce54e50e4a833953853c6f606720f4c7c50e14e50e62f9b6db6db6db7cb9d6a9d2f91c4250e06a99c19c19d380ce0ce0ce1d06706791fc0ce0ce0ce1d067067067067067067614e029c19c29c29e3e7033833a280ce98d8c5b36db6db6db70e7cad53a5f238849dc080f386734e69d7433c8fe0ce19c978670ce4bc338670ce19c3386714e69cd3814e4bc338a724e19cc3c6ee0ce43d31718714e61cc5736db6db6dc15f2b52f91c424ec04139c19c19cb80ce0cf23f819c19c19c19c19c19c19d85380a70a791ec14e0ce2a033a626314cdb6db6db6dbe5cee25a97c8e21277019d
def k85 := o5 W D9 8 0x49c49c49c49c89c49c49c49c09389389387449c49c49c49c89e21c49c49e21db6db6db6db73b896a5f238d4424ee02dd2792dc49c9392790e49c93c8f624e49c9a49c93a2724e5c92cd257893927054c49c939711392724f21c93c874cad21c93a72439274ac876db6db6db73ad4be471a8849d8087e4e49c9392724e3a49c9392724f21c939276db6db6db872d4be471a88499803c24e49c9392724e49d13c8724e49e43b6db6db6dbe16a5f238d4424cc01bb9c6f19c6719c6719c6729ca72d19ca749c6751e4719d4793d4729e476db6db6df0b52f91c424ca02719c1bc1be4a7033833837833833837837806706f06f4e833837833833833833833837833833837833837833853853c1a0ce0ce14f209829e0d2b29a0ce0de0cf08e0ce14f08f09e0ce88e89e0ce0de0ce89e88e14e88edb6db6db6db9d6a9d4b17c8e212870325ce1bc338670ce19c378670ce19c338a70ce29e40f0a7868670de19c9386788f11c3386f0cf13e238a788edb6db6db70e4ea58be471093b00dce706f06706f06706f06706706f06706706f06f8aac0ce0de0ce0de0ce0ce0ce0ce0de0de019c1bc19c19c0bc19c1be11e13c0be0d0670678478fcc0cf08e0ce48e0ce0de48f09f08e0ce0cf09e48e05f08edb6db6db6db9db0b54e97c8e2128702ff
def J71 := o5 W D9 8 0x49c93824e49c939271d24e49c939274cfc49c93b6db6db6dc396a5f238f0424cc02054e29c74538a714e29c0a714e29c538a714e99d853b6db6db6db9d9eb52f91c424cc02199c99c19c99c19c1bc19c19c99c19c99c19c1bc1bc033833833933833933833833833933833933833853833933853c9a60a783419c19c99c29e417033913833853c23833833c27923853c23b6db6db6db6e7712d53a5f23884a1c0b3e4e24e24e24e24e24e84e24e24e24e24e049c49c49d3824e24e24e24e24e5c12712736093a13c43893893c43b6db6db6db6e75aa74be471a8849dc0752cf2658b386f930c1bcb39672cf1558b386f0df241a46f16792fd25da457486e0de59e2796789f13c37c4f4cdd13d16f18ce6db6db6db73b896a5f23884a1807d3386f0ce19cb38672ce19c338670ce19c53c98e0cf23f8538a7868670ce49c338a748e19c33a66628e29cc6336db6db6dc61ceb52f91c424ec038b2724e49c12724e49d70939274cbc49c93b6db6db6db9d6a5f23910424cc01d99c378670ce19c3386f0ce19c3386714e19c53c96e14f0d0ce1bc339270cf11e238670de19e27c4714f11db6db6db6e1ce25a97c8e2127601b9
def u52 := o5 W D9 8 0x670de19c378670ce19c3386714f27d833c9e614e29e1a19c3786724e19c27a470ce1bc33a6be48e29cc7b36db6db6dc621cb52f91c424ec03752724e09392724e49c749392724e49d35b12724edb6db6db70e5a97c8e44109330081670670670e833833c9e60670670670670670e833833b0a7014e0ce14e14f1fb819e0c4511a0ce0ce9ab8c7736db6db6db713872d53a5f238849dc074738671d0ce19c338a714e053867860674d4c6399b6db6db6e31135a97c8e21266010293893893893b127024e24e24e24e24e24e1d1271270e893893893893a69e624e24edb6db6db6dc396a9d2f91c7e212770180b3c9960de1be4e71672ce5bcb39672ce1bc3796734f2718d3c90e34e4be44706f2ce4bcb39a78e1c1bca7a69629e69cc6f36db6db6dc15ceb52f91c4250c03df9c378670de19c378670de19c338670de19c338670ce4d14e19c53c9be14f0d0ce1bc339270ce13e238670de19d34744714e6359b6db6db6e1d055a97c8e21276020193c9be24e49c9382f24e49d93b27049c93a2f24e49d1392764ec9d7493927936c49c93a2f44e49c93c70624ea1d34328724ec9d4392764ea1db6db6db6dceb52f91c7821276022c
def b96 := o5 W D9 8 0x24e24e24e24e24e84e24e24e24e24e24e049c49c49c3a24e24e24e24e9c1271270e893893a7049d09c49c49e21e21c49c49e21db6db6db6db872d51e5f238b0424ee041b27127127127227127127127024e24e24e24e1d1271271272e09389397049c49c49c89c49e21e21c49c49e21db6db6db6db73b7d6a5f238b0424ee03a94e14e1d0a70a70a70a70a70a72e05385397029c29c29c89c29c89c29c29c29d3814e14e14e14e14e029c29e11c29c29e11e11c29db6db6db6db73b156a8f2f91c424ee04312789449c49d49c49d49c49e23c49d23c49c49d21c49c49d0bd09d0bc49c49c49d0bc49c49d49c49d49c49d09c49d49d49d3a24ea4e24f11e24e91e24e85e84e85e24e24f10e24e90e91e90e24e90e24ea4e90e91edb6db6db6db9d6a9d2f91c50212870319942d281937a6f93ac9be4d7499e92ac9bd37c946927c9be2b326f923d23ba467489e90bc9be41f48064df1cb937c71e8e2d1aba05326de499c8bb8c8736db6db6db9d6a9d2f91c4252c04979d837806706f06f932c0ce0de0ce0de0df273819c1bc19c1bc19c1bc19c1bc19c1bc19c1bc19c1bc19c19c19c1bc19c19c8d0a7941c0cf245829e473053c1a0ce0de0ce14f1ff819c89c19c1bc13c9506706f0a745413c19c1bc19d36b02785399066db6db6db6e1ce75aa74be471094381c349c49c49c49d89381271271271274e09389389389389397049c49c49d36731271276db6db6db6dceb54e97c8e3f1093b80c06f93fc1bc37c9860df25383786f0de1bc37c55e0df27ba4ef48c6912c1be42b06f906d1fd837c4f0df13e2786f8d4d13d36344f45cc63f9b6db6db6e1cb54e97c8e21286021f
def m51 := o5 W D9 8 0x1be53b233a33a37a33a37a33ca6e06f47519d1bd19d1bd19e52f037ca5646746706f06f46746f46746f46746f46746f4a74a742f949c0de8ce8de94f291919d1bd29e513233a17a33a53c27837a27b274227a6ee44f4a7322cdb6db6db6db9d6a9d4797c8e212970339ce0de0ce0de0ce0de0ce0de0de9d06706f06706f06706f06706f06706706706706706f06706f06706f06706f0670a70a783419c1bc19c1bc29e51f033837853c27833a13833c23c23833837c23b84f00cf09f08e14f08edb6db6db6dc396a9d4797c8e21287032cce4ce0ce4ce0ce0de0ce0ce4ce0ce4ce0ce4ce0ce0de0ce0ce0ce4ce0ce4ce0ce0ce0ce4ce0ce4ce0ce14e0ce4ce14f299829e0d0670672670a784f0672270670a784706706726724784f06784f2470a78476db6db6db6dcee25aa3cbe47109438182c9c49c49c49c49c49d09c49c49c49c49c093893893a7049c49c49c49c49cb824e24e5c1274271278878871271278876db6db6db6dceb54797c8e351093b80f66726706726706706f0670672670672670672672678dfc0ce4ce4ce5d06726706706f06f00ce0ce0ce4ce0ce4ce0ce0ce0ce4ce0ce4ce0ce14e0ce4ce14f09e14f06833833933853ca360672270670a7067267247709e211c19c19e13c91c29e11db6db6db6db73b7d6a9d2f91c4250e06f59c1bc19c19c1bc19c19c1bc19c19c1bc1bd3a0ce0de0ce0ce0ce0ce0ce0de0ce0ce0de0ce0de0ce14e14f0683383385395814f069594d06706f0678470670a784706744744f06706f06744f4470a74476db6db6db6dceb54ea28be4710943817b6706706742f06706722f06722f06722f06722f06742f06742f06722f06722f06722f06722f06742f06742f06706706722742706706722f22722f06722f22722f067067067847847067847781e109f03e11db6db6db6db73b496a9d4797c4250e05fd27947c24e24ea4e24ea4e24f28d849ccc12712788712712742f42742f12752712712742f127127527527024ea4e24e84e24ea4ea4e9d127527127945c24e4e093a93a9397449d49d49cba24e85e84e85e24e24f10e24e24ea4e90e66243a6e648712752748712752748783ccdb6db6db6db9d6a8f2f91c582128703d5
def o54 := o5 W D9 8 0x247123d28247123891d891c091c48e247123cab6123891c48e1a891d20e247288250091d20ed20e247123891d4c123891c48e66091d20e907a3048e247123958247123891cac123891c9c6db6db6db6db73ad51e5f238dc421628802d6a38a3cd051c51c51d8a381471470d051d21d8a3b1474871471476db6db6db6dceca4797c8e210b13b80a2ef8ec674ce9bd33a678de99d33a678cf19d33a6f4cea9d53ca7c6c674ce99d37a678ce99d27c4f8ce99d37a6749e9c5933aa7326cdb6db6db6ec5aa3cbe471094301046f8ea674ce9bd33a678df19d33a678cf19d33a6f4cea9d53ca7c6c674ce99d37a678ce99d53c4f8ce99d37c6749e9c3933aa7325cdb6db6db6e75aa68be471094301046f8ea674ce9bd33c678de99d33a678cf19d33a6f4cea9d53ca7c6c674ce99d37a678ce1bd27c4f66c670df1a1933a4f009d19d17b19266db6db6db73ad51e6d23884a1808664f26093893a93893893c93893893893c13893893a17893893a93893a93893c93893c93893a93893a93a9397449d0bd09d0bc49d49c49d49c49e49c49e49c49d49c49d49d49cba24e85e84e85e24e24f20e24e24ea4e24e81e9c1909c49d49d41c3e7093a93a83991e6db6db6db6dceb54797ca0471094381ddef8ea674ce9bd33a678de99d33a678cf19d33a6f4cea9d53ca7c6c674ce99d37a678ce99d53c4f8ce99d37a6749e9bf933aa7950cdb6db6db6e75aa3cbe5010943010444890f10e90ea0f20e90e90f10e90e90e90e9bd941d84874874e243c43a43a43a4397121d21d21c3a90edb6db6db6db9d6a8f2f940421827701c3
def u48 := o5 W D9 8 0xc718f6831c638c728e51c0c78a2726327c31ca38c76db6db6db8b44cbe4710858998043a47247648e091c91c91c6a48e09e48e48e9c79a4848e48e09e48e48e48e48e48e9c6db6db6db6e1c8f2f91c7e210b13b80bfe3867863863867867cd431c31c33c31c31c31c31c31c31c51e573063cac614714785431c31c31c31c33ca1c31ca1d21cd42d006394786398394386386786797431c33c31c33c33cba18e19e18e19e19e3d0c70cf1471b21596863867b6db6db6db70273ad4be4710858a1c0d5647247ca12392382472472479a123923cade507310940a0ec0ea0e48e48ecc247507507a61239239239b091c91c91cd848edb6db6db6db9d6a5f238ec421627701fea3947b428e51c1471a28760e51d4394728edb6db6db6e76717c8e210b1330078e3831c18e0c7959c0c7063831d34063831e563031c18e0c7063831d851c051c18e0c7283941c95063894068018e40f283831c18e56031c18e4e031c18e56031c18e0c71b018e0c7063c980c70a3851c5c063b6db6db6db6dbe5ceb54797c8e210b144018a63863863863863863ad031c31c31d863863863c83c83a5431e03e41c31c31c31d3818e18e28e18edb6db6db6dc39f28f2f91c421627701afc70c79a0638638638a38a381470c730715034041e60e18e18e6c0c70c70c736063863863cb031c51c51c7818edb6db6db6dc09f2b52f91c421627701d8
def t57 := o5 W D9 8 0x236b3966c0e1280e038165736db6dbb9ceb54797c8e321093c0063c6c6594cdb6db7cbb96a8f2f8c8424ce00fd9f2c9a35963d18e19f2bba31e31e33e31c33e31e31e31e31e33e31e56b4abe947c5631e31e31e33e31e31c33d23e23d954d4067c6ae8c748f4e9d18e8c38caf06793b1acaae8c78cf8c78cf8cf954d18f19f18f19f19f2a7a31e33e51e54b62b2a3a31e33db6db6db6db73ad51e5f238842c52e07398e19e18e18e19e19eb50c70cf0c70c70c70cf0c70cf0c70cf0c70c71470c7959c28eaa063863867863863863867c43863867c43c47863867863863c47863c83c43863867863b0cf018e19e18e18e19e18e28f0a863867b6db6db6db70e73a3cbe4710858a1c0caf3e58b4c719f31e63ccf98f2c1a57b4c798f33e63cc719f23c67c6a698f23d3a34c7460c655a63ccf98f31e67cc7a8f9598f33db6db6db6e1c8f2f91c421628601fec719e31c678c718e31ca3cb0e18f2bf8a38c718e31c67a8718e23c63a73e18e8bf8ca70c719e31ca3c54638cf6db6db6db8b438be47108589d8072a4748e123a47b409e9cd868a409e91d23a4748edb6db6db70e2f91c86210b133007fe3863863ad031c31e57f063863863ad031c31d8a380c70c7851244a863863a72e328c18e18e28e18edb6db6db6dc4e1c8f2f91c421627701b7
def s20 := o5 W D9 8 0x38540e096cc13d336db6df2f160ad4be4710933804dd82c2604f3cdb6db78b056a5f238ec424ce01152496cd41c39245c90f21e43c8790f21e43a796a0f21e43b6db6db6dbc56a5f238c8424cc02413c736db6f978ad4be321092b003153874538a78a8a714e29c53c4f24f11e238a714e29c5382c614f8514e29c938a714f11e23c4f88f13e238a788edb6db6db6e76a2d4be471093b00e64f02783a04f02792a04f027813cac027813c09e4a813c09e04f8e1c04f027813c09e2e013c09e04f027813c09e04f40b2d3a5a302c967d01409e04f0278027813c013c09e04f598cdb6db6db6db6ee73b056a8f2f91c4251005853038502c251140b2f9b6db6dcec15aa3cbe471c0849e002ce140b01c8ddc0e0966c02cb66db6db7cbb982b54797c8e2127800ca
def G85 := o5 W D9 8 0xb0a40b04ba696fc1604fccdb6db6f973b056a5f238a0424f00187304c132241325cb04fbcdb6db6e760ad4be471b8a0424f00179224ba6a070b24456483c83c83c83c83cb8e9125b7483c83c83c8382c69079079074fad40f20f20f20edb6db6db6db9d6a5f238c8502127701bd96cc1c4f9cdb6db7cb9d6a5f190a0424ce010f3c13c3a09e09e09e1d04f04f36027827827827827827827827cb9696fc8a0592e3a0504f04f04f04f04f009e09e9f19b6db6db6db78b9d82b52f91c424ee03e1c8a0b027be6db6db9d82b52f91c7621267008996cc1c0e0713db36db6de2e75a97c8e3210933804ccf0ec4789e13e2b11e23c4788f13e23c4f88f11e5bf4b7690e4d88f2dba43e1623c4788e13e23c4789f13c44789f13d3d744790f11db6db6db6de2c15a97c8e21276020f
def G99 := o5 W D9 8 0x388a03820791497bc0e30886448140b36db6dc4dced260ad51e5f1093c0073e0e038c2038140736db6db9da4c760ad51e5f1093c00544be697bcc0ec0e4d60720f20f07040b303907b03b03b03b03cbce6076070c0ec0ea019b6db6db6db8139da4c15a97c424ee0315140e07027fe6db6db9da4c960ad4be21267008d8a00e080e8a04fecdb6db89c09a4c15a97c424ce013f3211e11d88525e7423c23c23e03e03c2908f08e211f01f01ccadb6db6db6db9da4c15aa3cbe182770141b001a36db6e04e7693056a5f0c133803ac785b10f11e11f12c43c43c43c43c47c43c47c43c43cbbe976d20e46c43cbae907c1621e21e21c23e5cf44b2e1a21e21e23e23e5af443c47c43c47c43c43c47c43847c43c43c47c47888788f88f4fdd10f20f10f10f11f10edb6db6db6db9d82b52f91c50212870337
def Z52 := o5 W D9 8 0x8a0700b0284e6db6dc4e04c15a97c8e212670090e0704f707004f36db6e04e75cad4be4710933804af2281c0a119b6db6e7693056a5f1d88499c02262801c1301c13ec114983c0e058141f36db6dbe5ced260ad51e5f1093c0073c500704f707028366db6dc09f2d260ad4be21267009fc2c0701c610282e6db6db73b4982b54797c6e2127800a889e2422722788722722722726913c43c439139138b489c89c89dc43e03e03a8268878876db6db6db6dced25aa3cbe321093b80c8cbfe97ec81e46c23e07c2389b08e209903f05847c0797dd08f08f08f81f08f81f81f21ba11f03e11f03e11f01f01f01f01f01f03e11f03f01e11f01f03e11d03e11e11e11e5eb423e07e078847c0f847c07c0fc0f503d08edb6db6db6db9da4c15aa3cbe212870333
def S99 := o5 W D9 8 0x50fcdb6dc25f2b52f8c8424ac00c59c378670ce99c338674ce19c338670ce19c33a670ce19c538a7268670ce29c16306744e19c53c470ce19d33a470cf13d238a788edb6db6db6e75aa88be471093b01034c6698bc0b210f08784391b087843cc56849313a10f087843a2b087843c8ae843c21e01f00f807c21e01f309a60b421e10e26c21e10f303a10f0871087843c21d85807c03e10f087843aa90878438843c03e01ea1da10f0876db6db6db6db73b4982b54797c8e212880347e2280e22930f81c45009886050dcdb6db71373b056a8f2f91c424f001b760588a0581146143336db6db9d8ec15aa3cbe471093c005972140ec23c2930da11e11cb908f08f08f08f08e27da21e21d3908f10f08f08f08f08f08f08f08f08e0299b6db6db6db6e75cad51e5f238849dc07266234c3e0b02c986d30ba60f0381600d0285e6db6db8139da4c15a97c8e2127800fe8a0b007028566db6db9d92c15a97c8e212670090
def j84 := o5 W D9 8 0x41707145b36db6e04f65a97c8e3210933804244932ba21e21e653483c43c43c43c43c4397221e21e21e21e21e21d45738878876db6db6db6decb54797c8e321093b80bc4c7e514cdb6db84bd96a5f238c8424ce00fd31f944f36db6df2f65aa3cbe3210933803f670de19c33a670ce19d338670ce19c338670ce99c3386714e29c9a19c338674ce29d1386748f11c338674ce19d23c4f48e29e23b6db6db6dbd96a8f2f91c424ec0405124c8e887887990d20f10e0e4489c887887887887887887887887512ce21e21db6db6db6db73ad5445f238c8424ee02e931f838a239b6db70973ad4be471908499c021e63f28866db6dbe5ceb55117c6421267007e
def T15 := o5 W D9 8 0x133d948336db6df2e76fad4be3210933803f51fcdb6dc59f2b52f8c8424ac00c5337a05f36db6dfaf95aa3cbe3210933803f4cde816cdb6db7cb9d6aab2f8c8424ce00fd02b9b6db85be56a5f19084958018e667098260581628ce6db6db73ad51e5f238dc642127800b2e07146336db6dceb55217c8e3210933803ecc8e997c20da6530380e28be6db6db7b39d6a8f2f91c642127800cb
def a88 := o5 W D9 8 0x24934d84ba60701c528cdb6db6f973ad51e5f238c8424f001732401c527cdb6db813e56a5f238c8424ce010919349a68f4d169a1d341a67f4cee99cd329989f6990ce59b46ce819cb35949b0a8db6db6db6dbe5ceb54797c6421277017d99eca4b9b6db70e7cad51e5f1908499c01fa5b329266db6dbe5ceb54697c6421267007ea479b6db7027cb9d6a5f1908499c01ba9166db6dc09f2b54797c6421267006e96cd33d899337a63f0b04f746c6818cb3394870d1b6db6db6e04f95a97c64212660108
def E43 := o5 W D9 8 0x1357a6bb4d469add345a69b4d061301c991c5c1301c997c5c0b261b0380e0391b5a0772cde536cc54151b6db6db6db8139d6a5f238c8424ee038130381c0e29ae6db6dc3a04b52f91c642126700919213058a699b6db6e75a97c8e3b1908499c022a6af44910f33fa21e41c1c890b910f10f10e5c887887887887887887887887533ce21e21db6db6db6db73b7d6a5f238c8424ee032b33d8381c532cdb6db8b39d6a5f238c8424ce012135184cee0708c0701c81ccdb6db6fd73ad51e5f238c8424f00189124d4688799cd01f01e0e4489c8878878878878872e443c43c43c43c43c43c0de710f10edb6db6db6db9d6aab2f91c6421277019599bc1c0e40d66db6dc2dceb52f91c64212670090
def F13 := o5 W D9 8 0x53ecdb6dc61f2b52f8c8424ac00c536ba6d3443cd869afd10f10f359a21e6ab407c43c43c43cd4e8879a7d34ba66b483cc0e887907887975d01f01f33189c996d327a21cac88798ad10e8e443939325a63b44393910e4e4439392cfa21e21e21e21e36f443c43c0f659cca7ba21e41dc43c43a2b10f0799b6db6db6db73ad51e5f238c84250e0779357a6bb11934981c0b01c0b01c0711453ccdb6db70e73ad51e5f238c8424f001f1367a21e21e6cb483c43c438391207621e21e21e21d3910f10e1d88788788788788788788788753bce21e21db6db6db6db872d51e5f238c8424ee03a13638381c0e29d66db6dc5a1cb52f91c642126700999b1ca739b6db713872d51e5f1908499c01fa9c66db6e2d135a97c642125600629a1c0e1180e0380e29be6db6db8139d6a8f2f91c642127800bc
def w89 := o5 W D9 8 0x9bcce6eb0380e2a366db6db8839d6a8f2f91c642127800b09bcd3739a290a0545cdb6db70273b056a5f238c8424f00167379a248879b8d10f20e0e4485c887887887887887887887544ce21e21db6db6db6db73b896a5f238c8424ee02b936f838a879b6db71873ad4be471908499c021f9bad373a6e30542cdb6db6f973b056a8f2f8c8424f0015b36f950736db6e20f95aa3cbe3210933803f4dbe0a819b6db7027cb056a5f1908499c02066df29fe6db6dbe5cee25a97c6421267007e
def E10 := o5 W D9 8 0x10a05816228160451a18153736db6db9d94c15aa3cbe471093c00654c0c2c0b02a666db6db73b056aa42f91c6e21278009f9e09e09f08f08f08e5c8478478478478470542c999d824b96847847108f08f08ea979b6db6db6db73b056aa42f91c424ee030f00f02a0b210f09270f421e10f08745610f0879c1d087843c03e01f00f843c03db843b843c21e10f0871087807c03d52b36db6db6db6db73b5d82b54797c8e2128802098a05938598549cdb6db70273b5d82b52f91c424f0014752336db6dced760ad4be3b10933803753853853853853853a5429c29c29c49d853853a7029e21e03db6db6db6db6e77135d6a5f238849dc04f66ff421e124df6843c21e6f7421e10f087843c21e6ef3883b883c21c0ac2485610f087843c21e10e8ac21e10f087843c21c421e10f087547ce10f0876db6db6db6db73b056a8f2f91c64212880262
def o40 := o5 W D9 8 0x1140e099bc208736db6e16f960ad4be4710933804b4c09939ba7334e5e0992378264e56218432727304a184c7335a60b4bb6428132723214098564e3e42885271b4e2e4288510a0a40982373410659dcaab9a14428db6db6db6db6e760ad51e5f238dc4251005053030b02c08a0554cdb6db70e60ad51e5f238dc424f001593030b02c0aa79b6db6e04e760ad4be471b8849e0027f4502c0b02a966db6db73b8982b52f91c6e21278009e981a2816058154736db6db9dbec15a97c8e371093c0054cc0c2c0b114103f9b6db6dcec15aaacbe471b8849e002a69c29c29c29c29c29cb814e14e14e44e14e14e14e14e14e14f08e14f08edb6db6db6db9daab54797c8e21277015e
def S63 := o5 W D9 8 0x1503804172b0e6db6dc09f2bc5a97c8e2126700918a4eae070540704ea69b8c158336db6dbe5cee260ad4be471093c006ac504dbe0abf9b6db7187cb056a5f2388499c023781c0abd9b6db6f973b056a5f1a88499c0202293a581c1501c0704cfe0abb9b6db6df2e76fb056a5f238849e00342281c133d82ae66db6dc59f2c15a97c8e2126700968501c9cfc0e0133b8411e6db6db7ebe582b54797c8e2127800c0e1280e22939f81c1339841166db6db7cb9d82b55597c8e2127800cc
def W29 := o5 W D9 8 0x1c15275f038041b2b466db6db7cb9d78b54797c8e2127800b58502c9d5c0e09bac159f36db6dc41f2c15aa3cbe471093c005ee70674e033833833c8fe0670670670670a70a7014e0ce16033833acfe32dcdb6db6db6dc41f2b54797c8e2127701678501c0711445274b2280e09a4c159b36db6dc39f2c15aa3cbe471093c0072f0940725bf038268f0565cdb6db6f973b056a8d2f91c424f0018550701c1501c0b284134582b266db6db813e5cec15a97c8e2127800d18501c00e03826870563cdb6db7027cb056a8f2f91c424f00177596fd1507275748fe1301c9d7d3a5a61f4e7e1304c610150164dce9a6d341a60f46ee0b01c1049967b2b1632ccdb6db6db6dc09f2c15a97c8e2127701dd
def g45 := o5 W D9 8 0x223a2397111c13c13c13d11d11d11d11e79b4e960b26af50888e88e88e88e111d11d5ef36db6db6db71673b056a5f238849dc064391416057acdb6db73b056a5f2390c424ce011308e84727108e84723409e04f423a11c09e847423cf16423a11d08e84717108e847604f0847423a11d08f3c9a74702c9aad41108e847423a11d08e108e847423c1566db6db6db6db7eb9d82b54797c8e2128802919802c8502c2311410539b6db6dcec15aa3cbe471c8849e002ea783b08f09e09f0ac23c23cf1684784784f84f8aad08f09f08f09f08f08f08f08f09f08f09f08f08f3a1a72740791b08f353a03f0584784784784f84784704f84784784f84f108f09f08f08f09f09f051a11e03e11db6db6db6db73b056aab2f91c4250e063b11d11cb888e09e09e88e09e88e88f3c3a73f059351a84447447447088e88f04f9b6db6db6db85b9d82b52f91c424ee02f1c8a0b041366db6db9d82b52f91c7a212670089e20523677f2144540e4ef69ddc0b26332149dcc85276f21445676b4ece9d8d3ad80e49060393a790a2149d1c230464e86605402c9bbd34fa6974c26977c8150a4b4609807046f6825cb4195a719766db6db6db6db7cb9d82b54797c8e2128802f8
def A16 := o5 W D9 8 0xe45058160b36db6e1cc15a97c8e3b109338044d38a714e29c538a788f11db6db6db6dced65a97c8e2126600bb8a0b00702c0e6db6db9d9cc15a97c8e2126700908479ebd08e09e0ec23c27827c2b08f08f08f08f09f08f08f09f08f09f08f08f3ada72f423c23cf4e8879c1d08f37ba21f0584784784704f84784784f84f108f09f09eb01a11e21e11db6db6db6db73b8982b52f91c4250e05773c13c13d11d11d11d11e7ab4eae0b26f350888e88e111d11d5ff36db6db6db71873b056a5f238849dc051f91416057ecdb6db73b056a5f23910424ce01133221e248878879d4d20f20e5c887907056248ac43c43a5621e21e21e21e21c443c43abee9078876db6db6db6dcec15a97c8e351093b80d7423cf3e84704f07611e13e11e13e13e37f423c27827c2b08f08f08f08f09f08f08f09f08f09f08f08f3a7a72b423c23c27c43a3ce8479acd10f82c23c23c23827c23c23c27c23c27c23c27c27884784f84f57cd08f10f08edb6db6db6db9dbec15a97c8e212870333
def T88 := o5 W D9 8 0x1140e09b1c162b36db6e2d1360ad4be4710933804b4c0c2c0b1144502c4e6db6db873056a8f2f91c7e2127800b384742393884742391a04f027a11d08e04f027813c211d08e2e211d08e2e211d08e847423a11d08e847423a11e7d34ece059361a82211c09e847423a11d08e108e847423a11d62336db6db6db6dc09cec15aa3cbe4710944015ecc1300582140b08c451140b0f9b6db6dcec15aa3cbe471d8849e00346238b93d7a4cb22389a09e0e8278d888f3cf911c13e7cb223a23cf1644744704f44717111c1d4474474479f1d3e1a76b4ec69ccd38784d9bed35fa6274bee44744704f4478e1c88e09e09e88e56138111e0b32d16586c88e8c78cbf36db6db6db70273b056a5f23884a1c0d4211c13c13c13e11e11c3b08f08f08f08f08f08f30fa7bf05935db0484704f847847847108f08eb0b9b6db6db6db8740982b52f91c424ee036b308c1820580a858260584cdb6db70273b056a5f238ec424f00189304c9efc461188a04a270b0985c9add30b81596ed154504c9eec464f6e45064130415e5a1cb07918b228db6db6db6db9d82b52f91c762127701c5
def y81 := o5 W D9 8 0x24e24e24e24e24e24e049c49c49c49d3824e24e24e24e24e5c1271274271275a3cc49c946db6db6db6dceb54797c8e401093b80c9d3c2a14e14f09e14e54e14e54e14e14e54e54e5d0a72a70a784f0a72270a722722f0a72a72472270a722f2270a70a70a72a70a72a70a722f0a70a70a72a70a722724724f0a724724f0a72a78472470a72a722724724f2270a72476db6db6db6dceba5aa3cbe471094381a44f02783a04f027a2a04f02783a04f027a2ac09e009e04f9e7c04f027813e7cb013c09e04f07409e04f027813c09e04f027813c09f319a7f34ee69cdc0b26d7405027813c09e04f027a1a04f027813c09e009e04f027ac866db6db6db6db8739d82b54797c8e21288033f981c28160588a058fcdb6db6e760ad51e5f238fc424f001673c1d84784f8479fad08f08f09f09f261a11e13e11e13e11e11e11e11e13e11e13e11e11e11e13e11e7e34fb688747ad08f369a21f0584784f84784784f84784704f84784f84784f84f108f09f08f08f09f09eb1da11e21e11db6db6db6db873056a8f2f91c4250e067911d11c3a88e09e09e88e88e88e88f3f3a7df059367a8444744744704f447447088e88eb1b9b6db6db6db8b43982b52f91c424ee0339c8a0b02c666db6dc3982b52f91c86212670089e2280e2293ef81c4504d964302c5e6db6db89c3982b54797c8e2127800e0
def J52 := o5 W D9 8 0x19c3386745e19c3392f0ce19c3392f0ce8bc339270ce19c93a2724e19c9786721e19c33c4792c4744e19c9786744f83c93b6db6db6db9da4b5479c8424ec03d927a05c24e24ea4e24e24f409849c49c49c0bd09c49d0bc49c49d49c49d49c49d0bc49d1c1275271275275272e893a17a13a17893893b12742f12712712752712742712752712790750712752712740f5a6c84e24ea4ea0e4a893a8399966db6db6db6dceb54797ca8471094381b149c49c49c49c49c49c49c49d3824e24e24e9c127427624e24e24e24f20e24f01e24f20f20edb6db6db6dc396a8f2f9508e21277019b9389389389389389389389397049c49c49c89d893893893893c07893c83c83b6db6db6db6e76fad4be54238849dc05ba80b500684f9fed3fba7ef427cfae9f3d09f09f3d9a537499e84f27613e7a3427cf2e84f84f8b1d09e8ec27c27c27cf1e84f9e0d39da71323de9c0d36da6374c0684f84f84f978d09f09f2d5a13e13d4d474427c71684f84f82dcb4b964f427a326331cdb6db6db6db9d82b54797c8e21297038e9e04f45409e04f027cf5e027813c09e04f07409e04f027813c09e04f027a05a01d3bd8164dfe80a04f027813c09e009e04f027ac966db6db6db6db8839d82b54797c8e21288022c981c28162288a0591cdb6db6e760ad51e5f23900424f001679c1bc19c19c1bc1be4cb03383783383783383383783383383783383783383383383383383783383391a14f3ff819e777053853c1a0ce0ce0ce0de14e44e0ce09e8a827833837833837833827ad2604f0a7330cdb6db6db6dc41ceb54797c8e21287030d
def B95 := o5 W D9 8 0x5385397029c29c29c3a14e14e14e14ec29c29c0bc0bc29c29c29c29c29c29c29c13c13c13c13c13db6db6db6db8139d7cb52f91c424ee03654789451c51d51c51c51e23c51d11c51d21d11c51d13d11c51c51c51d13c51c51c51d51c51d11d21da47888748714754744748748f44714748714788f14754744744f44f2e8a3aa38a3aa38a3aa3b6db6db6db6e75aa70be4710864a1c0b8f7c7533a674de99d33c6f4ce99d33c678ce99d37a6754ea9e53e3633a6754f419933c674cea9e27c674ce9bd17a4f5a8c99d5399a66db6db6db73ad5385f23884a1808324f4c24e49c93c2724e49d9392724f49c9392744e49d93b275d24e49e9392724e8bd1392724f21c93a875a7c89c93b2750e49d93a276db6db6db73ad4be47158849d808428f128a38a3aa38a38a3c478a3a238a3a43a238a3a27a238a38a38a3a278a38a38a3aa38a3a23a43b48f110e90e28ea8e88e90e91e88e28e90e28f11e28ea8e28ea8ea8e5d1475471475471475476db6db6db6dceb5479c88e210c9438171efa09c99d33a6f4ce99e8232674ce99c3786f4ce9bd33aa754e8be81f06f4ce99d37a6745e93d53c4f49e99d37a6749e013917aa7333cdb6db6db6e75aa3ce44710943010c670de19c3386f0ce19c338670ce1bc3386f0ce29c538a7868670de19c3386f0ce0bc53c4788e19e278670de19c33c4f88e29e23b6db6db6dc396a8f3911c424ec04059cb38670ce1bc338670ce19cb38670ce19c538a70ce19c378a7868670ce49ca38a70ce59c33c470ce19e2794714f11db6db6db6dcedf5a9c88e2127601e1
def e13 := o5 W D9 8 0xa3d0b614714789451c91c51c51e23c91ca1e21c51c51c51c51e23c51f05147147247287712814788f28788788728788f28714788714788f88f4e8a3c478a3c478a3c47923c47c47d04614788f147a04c28e9636db6db6db6e76fad4be4710864a1c0c2a8e28e48e28e28e28e28e28eca1c1438a38a39239238f051c51c51db6db6db6db8b39d6a5f23884324ee029b4789451c51d13c51c51e23c51d11c51d21d11c51c51c51d13c51c51c51d13c51d11d21da47888748714744f44748748f44714748714788f14744f14744f44f2e8a3a27a23a27a2797451d13c51d13c51d13db6db6db6db73ad5565f238843250e06098e18e18f82863863927863863863927863e07863923863863923e03923863927923907b254063c43c8b10f10e18e49e48f80f81e48e18e49e18e49e18f81e18e49e18e49e49ecd0c724f24724f24fa07c18e49edb6db6db6db9da4b54797c4219287031191e4524744724750744724724724744f247247447247647647a12c48e48f21e48e48e89e88ea0ed43c483a83a83a87a23923a83923b23a23923c87923b23a23a27a279b491d91c91d91c91d91c91d91d91cba48ec8edb6db6db6db9d6a5f238a042192870320a3c94a394748ea1d2394728e51d2794728e91ca3b4748f21d43a8751e91ca3a8728f23ca3b4748e93d279e94768e51da394768edb6db6db6f15a97c8e210c93b0100d1e2514714754714714788f14714744748788714744f14714714714744f14714714754714714788748714754714748748f48714714714788f14714754714744744f1471475471476db6db6db6ddcb54797c8e210c94381585383b0ac7429e13c29e150a7614f41f829c29e13e13d3a14f09e14f09e14e05e14f08f09f08f09f08f08e14f09f08e14e14e14e46853a5814f82853c27853853c27853817827c2a14f08f09f08f09f08f08f09e14f09f08f08f09f08e14f08edb6db6db6db9d7cb54797c8e21287036f
def f56 := o5 W D9 8 0xce0ce5c06706706791fc0ce0ce0ce0ce14e14e019c29e0c0b0033ad5e336cdb6db6db6dbe5dcdf5a97c8e212770168ce25e0ce25e0ce25e0ce0ce45e0ce45e0ce45e0ce0ce25e25f223819c4bc19c4bc19c19c19c4bc19c8bc19c19c4bc49c4bc19c49c19c49c89c19c19c4bc19c43d89a019c43c83c19c19c4bc19c43d6ab087b6db6db6db6ee73b496a8f2f884a1c0c0a87350de547547a19ca8f11f42f951d13d51e23d13d13e857227aa3aa3a27d0a688f547547a13c89e89e91ee847088f48f5478e3c89e91eb53913d51ccd7447d08654727551c9da0ed41b951c9d44f27682f505654727551e81b2a38abe6db6db6db6dceb54797c8e210c94b81afe14761470a3d0b60a3851c28f431828e147027813c09e1470a3851c28e1470a3851c28e147047823d823c023c28e08f0a3851db0a3851c1d0a3813c09e0e851c28e1476db6db6db6db8739d6a8f2f91c4219288029ba3d0d614714788f14704f04f88788714788f887147147147c1451e23c51c51e23c51c13c23e2588788788788f14788f88788788f88714788714788f14788f6051e23e23d3a28f11f10f11f11f413851e23c51e8170a3a58db6db6db6dc396a8f2f91c42192870330a38278278a38a38a38a38a38478478478a38a3b009e09e1d1471471476db6db6db6e2d0e5a97c8e210c93b80acd1e85b0a38a3d0c614714724f24724714734728724714714734714734714714724f147147247147347247287651e023ca1ca1ca3c91c51ca1c51e83f0a39a39239279278f451cd1c51cd1c51cd1db6db6db6db8139d6a5f238843250e05c54714714714704f14714714714714708f14708f08f1471476013c13c3a28e28e28edb6db6db6dc3a04b52f91c4219277017d
def L54 := o5 W D9 8 0x6fa00c0de8e837d13606f26726f26f93ac4ce4de4ce4de4ce4cf44b899c99c9bc99c9bc99c99c1bc1bc99c9bc99ca9d1f3153d1262a7a20c54e45f43d81bc99c99c9bc8bc8bc93dd08e12d581bc99c9bc99c93d6cf12795399d66db6db6db6ddce75aa3cbe471094b81a26706f06706f06f4e833837833837837a7419c1bc19c19c1bc1be4e703383783383783383383383383783383783383383383783383391a14e0ce86853d11e0a783419c1bc19c19c1bc29c89c19c13d92a013c19c1bc19c1bc19c13d6cb02785399ce6db6db6db6e1cee5aa3cbe471094381c067167167932c0ce2ce0ce2ce0ce0ce0de0ce0de0ce0de0ce0ce2ce0ce2ce0ce0ce0ce2ce0ce0ce0ce0ce86853d116067a1fc14e0ce0ce0de14f068338538938a3b4540338b38338278338a3ad8e1470a7338cdb6db6db6dbb9cedf5a97c8e21287030793d11e127127527127127a22c24e24e84e05e24e24e85e24e24ea4ea4e049c49d0bc49c49c49d49c49d09c49d49d49d3a24ea4e24f443849c9c1275275272e893a93893a17a13a17893a43cb4e1271275271274875b0c90e24ed21c49d49d21e0f336db6db6db6e75aa3cbe471c084a1c0e0a4e24e24e24e24e049c49c49c49c49c3a24e24e24e24e9c1271270e893893a13b1271275afcc49d146db6db6db6e1cb54797c8e381093b80dbc9c49c49c49c49c09389389389397049c49c49cb824e24e24e24e44e24eb5d9893a28db6db6db6db9dbeb52f91c70212770187a70a70e85385385385385397029c29c29c89c29c29c29c053853a7029c29c29c29c29c940a70a75adcdb6db6db6db73b2d6a8f2f91c424ee037f9c19ca9ca9d3a0ce45e0ce0cf3bb819c19c19ca9c19ca9ca9e487033833d0fe06706706706722f06706706706722f0670670a72a72a7014e45e0ce0ce0ce54e14e44e0ce50e6a15825a3033833953833907ad662870a7287337cdb6db6db6dbe5dcb54797c8e212870345
def o24 := o5 W D9 8 0x6783419c19d0bc19c19e0bc19c19c19c19c19c19c19d0bc19c19c19c19c19c19d0bc19d0bc19e09d09c19d0bc19c19c19e21e09c19d0bc19c19d0bd21c19d21d21d23d09db6db6db6db73ad51e81238904250e052d9c1bc19c1bc19c1bc19c1bc19c1bc1bcba0ce0de0ce0de0df45b819c1bc19c1bc19c19c1bc19c1bc19c1bc19c1bc19c19c19c1bc19c19c8bc29c8bc19c8bc29c8bc29c8bc19c19c19c1bc29c19c19c1bc89c8bc19c1bc89c8bc13c19c19c1bc19c13e0cb033853907b6db6db6db6ef73ad51e5f23884a1c0eef386f0ce1bc3386f0ce19c378670ce1bc338670ce19c3386714e4bc3392f14e29c9786714e19c3386f24e19c9384f0ce13e0c706714e43db6db6db6e04ef5a97c8e21276021edf1d8ce1be8af4678cf1be3386f8cf19e33c678df19d17a2f94f8d8cf29e33c6f45f19c37a2f89f19c37c7268cf13e0c346745e67b9b6db6db6ddeb54797c8e212860210ce1bc338670de19c3386f0ce19c338670ce19c5392f0ce4bc538a725e19c538670ce1bc9386724e13c3384f82fc19c5390f6db6db6db833bd6a5f238849d807cb7c7533a674de99d33c6f8ce99d33c678ce99d37a6745e8bd17e3633a678cf1bd33c674ce8be27c674ce9bd33a4f82ec99d1799e66db6db6db73ad53c5f23884a1808227c2b08e09f451a11e11e13e11c13e11e11e11e11e13e11c13c1d04f27211e13e11e13e11e13e13cbb08f09f08f09f09e013a11e13d03d03d03f0584740f84784f40f25611d03cac40f23413c13e11e13e11e11e13e11e11e13e11e13d03d03ccef36db6db6db6e75aa3cbe4823884a1c0e02782782782782797013c13c13c13c13c13c13c6a09e41e41e41e41e41e41e09e09e09e09e41edb6db6db6dc09ceb52f9208e2127701a2
def t67 := o5 W D9 8 0xc49c09391389389389389387449c49c49c3a24e24e24e24e24e24e24e24e24e24e24e24e09e24e24e09e09e0e36db6db6db70e73ad4be4b238849dc076a4e89e23c4724e1d24e49e2792789e49e27a2724e49c93e1493c4f24e89c93927055c49e23c4788f13e23c4f88e49e238f1b6db6db6e1cb52f92c8e2127601eea714e29f0a29c538a714e49f03c8714e4bc538a714e4bc53e0f14e29c9792714e29c53c872e48790f81f07c876db6db6db73b496a5f258849d8072b7c3b0ce8ce8de8ce8cf0de8ce8ce8de8ce8de8ce8df0cf0de8ce8de8ce8de8df467919d19e19e19d19d1bd19d0bd0bd0bf0d86746746746f42f4b68bf042f42f84f86746746f46746746f44fa32c89f06f90bd0bcd0336db6db6db6e75aa3d025f23884a5c0ca37c7533a674de99d33c6f4ce99d33c678ce99d37a6754ea9e53e3633a674ce9bd33c674cea9e27c674ce9bd33a4f836c99d5399fe6db6db6db73ad4fa5f23884a1808223e2548748748f48748788f48748748748788748748f487507487907c1621d21d21d23d21d03d21d21e21d21d21d23d21d21d23d23e0d7243a8393890e90e91e90e91f10f11e90e91e90e91e91e5d48748f48748f48f2ea43a47a8395890f0799b6db6db6db73ad51e5f238842450e06eb5f16c53857d1868a78a78af8a70af8a78a78a78a78af8a742f42f42fc3629d0be29e2bd0bc9da2fc02be8bb45b459a29e2be29e2be29e2be29e2be2be8ab453c57a17a17c47c53a17c72e8a788f834d14e85e67da23e8a7453c57b6db6db6db6e75aa3cbe4712084a5c0d2e9c2bc29c29c2bc29c29c2bc29c29c29c29c29c89c89c8bc89c8bc89c89c8bc29c89c8bc8bc05385785797429c2bc29c2bc2be8b7053857853857853857913917913913913847853847c19e0a722720f08fa28c14e15edb6db6db6dc09ceb52f91c48212870326
def v69 := o5 W D9 8 0xce0ce0ce9c067067a3ec0ce0ce0ce5c0670670670670670a70a7014e0ce14e0ce0ce8a033853833afee344cdb6db6db6dbe5cec45a97c8e2127701d0ce19c33ae0670ce19d70338670ce19c538a7029c338670ce940cebf98d0f36db6db6dc45f2b52f91c424cc02af27127960938938938938127127127127127127a3cc24e24e24e24e24e24e24ebf7849c49c49db6db6db6db73b116a5f238dc424ee03494e29e70538a714e29c0a714e29c538a714ebf5853b6db6db6db9d9cb52f91c424cc0219be3a99d33a6f4ce99e37c674ce99e33c6745e8bd17e3633a678cf1bd33c678de99d17c4f8ce99d37a6749f091933a2f342cdb6db6db6e75a9f8be471094300f944f12913913913a43c43913b13913b13913c47913a47913a17a13a17913913913a17913913a13913b13913b13913b13b13d1ce22762722788f22748f22742f42742f22722788748748748f487227487b1121da4786db6db6db6dceb52f92c8e2810943818c49e2a49c93a2748f11c93b2724ec9c93c4f24e93c93a2f44e8bc9392724e8bc9392744e49d9392764e49d23a4f88e91d23a4f48e49d23d91b6db6db6de2b52f92c8e212760223a37d46d993a2f64f13e27b272eb2789f2d7927a2f2ea2f64ec9d17d1ae89e8bd17b2764e0ad993b2789e93d27afc649ec9cd071f1b6db6db6dceb52f92c8e212860208
def j16 := o5 W D9 8 0x10f9248790f21c487c0f81d82310f21e5b21e43c87c0f81cb643b6db6db6dbc5a4b52f884304cc02693e4a91d23a4750e91d23a4748e93e43a4748ea1d47a8f121d43a8751e91d23a8790f23d23a4f48e93d279ea4749e91d27a4749edb6db6db6f15a97c8e210d13b01016fa44d1da42d19c37c763386f8cf19e37c678cf19e8ff51ee94f8d8cf1be53e3633c6f8cf19c37c4f89f2d7a33c4f8cf1be27b03e8ce8cd8d2336db6db6db9d88b52f91c4250c04659c378670de19c378670de19c378670de19c3386714f487833d1f614e9c14f0d0ce1bc338670ce1bc278670de29d2a13c3386f0cec0d8338a7347cdb6db6db71173ad4be471093b011d49c93927049c939275c24e49d81712724edb6db6db6e75a97c8e431093300766f99e6f99e67a41d481aa7cd99e6f99e671be4f93e679be4f604d33a32e346cdb6db6dc456a5f238849d4054738670ceb819c338a714e0538670cf0c4a268670cec038d1736db6db6dc4e22b52f91c424cc02531392724e09392724e49c93ae12744e49d80312724e0bdb6db6db6e22b52f91c86212660119
def g28 := o5 W D9 8 0x12724e49c12724e49d709392724e49d13b08624e49c17b6db6db6dbc56a5f2390c424cc02319c978674e067a3ec19c3392f0ce4bc3392f0ce19c338a734e69c0a725e19c539270ce69cc3954339a724f2df83390f60fc49c5398734acdb6db6db6f978ad4be471093b010f49e93312724e89c1792724ec9d93824e8bc9392744e49e92f12764e49d17a2745e49d13cb7624ea1d83b22724ec9d4392764e89d17b6db6db6dbc56a5f238ec424ec041d1392724e09392724e49c93824e89c93b06e24e49c17b6db6db6dc456a5f238ec424cc02294e29e70538a714e29c938a714e0538a75c14e29c538a705e29d8330a76db6db6db78b396a5f23884998052e9c978a725e29e5829c5392714e4bc9392f84e29c5392f14e4bc53ca794e05392f24e4bc5392714e4be43d24e90e29c87b05e24e29c97c87349cdb6db6db6f1692d4be471093b0119c9183d0750f21d43a8760acc1d83850ea1d7143c8750ea1d438ea8760ec1cf143b6db6db6dbc56a5f23884304cc02d55e57a5f9b3395f93e4f93e4f3395e5795f48fb0f99f0f609d93b6db6db6f1692d4be212750125
def W25 := o5 W D9 8 0x1be9131670df4ad8b396f2ce5bcb39672de59cb786f0de69cd3d2ae34f49d8d397497d29e0de59c379672de4bcb396f34f425a5cf06f29ec358b39a734fcdb6db6db6f173ad4be47109430129670de1be743386f0ce1bc3386f0ce1bc3386f0ce1bc338670ce19c9a29d3819c53d2a614f0d0ce1bc338670ce1bc279543386f05e13c3386f0cec338338a734ecdb6db6db70e78ad4be471093b013449e95312724e49c1792724ec9d93824e49d1792724e89c93b2764eba49c93d1e624e49d17a2724e49e5cb12750ec3191392764ea1c93b2744edb6db6db6e75a97c8e3b1093b011649c93824e49c939279c24e49c93927617c49c93b6db6db6dc396a5f238ec424cc02059c338af0ce2bc338af0ce4bc3386725e19c5786715e29c338af0ce2bc338a724e19c338af14e19c5786715e19c4790f0ce49d85b0a76db6db6db78b9da4b52f8849d8084ebe5aa9d53aa794f29d93b27a4f8d94ea9e53ca795ea9d57aa755ea9d57aa745f23e53a8f615ca9d939a6e64f473953aaf6db6db6db78ad4be4714084a1807b294352165bd6f5be6f9be93b526ea4ad491a6f5be6f5be91b4b869be12730a65bd19f1a666db6db6de2b52f91c4250a02f39c3786f019c378670de1bd743386f0ce1bc338670ce4d14f49f833d1f614f499853c343386f0ce19c3386f09e550ce1bc17a54278670de19d84f06714e6979b6db6db6e22f15a97c8e21276025d
def O70 := o5 W D9 8 0x29c29c29d5814e14e14eac0a70a70a7127127024e14e14e14f47d829c29c29c29d240a7622c6a3849db6db6db6db873e56a5f238a0424ee037313d2ee22722722702f227227627627044e85e44e44e84e44f4b9889d89c89d0bc89d89c89d89d89d5a44e44f47b889c89d0bc89c89d89d89e957113b13913913cbb6227507621c84e44ec4ea0e44ec4e44ec4e44ec4e44edb6db6db6db9d6a5f238dc5021287033189c89c113913913913b044e44e44e44f2c227227227227a54c44e44ec41889c89c89c89db6db6db6db872d4be471b8a0424ee03272712796093893b127127127127024e24eac1271271271271278e093893d1e612712712712712712761fc24e24edb6db6db6db9d94b52f91c502127701dd93917893917893c9824e24e24e24e45e44e45f04e24e24e45e24e45e24f24f24e049c8bc89c8bc49c8bc8be92b093893c93893893917893893893893917c83d2d690712720f61ec44e24e45f20e6a1849c8bc49db6db6db6db73b496a5f238a04250e062722303d03a83a83d24e90750750790750750761dcc0ec0e141d41cd8a0ea0eac50790750750750716a83b03b039b141d41d41cd8a0edb6db6db6db9d6a5f238a04218277021d9792f45f8d94e4bf13e27c4f89e5392fa53d8da48d29e53e2f94f89f17ca725e4bc97d2c6c1f29f07b0e6c4e4be8d74a76db6db6db73b496a5f14084a1807aa0f91083c83e91f483e03c83c83c838907c07c0761bd20f20ed420f20f26c83c83c83e03e0393641e41e41c5b20edb6db6db6db9da4b52f8a0421827701e2
def Y45 := o5 W D9 8 0x53b0af014e15e14e15e14e15e14e15e14e14e14e46893d3360a7a5fc24f4bb849e0d0a70af0a70a70a70af0afa44c14e15e14e15e15f4ad829c2bc29c2bc29c29c2bc29c29c2bc23ca50a70af12749423c29c2bc29d8ab0538939ab6127a37c14edb6db6db6dc39ceb52f91c5021287037b89c89c89c113913913ab089c89c89c89c89c89c89e5844e44e44e44f487889d8a7113913913913b6db6db6db6e75a97c8e3f140849dc06babe53ca794f4c9a98f527c6ca795f29e538afa62d2da42d29e53caf94f29e57ca715f23e47ca795f23d8a34a7468c6aba47d1b694edb6db6db70e5a97c8e28109430105d3853853ab029c49c49c093853853853d20e0a70a70a7851244a853853b13e354c24edb6db6db6dc4e1cb52f91c5021277018789c89c113913913913913ab089c89c89c89e5844e44e44e44f4c3889c89d89b113913913913b6db6db6db70e5a97c8e3f140849dc068b386f0ce1bc3386f0ce1bc338670ce29e987067a41c29d3829e1a19c378670ce19c3784f0ce1bc27a54278670de19d89706714e6a79b6db6db6e230e5a97c8e21276020e93927049c9392724f3849c9392724ec498939276db6db6db872d4be4721884998040a9c8bc29d2c0a7a5fc14e14e45e14e45e14e45e14e14e14e24e64e64e049c8bc29c49c89c29cc9cc9e93b053853d1fe0a70a722f0a70a732730729429cc9c49e5df053907b11e227127307352c24e64e14edb6db6db6dbe5ceb52f91c502128702fe
def A63 := o5 W D9 8 0x250380417318e0db6db813e56a5f2791c424ce012b3032502c0b18c336db6db9d6a8f2f93c8e371093c00536f87619d19d1bd19d1bd19d1be19e1bd19d1bd19d19e1be19d19d19e19e19d19d1bd19d1bd19d1bd19d29d29e29f0d8674a764e846742f4674a784f86746746f44fa6cc8ce8de94e89ec5f90bd29cd6b36db6db6db6e75aa991e5f23884a5c0bd63e2548748748f48748788f48748748748788748748f487507487907c1621d21d21ca548788748748788748748748f48f090e90e91e91ec5d921d41c9c48748748f48748f88788f48748f48748f48f2ea43a47a43a47a4797521d23d41cac48783ccdb6db6db6db9d6a8f2f91c42152870382af8b529d29d2bd29d2be29e2bd29d2bd29d29e29e29d29d2bd29d2bd49d49e49f0d8a752765684a78a74a74af4afa6ac94e95f14f15e94e95e94e95e94e95e94ea4f11f14ea4f289929d2bd23d8b7253a939ace527a69c94e95edb6db6db6db9d6a8f2f91c50212970344df1d4ce99d37a674df19e37a674de99d33c678ce99d37a674dea9d53ca7c6c6754e5d4ce9bd33c674ce8be27c674ce9bd33a6f49ec59933aa7358cdb6db6db6f15aa3cbe4710943011ec9e1512712752712752712784f12744f12712744784712742f42742f12752712752712784f12744f1275275272e893a93a9397449d0bd09d0bc49c49c49d0bc49c49d49c49d49c49d09c49d49c49d49c49c49e11d11c49d49d11da27844744f4471274472b1b6db6db6db73ad51e5f2591c4250e073d4cfa9972af55eabe57cafa60d4bda96f52ce95eabe57aafa57d4a5a9472af95f48b957aafa3bcabd57d09e978d2be12b315e55e8d38d5f51d6a38cabdb6db6db6dceb52f91c50212960249
def F90 := o5 W D9 8 0xce59c338670de19c339670ce19c338670ce19c53d21e0cf4eb8538a7168670ce19c3396728e19c53a470ce19d8e706714e6bb9b6db6db6e10e75a97c8e2127601fcce0ce0ce0ce0ce0ce5c067067a75c0ce0ce0ce0ce0cec29c0538338339280ce0cec718d7336db6db6db6f973ad5425f238849dc066b38675c0ce19c338a714e053867637c6b79b6db6db6e10f95a97c8e2126600ee93893893893b127024e24e24e24e24e24e5c127127127127636cc49c49db6db6db6db73ad5425f238dc424ee02bf3e15847447a72c88e88f09e88e88e88e88f08e88f09e88e88e4e223c27c23c27c23c27a23c27c27c84644784f44784f44784fa70d4dda41f0584744744784f4478479072b211c423223a23c23c23c27a23c27a23a23c27c27b1ae4479078474b1b6db6db6db73ad51e5f2791c4250e06f12382792392392397091c91c91d11d11c91c91e9c7537ea102c107c48e88e48e48ec6982c6db6db6db6e04e75a97c9e471093b80cb71282c633cdb6db73ad4be4f238ec424ce010d294df81c2501c07008360b18cb06db6db7cb9d6a8f2f93c8e2127800d9
def U21 := o5 W D9 8 0x93893893893b127024e24e24e24e9c1271271271271272e093893893893b20e624e24edb6db6db6db9d6a8f2f91c7e21277018c93893893893b127024e24e24e24e24e24e5c127127127127640cc49c49db6db6db6db7aad51e5f238dc424ee02bfbe3b19d33d3e64ce99e37a674ce99e33c674cf1bd33d3d6a79d29f1b19d33a678de99e33a6789f13e33a67909c99e27b1fe8ce8d78d8736db6db6dbd56a8f2f91c4250c04399cb38670ce1bc338672ce19c338670ce19c338a7a7bc19e9d70a714e2d0ce19c338672ce51c338a748e19c33b1f60ce29cd8336db6db6dc21eab52f91c424ec03f92724e49c12724e49d709392763dc49c93b6db6db6dbd56a5f2390c424cc01d99c19c19c19c19c19cb80ce0cf4eb819c19c19c19c19d85380a706706725019c19d8f31afe6db6db6db6df2f55aa3cbe471093b80cd49c49c49c49d89381271271271271271272e093893893893b1de624e24edb6db6db6dbd56a8f2f91c7e21277015fdf1d8ce99e9df2674cf1be33a674cf19e33a678de99e9db53a694f8d8ce99e33c6f4cf19d33c4f89f19d33c8468cf13d8eb46746ac6bd9b6db6db6dceb55097c8e21286021c
def F10 := o5 W D9 8 0x29c14e0e829c14e0a793014e0a7053a580a7053d436053829c14e0a7053b0938093849c029c14e0a7a7ac0a7053829e9db029c14e0a7053a24053829d9271b2ea70c0a76db6db6db6db7cb9d6a8f2f91c6021288029ea70a79605385385387429c49c49c09389380a70a7a75c14e14e14e14ec918d93537e0a76db6db6db6e04f95a97c8e301093b80c8c4e227a84c227113889d889c089c44e044e22711385a227113889c2d113889c44e227113d3f6113889c44f4e9844e02f113889c44f4ff844e22727044ec8f9889c44f4dd844edb6db6db6db6e75aa3cbe471b8c04251005659c19d833806706706716833833833833833b22700cec8d9833913913b6db6db6db70e4797c8e37180849dc055f3837833833837833833833c93833833833833833837833833833833833c93833833833857833833c93833853833833833833c83833837833827b22e0670679079070a76db6db6db6dced24797c8e30109438147e706f06706f06706f06706f067267267a77c0ce4ce0ce4ce4cf503819c99c19c99c19c19c99c19c99c19c99c19c99c19c19c19c99c19c19cac0a7a7fc0cf4f5829e9fb05389a0ce0ce0ce4ce0ce0ce0ce4ce14e56033933853a2a09e0ce0ce4ce0ce0cec89819c29cd8f36db6db6db6f573ad51e5f23884a1c0f1739670ce59c339670ce19c378670ce59c338670ce19c3386714f5018339b0538a7168670ce19c3396728e19c53a470ce19d90f06714e6c59b6db6db6e04f55a97c8e2127602229392724e09392724eb849c93b21624e49db6db6db6deab52f91c762126600ec
def t54 := o5 W D9 8 0x670ce033867ac0ceca383386744edb6db6db70e2f91c863010933006a6706706756033833d46e06706706756033833b06700ce0ce0cf0624895067067650c6d3829db6db6db6db89c391e5f238c0424ee033d9c33d60670ce19c33867019e18c9f8da30a76db6db6db8b44cbe471808499803df3833b06700ce0ce0ce2d06706706706706764ecc19c89c89db6db6db6db8723cbe471f8c0424ee02734e15e14e14e15e15f515829c29c2bc29c29c29c29c29c29c49ea27053d4361271271341d014e14e14e15e15f4ef829c2bc29c2bc2bea07053857853857853857853857a43853893a43853853b26e0a7127367c90f4e5829c2bdb6db6db6db8139d6a5f238c04250e06819c578670ce19c338af0ce19c3a19c33867a88c19c3386715e29c578a714e19c4786715f21c53b26614e19cd9b48714e2bdb6db6db6e1d022f91c602127601ed89c89ea231139138227227044e44f2c22722796113913913d40622702f227227227a43c44ec97889c89e9c7113b6db6db6db6e75a97c8e3b180849dc077b3867019c33d60670ce89d92b0670ce89db6db6db6e1c5f238ec602126600ea
def p34 := o5 W D9 8 0x83e2420f887887c078878876221e21f01f01d95b10790793621e21e21f01f01c9b10edb6db6db6db9da4b54d97c42182770188ce19c33a2f0ce19c978670ce19c9786745e19c338670ce49d138670ce4bc938670ce19e23c470ce19c97c4744f83e23b6db6db6db9da4b54d97c424ec03c707c4841f10f10f80f10f10ec443c43e03e03b37620f20fc2c43c43c43c43c4393621db6db6db6db73b496a8f37084304ee03119c3386745e19c33a2f0ce19c33a2f0ce8bc3386744e89c17a270ce19d178670cf11e23c4788f83c3386745e19d13e0f88edb6db6db6e7692d51e6e1093b00f757d4968b6a47453857d45e8a78a78af8a70af8a78a78a78a78af8a7a87d50ba49f0da83c229e29e2be29e29c2bea0b45b4fba29e2be29e2be2be9e3453c57c53c57c53c57857c47c47c53857c85e8a788f655d14e8db8db7447d39e8a78af6db6db6db6dceb54797c8e301094b81b4670af0670670af0afa8ac0ce15e0ce0ce0ce15e0ce15e0ce15e0ce0ce0e833833a980cf509819c19c2bc19c19c19c2bc29d85780670af0670a70a706708f0670af12753019c2bc19c29d9530538339b6608f0a70af6db6db6db6e1ce74797c8e3010943818e57d48694e2be53ca795f29ea3b546694f29e57ca794f29e57ca794f29c57c8f15f215a53c8f653d29d1b31b5e91f29e57b6db6db6dc391e5f238c04250c03d59c5786715e19c338670cf51f833d46e0ce19c338a714e19c57a870ce23c53b29614e19cdab28714e2bdb6db6db6e2d0e2f91c602127601b1
def Y90 := o5 W D9 8 0x21f2490f21e43890f81f03b2ee21e43cb643c8790f81f0396c876db6db6db80b496a5f1086099804d2a7754e688789281e21e21e21d8887887a07a0765cc0e4484d88788788726c43c43c43c43a7281e81c5b10edb6db6db6db9dbed25a97c421827701cea9bc196f070381c1636db6e2ce7692d4be210c1338052d4de65acdb6db89b9dbeb52f884304ce00fd96736db71689ad4be210c12b003141f82107907e03e03907b180f80f80f80f097883c83c9b80f80f80f80f80e2dc07c07c0726e03b6db6db6db6e7692d5565f108609dc06a60f89083e21e21f01e21e21d8887887c07c07657d10f10f10f10e2d887c07c0762c43b6db6db6db6ed692d51e5f108609dc062338670ce8bc3386725e19c3386725e19d178670ce49c3392744e19c3392f0ce19e23e0f0cf11e238670ce4bc33e07c1f11db6db6db6ddad25aa3cbe2127601ee
def E15 := o5 W D9 8 0x85aa5c2a77550e4501c0ccb81c0701c0701c0704c6db6db8739da4b54797c42182780110aa5d549a21e21f01e21e21d8887887887c07c07664c0e4488d8878878878874e443c4393621f01f01c9b10edb6db6db6dc39a4b54797c421827701d0a9bccc79b6db713872d51e5f1086099c01faa6f0662c1c0e07058db6db8b439a4b52f884304ce014b0f10f10faa2d53baa87087887887887887b12f3843c43d9870878878b443c43c43c5a21e20581c10f10f16887b6db6db6db70273b496a5f108609dc076e1f53788790f21e43c878b08790f660c43c87880e21edb6db6db713812d4be210c1330089c50cbf8381c0e0b1b6db70e813496a5f1086099c02760f89083c83ea7f443e03c43c43c4388878878876a603e03b2f620f20f26c43c43c43c43c438b621f01f01c9b10edb6db6db6db9da4b54597c421827701e2
def n72 := o5 W D9 8 0x6712f06712f06712f06706722f06712f06722f06706712f12faadc0ce25e0ce25e0ce0ce0ce25e0ce45e0ce24ec4bc033893913833833897833833897893897833893833887b03833833897833913c27e1276db6db6db6dfae7692d51e5f1094381824bc97a2fc6e2725f55bb13e27c4f8bf13e2fc4e4bf13e27c4f89f1392f25e4bea6b60fc4e4be143627c1f09db13b6db6db6db9da4b55597c4250c03a59c338af0ce2bc3386725e19c3392f0ce19c3386714e49c3386715e29c338670ce23d8386724f09b853b6db6db6dc2dced25a97c424ec03619c4bc19c4bc19c19d833d55e06706712f06706712f06712f12f66833833897833d55606706706706712f12712f06712702f12706712f067067067847531884784706712f06710f669c24edb6db6db6db9daed25aa3cbe2128702c9ce0cec19c19c19c19d380ce0ce0ce24e0cf08ec423833c07b6db6db6db70e6bb496a8f2f8849dc04db3833833833833833a71833833833833853833c23b108f01edb6db6db6db9dbed7692d4be21277013683eaa3107d53eaa6d10e41f547a21e21e21ea83443d4f688720f20f20f20fc07887c07a9ad10e41f10e26c43b28c443cbd688788790cd10f80f09999a3333e88720f136a6754c688747221c413443a3910e26d4bea96d10e8e60391b52baa53443b18db6db6db6db9da4b54797c42182870388aa5c41e41e41f545aa73107907907b20f20f20f13083c83c83d99b107b103c41e41edb6db6db6dc4dceb54797c42182770184
def Q54 := o5 W D9 8 0x2bcaf4bf36672bf27c9f27c9e672bcaf2bea7f61f33e1ecf3b276db6db6e02d25a97c424ea024b9c33867c28670ce4bc338670ce4bc33e0f0ce19c3386724f81e2386725e49c338670cf11cb911e23e07c1f11db6db6db6dced25aa64be2127601c997d5a68cf565aac34678cf4bc97d363392fa4f49e97c67a4f49e93c6725f43c97c86e8cf555aa7b50f8cf4be87b3c6a4edb6db6db6e76fb496a5f1094300f4e70cf567833d58e0ce19c978670ce4bc5392f0ce19c338a724e19c3392f60e19c33867a9dcc1c3392f24ecef893b6db6db6dc59ced25a97c424ec03a59c3380ce19e70338670ce19c33b3b66db6db6db73b499cb52f884998037f3833833a7019c19eac7306700ce0ce0ce14e14eac0670670678311452833833d4e6067675cdb6db6db6dc4dcedf692d4be21277019ece19e7033867019c538a70cf0ca9bc19d9d336db6db6dc5a26d25a97c424cc01ef9d833806706706726833833833833833833833833b067067067673cdb6db6db6db9dbed263ad4be212770151
def H16 := o5 W D9 8 0xce25e0ce25e0ce25e0ce0ce45e0ce25e0ce45e0ce0ce25e25e019c4bc19c4bc19c8bc19c4bc19c4bc49c4bc19c19c19c49c89c19c19c4bc19c4bc19c4bc49c4bc19c19c19c43d81c19c19c4bc19c4bc89da0f093b6db6db6db70273b496a8f2f884a1c0c5abc57d5ee15f57985792fab4c2bc97d5de15e2beab70af15e2bc578af25e2bc57c88e15e2bc578afaa3d2fb897c29e682c2bdb6db6db6e04e7692d4be2128601f6ce2bc5780ce19c578afcd0ce19eaeb0670cf5678338670ce19c5386715e29c178670ce19c338af11e19c578a797cc19c47b40e14edb6db6db6e7693256a5f1093b0104e70ce2bc57e68670ce2bc5780cf56383386714e2bc338af14e19c539270ce19c47c54338af14e19c47d51697bc19c47b40614edb6db6db713813496a5f1093b00fe6725e19c97867168670ce19eaeb06725e19c9786714e19c978a70ce29c938670ce43c3392fa0e19ea875070ce4bc93b3ee24edb6db6db70e813496a5f1093b00fc670ce0338679c0ce19c338670ce19d9f336db6db6dc39a4c95a97c424cc01d52f25e8bf1b19c97d5c6c6d5be8cf19f17c6725f89f13e27c4f19f13e2f8ce4bc9792faa0d83e3392fab6d19f07b3dec4edb6db6db6e7692d5165f1094300f5670ce2bc338af0ce2bc3392f0ce19c9786715e19c578a70ce2bc338af0ce29c938670ce2bc5386715e19c5786711e43c3392767ac29db6db6db6e02e7692d4be212760213
def e80 := o5 W D9 8 0x3389a0cf58d819eb0f033d62e067645e019c8bc8bead3033917833917917d5de06722f06706722f06722f06706722f12722f06722f06722f06712722706706722f06706722f20f61419c8bc19d85067aa7c41e0ce45e0ce45e0ce44ed17889db6db6db6db8739da4b54797c4250e06db83380670678e033833b06706706706726833833833833833b06706706706768acdb6db6db6db9da4ca5aa3cbe212770179c19c033b06700ce0ce0ce0ce4d06706706706706760ce0ce0ce0ced139b6db6db6db873498eb54797c424ee02b7587ab0b22fac1d19e33c67c5f19f17c6745f89f13e27c4f19f13e2f8ce8bf07d55eaa6d83e33e2f45f225a33e0f688d89db6db6db6e1cd25aa3cbe2128601edc19c033833833a7019c19eac7033833833893893b3019c19c19e0c4518a0cf54b819c19da1f36db6db6db713873496a8f2f8849dc068b06700ce0ce0ce0ce4d06706706706706760ce0ce0ce0ced0d9b6db6db6db8734994b54797c424ee027b9c33d6060cf56383386725e29c9786714e19c539270ce19c97b070ce43c33d52660e19c97927685c49db6db6db6e2d0e692d4be2127601b1ce19c0670cf3819c338670ced099b6db6db6e1cd2672d4be2126600d4
def o14 := o5 W D9 8 0x224487887487507907487487887487487487692ca0ec243a43a7121e21d21d21d21c3a90ea0ea0e5c4876db6db6db6dceb54d97c8e210c13b80e1c4890f10e90ea0f20e90e90f10e90e90e90e1c7941d84874874aa43c43a43a43a4387521d41d41e1a90edb6db6db6db9d6a8f3711c421827701c3ce1bc338670de19c3386f0ce19c338670ce19c3786714e29c53c34338670ce1bc3382f14e91e23c4f0ce19c378670ce93d23a8748edb6db6db6e75aa3cdc471093b0106d65eac9d58fab1362fabfd57db17e2fc5f573b17d5aec5f55fb17e2fc5f8bf17e2faaed8be87b50a6aacd553a60362f949d227b17c2a6691d8bdb6db6db6dced25aa3cbe212960233cec4bc033d61e06706712f06712f12f66833897897d5e606706706712f067ab2c0ce0ce25e24e25e25ecd06712f06706712722706706712f06706712f10f89585acac0ce25e0ce0ce21f551a5ff033833897833887b4861276db6db6db6e26e7692d51e5f10943819ce70ce19d178670ce4bc338670ce4bc33a2f0ce19c3386724e89c3386725e19c3392f0ce19e23c470ce19c9786744f83c93b6db6db6db9da4b54797c3e4ec03dd9d8978067ac5c0ce0cf58d819c4bc19c4bc19c19c19c4bc19c4bc4beb23033897833d58606706706706712706712f06712f02f06706712f067067067067621e0ce25e0ce25f2fd819c19c4bc19c43da37093b6db6db6db6e76931d6a8f2f884a1c0c1f38af0ce19c578670ce19c5786725e19c3392f0ce19c3386715e29c338a724e19c338670ce2bc5386711f41c3392768cc29db6db6db6dcee3692d4be2127601f2
def n87 := o5 W D9 8 0x112243c43a07a07a07a43c43a43a43a43c2ae40f6121d21d3890f10e90e90e90e5c4874874870ea43a07a07d3121db6db6db6db73ad5565f23884304ee03c907d6ae287287287ad4d5a7a81e81d94394394389850f40f40ed318a1ca1ca1d89f6287a076db6db6db6df2e75aa3cbe210c13b80cd5696697cdb6db873e56a8f2f884304ce00fd87ad2c43d8398730e61c58c1d83b4b630e61cc398713dcc1db6db6db6e04f95a97c42182660129ad2cd2b9b6db6f973b7d6a5f1086099c01fb4a66db6e2cf95a97c4218256006283e2420f887887c078878876221e21f01f01d9bb10790793621e21e21e21e21c5b10f80f80e4d8876db6db6db6dced25aa3cbe210c13b80dac4890f10e90ea0f20e90e90f10e90e90e90ed27941d88874874874872e243a43a4395521d41d41cb890edb6db6db6dbb56a8f2f91c421827701c3
def F35 := o5 W D9 8 0x2b7b56ee487487adbc90f10f5b3921d21d21e21e21d21eb5f243a83d6b6487907ad1d10ea0e90f4b5903d03d21d21cac88769121d21e453243a43c2b66a2cd43921d41cac6121d21c9cad0c9d4872b221e62b243a3890e4e567e2ea4393890e0ed676acdc90e4e2839592a1a9a90f0799b6db6db6db73ad51e5f238843050e07eb5b1ab6b10b5ab8940b1a8300702c0702c0701c0701c6db6db8739d6a8f2f91c42182780119adcd10f10f54ba41e21e21e21e21e21e21e21e21da7f483b00e4481d8878878878874e443c4387621e21e21c3b10f20f20e9c8876db6db6db6e1cb54797c8e210c13b810ad4de69ec0381c0e07038db6db8b4396a5f23884304ce015d5b1ab6b143943983983d6a620f287287287130a1ca1da77183b050e50e5c2872872872e143cc362872872870e9439839838f0a1db6db6db6db8139d6a5f23884304ee042915a7300e070381c0e36db6e1d025a97c8e210c133805356c689221eb4f443c83c43c43c43c43c43b4de907601c890b910f10f10e5c8878878878878870ec43c83c83a7221db6db6db6db73b7d6a5f23884304ee03cd5a59a6b00e070381c6db6dc59ceb52f91c421826700a5
def y17 := o5 W D9 8 0x14ec8bc053853d7360a70a722f0a70a70a722f0a7ae5c14e14e14e14e44e05e14e14e45e14e14f58d829c8bc29c8bc8beb93053917853917853917853853853b20f982c14e14e45e14e41ed53889c29c8bc29c8bdb6db6db6db73b496a8f2f8dc4250e062985380a70a70a70a70a70a76029c29c9a14e14e14ec29c29daa3053853b6db6db6db70e692d51e5f1b8849dc056e9d85380a70a70a70a70a726853853853853853853b0a76a7c14e14edb6db6db6db9dbed25a97c6e212770152ce4bc3386745e19c3392f0ce19c3392f0ce8bc338670ce19c93a270ce19c979270ce19c3390fc0e19c3392f24e89da9b1276db6db6db73b496aa42f8849d807ca07903e22103e20f107883d716883903c81e40f207903e20f1071107883c41e963103c81f107883c41cac883c41c81e40f6a5d107883b29107207903c8d883c41e20f10788389b107207903eb83441e20f10747220f10714bcdb6db6db6db6e7692d51e5f2388430510069312243a43d70e88748750790750748748788748748736243a43b526507507090e90e9c48788748748748736243a43a4387521d41d41cb890edb6db6db6db9d6a8b2f91c4218277023592307a0ea1e43a8750ed47983b070a1d43ae28790ea1d43a871d50ec1d839e2876db6db6db80ad4be471086099805aa9c29c29c29c29c29c29c3a14e05e05e14e14e14e14e14e029c29c29c9a05e05f10f10f10e14e41f10f10edb6db6db6db9da4b5479b88e2127701ca
def K42 := o5 W D9 8 0x338679c0ce19c338a714e0538670cf0c0ced6b8dbf36db6db6dc5a26b52f91c424cc021b4e14e14e5c0a70a70a70a70a70a70a7614e029c29c29d3814e14e14e14e14ed699b6db6db6db6e76fb1d6a5f238849dc05fe9c8bc29c8bc29e0d0a70a722f0a70a722f0a722f22f4e853c17853853853853917913917c13853853917853917853c17c1780a722f0a722f22f66853917913917853853853917907d6be80f0a70a722f22720f857c44e14e45e41e6dd9b6db6db6db73b496aab2f91c4250e06bb9c4bc19c4bc4be9a0ce0cec4bc03389783389a8e0067aebc0ce0ce25e0ce25e25ecd06712f12faeac0ce0ce0ce25e0cf5d3819c19c4bc49c4bc19c4bc19c19c49c89c19c19c4bc19c19c4bc43d8506712f06706710fad6d309819c19c4bc19c43dabb093b6db6db6db6f973b496a8f2f884a1c0e5f3833833c7183380670670674e0338338338067067ae8c0ce0ce0ce9c067067067067127067067067452b57033833b56e6db6db6db6e1cf9692d51e5f1093b80fbe70ce2bc57e68670ce2bc5780ce2bc338af0cf5d183386715e19cb819c578a70ce29c338a724e19c338af14e19c4786711f5a9a60f06711ed59853b6db6db6dc09f2d25a97c424ec047d9c19c19d380ce0cf5d1819c19c19d38c19c03383383383380670670a706706706745019c19eb4f033b55e6db6db6db6df2e76fb496a5f1093b80e5670cf3819c3380ce19c338670ce29c33d6960ced559b6db6db6e2cf9692d4be21266010f
def e48 := o5 W D9 8 0x14e45e14e45e14f16053853917917d7b60a70a78a70a70a70a70a722f22722f8270a70a722f0a70a722f0a722f0a78a78a7014f14e14f14f14ecd0a722f22722f0a70a70a722f887ae2d10e14e14e45e14e41ed79889c29c8be21cdd336db6db6db6e7692d5165f23884a1c0d5e9c978a725e29e5829c5392714e4bc9392f84e29c5392f14e4bc53ca794e05392f24e4bc5392714e4be43d70e90e29c87b5de24e29c97c87373cdb6db6db701692d4be471093b0119ef8ea674ce9bd37d7a64cf19e37a674ce99e33c674ce9bd33aa754f29f1b19d53d3533a6f4cf19d33aa789f19d53d79e4ce93daeb26754e6ff9b6db6db6dceb54597c8e21286022fdf3ab3aceb3ccf33b4ed3d4f9b33acf33ace97c9f33a9ed7396769cdfb36db6db7015a97c8e212750140a78a8a714ea9c538a789e29c538a748f11c53a2f44e29c538a745e29c538a754e29d138a714f11d23a4749e91c53a476db6db6db73ad5325f238849d8078a9ebc7053853d7860a7aeec14f14e14f14f14e9d0a78b029c29c29c29e0bc29c29e0bc49e0be09c29c29eba7053d72e0a78a70a78a78a766853c53c5380a782f12782f0a70a70a7915c14e14e8f3a21eb67443853c53c07b5c68270a746ed10e6e59b6db6db6db73b7da4b52f91c4250e07034e14e14f479829c29ebbf0538538538938538938538538538b429c29eba305385385380a71270a70a7ad8c14ed6f829cdc736db6db6db71673b496a5f238849dc080f3833833a7019c19ebbf033833833833a7019c19d85380670a70670678305496033833833b5b6370cdb6db6db6dc4dcedf5a97c8e2127701b6
def t83 := o5 W D9 8 0x614e029c29c29c29c29c29d80a70a726853853853b0a70a76c6c14e14edb6db6db6dc39a4b54797c7e21277015ba712f0a712f12fafdc14e25e25f5f9829c4bc29ebc7053853d7de0a70a712f1270a70a70a712f12712f02f0a70a712f0a712f12faf9c14e25e25f5d5829c4bc29c2d074053897893897853897893853853853897887d6de989c14e21ed8b849c29c4bc43cddf36db6db6db70273b496a5f23884a1c0e9a9cd39a75d14e29ebeb0a714f4798538a714e29c9792705e29c539a734e0538a734e29cd38a725e29c5392714e29c539a724f3118539476c4c49c539a728edb6db6db6e764ad4be471093b012be70ce4bc97ae867aefc19c3386725e19c978670ce19c338a725e4bc0a725e19c3a29c9386721f250ce4bc93cc3e0ce43db0f12714e43cddb36db6db6dc4e04b52f91c424ec044d4e14e14e14e4d0a70a70a70a7afac14e14e14e14e24e14e14e2d0a70a70a70a7af8c14e14e029c49c29c29eb6b053b6060a7375cdb6db6db6dc3a04d25a97c8e212770215a714f3829c538a714e29c0a714e29c538a714ed7f853b6db6db6dc3992b52f91c424cc022f4e4bc97814e29ebe30a714e29c5392705e29c5392f25f9a29c53d59e14e29c9792714e29c5392f21f30b85390f6bec49c5392f24edb6db6db6e7692d4be3b1093b0105538a7029c53ce0a714e29c538a76bdc29db6db6db6e1cd25a97c762126600eb
def q23 := o5 W D9 8 0x14e14f1c0a70a7614e14e14e5c0a70a70a70a70a7614e029c29d3814e14e14e14e14e14e14e14ed9d9b6db6db6db6e7652d51e5f238849dc06ee9d85380a70a70a70e853853853853853b0a7014e14e9c0a70a70a70a70a70a70a70a76cdcdb6db6db6db8731d6a8f2f91c424ee033b4f609829ec0f053d8160a70a78a70a78a78a74e853c53853853913853c17913c17c13853853c17853853d61e0a7affc14f14f14e029e29c29e29e29d9a14f05e44f05e14f10e14e8f5a21eb77443853c53853c8c60a780f6ccd04e14e8dfa21cdeb36db6db6db70e692d51e5f23884a1c0e0f3833833a7019c19ebbf033833833833a7019c19d85380a70670670678311446833833833b65e379cdb6db6db6dc4e1cb54797c8e2127701b6a70a70a70e853853853853853b0a7014e14e9c0a70a70a70a70a70a70a70a76cacdb6db6db6db873296a8f2f91c424ee02ff4e14e14f603829c29ebbf053853893853893853853853d8060a70a7ab1c14e14e14e029c49c29c29eb73053b64e0a7378cdb6db6db6dc5a1cd25a97c8e2127701fda714f3829c538a7029c538a714e29c53b64614edb6db6db70e672d4be47109330080d38a7029c53ce0a714e29c538a76c7c29db6db6db6e1cd25a97c862126600eb
def v60 := o5 W D9 8 0x670de19c3386754e19c378670ce19c338670ce1bc338a745e19c3386754e29c3386750e13c3386754e19c27b6ae0ce29d43b6db6db6dbe56aa42f91c424ec03e527b0dc24e24ea4e24e24f619849c49d09d11e11c49d0bc49c49d49c49d49c49e723093a27893a93a9397449d49c49d0bd09d0bc49d49c49c49d0bc49c49c49d49c49d09c49d49c49d49c49d11dc23a23893a93893a23a27a23893a23958db6db6db6db9d6a8f2f94c8e21287036193893893893893893893893a7049c49c3a24e24e84e24e24e24e24e24e24ee11c49e11c2c6db6db6db6e1cb54797ca6471093b80ccc9c49c49c49c49c49c49cb824e24e24e24e44e24e24e24e24e24ec49c91c2c6db6db6db6dcedf5a97ca6471093b80b645f61588bec275846b05d14e45f5fda29e29c9d8a7af7c4ed7ae8a7af2d14e45e45e45e4e917a3b05f14e45f5dba29c8bebb3117d73e8a7636a0f08a763629d8da5bd4b388bd8d22f6348bc8bc8bd1ef571eadfd31ba29c8be467453c2d66d4c45e45e8e18e031bee6db6db6db6dced25aa3cbe471094b81dc67b04c0ce0ce45e0ce45e45e5d06722f22fafcc0ce0cf5e1819c19c8bc19c8bc8bd3a0ce45e0ce0ce0ce0ce45e0ce0ce14ec8bc05391783383a0ce0ce45e14e44e0ce45e41f2292b4d06722f0a798cc0ce0ce45e0ce41eda7889c29c83cdf336db6db6db71373ad51e5f23884a1c0db69ec1b053853d83e0a72a70a72a70a70a72a72a72e853953853d7760a70a70a70a722f0a72a702f0a70a722f0a70a7654e029c29ca9ca9e9a14e54e14e45e14e14e14e54e14e44e14e14e14e54e14e54f317829c29ca9c29c91db43113853b2476db6db6db6dcec75aa3cbe471094381bbd3829c8d053829ec1f029c14f609814e0a7b06cc14e014e0a7af1c0a7053829ebef029c14e0a705383a0a7053889c14e0a7053889c14e0a705389a0a705389a0a7053d75e053829eb9b029c14e014e0a705389a0a7113829d12029c14e0a7adec0a7053b67e0539bde6db6db6db6db8739da4b54797c8e2128803cb
def E40 := o5 W D9 8 0x29c29e3814e14ec29c29c29cb814e14e14e14ec29c053853e3029c29c29c29c29c29c29c29e16f36db6db6db6dceca5aaacbe471093b80d7c9ec57093893a93893893d8a612712712702f12712742f4271276a4e049d0bc49c49c49d49c49d09c49ec4f093a93893a17893a93893893ce361271275274274876dcc84e24ed21c49d49c49d49db6db6db6db73ad5485f238dc4250e05c527127127127624e049c49c49c49c49d81271271271276dbcc49c49db6db6db6db872d5485f238dc424ee02a127127127624e049c49c49c49c49c49c49db6b31271276db6db6db6dcee45a97c8e371093b80935385387429c29d85385385397029c29c29c29c29c29d85380a70a726853853853853853853853853b6ce6db6db6db6db9d94b55217c8e2127701c7df623933a674de99d33d8864ce99d3386f0de99d37a6754f61f953a2fae4c1bd33aa7a55c99c37a6754f38b837a674de8bd27b6c64cea9ce0f36db6db6db9d6aa42f91c4250c045f9c378670ce1bc3386f0ce19c338670ce1bc338670e8a714f0d0ce1bc338a7a54c19c3386709f11c3386f0ce1be238676d7c19c539c166db6db6db872d5485f238849d8085f39670ce19c378670ce19c339670ce19c338670e8a70ce29e90f0a7868670ce19c338a70ce59ca3c470ce19db5b06714e7039b6db6db6dcee45a97c8e2127601f6
def z84 := o5 W D9 8 0x49c49d89381271271271272e093893893893893893c2ee624e24edb6db6db6db9dcab52f91c6e212770147a70af0a70a70a75270a70af0a70a70a70a70a70a70af0a712742f0a70a70a75271270a70a70af0a70a7527527b0fc14e14e15e14e14ea0e11e14e14ea4e14e11edcd829c49d41c49d49c29db6db6db6db7cad51e5f238dc4250e059f27093d8e6093849d849c24e127b14c127093849c24e1276127012709391a127093849c24e1276c24e127b13c127093849c24e127093849db973093849db6db6db6db6dceca5aa3cbe471b884a2009ae4e24e24ec49c093893893893893b024e24e1d1271271271271276e4cc49c49db6db6db6db872d51e5f238dc424ee02e34e0ed81e8e85395814f607829d853d8d60a70a7b19c4e58860a727029ec6305385385385393814e8e017853853d8be0a70a760e80a70a7ac6c9663429e9ff053d6360a707429c29e973053913853853853ce460a74b271f053cab60a791ac14f0b99b8f017853b384cdb6db6db6db9d94b54797c8e2128703bda70a72e05385385387429c29c29c29d853853853853b0a7014e14e2d0a70a70a70a70a70a70a76e2cdb6db6db6db8139d94b52f91c424ee03774e14e14e1d0a70a7614e14e14ec29c053853853c3429c29c29c29c29c29c29db8736db6db6db6dcee4652d4be471093b80c153853853c7029c29c29cb814e14ec29c29c29d85380a70a70a74e053853853853853853853b7066db6db6db6db9dbeca5a97c8e2127701af
def N73 := o5 W D9 8 0x93849c24e127093849d8093849c24e12761270127093849c24e127093849c9c093849c9c093849c24e12717024e12747024e127093849c24e1276f4cc24e1276db6db6db6db73b7d6a8f2f91c6e21288028093d92e127127b24c24e24e24e24f63f849c0bc49c49d85a049c49ec8f093d72e127127227127172c53588612747049ec63093a3824e2e0938b824e24e24f237849e72b093c30e6f3c05e24ece17093d8661274b1b6db6db6db73b7d6a5f238dc4250e062727127227127624e049c49c49c49c49c49dbcb31271276db6db6db6e2ce75a97c8e371093b809349c49d89381271271271271270e893893893b024e24e24e24ede39893893b6db6db6db70e6fad4be471b8849dc059627227227044e44e44e44e44e44e44eac227227227227a43c44ede1889c89c89c89db6db6db6db73ad4be471b8d0424ee0303780bc05e02f01780bec7f00bc05e02f0178017b017801780bc05e02f01780bc9c01780bc9c01780bc05e02f07405e02f01780bc05e02f860cc05e02f6db6db6db6db73b616a8f2f91c6e21288026593d90612712742f127127b1fc24e24e24e05e24e24ed0bc093a17893893893a17893a13893d8be12742f12742f42f2e893a17893a17893a17893893ce4e12712742f42748785fc84e24ed21c49d0bc49d0bdb6db6db6db73ad5565f238dc4250e060727127624e049c49c49c49c49d81271270e893893893893893c2f6624e24edb6db6db6dc396aab2f91c6e212770165
def b73 := o5 W D9 8 0xb2ed65b949d49eca7293d93eb26ca4e85ea4f64590bd0bec87293a93bb1ec10beb9f542e527527a5ec85e85f63bac6f29393aa4e4ed8b6b12ca4e4ea1793aa4e4ea93a93ce76957ca4f23b949e18f37d642f527670f949ec3b2938abe6db6db6db6dceb54797c8e371094b81ace1276127093d92e093849c24f651824e127093909c24e127093b093b093b093b093849c24e127093b612709383a127093849c24e49024e127093849dbe73093849db6db6db6db6e1ce75aa3cbe471b884a200a364f659849c49ec93093893a13817893893d9061271276168127127ae6c24f509849c49e977093a13893d81e1274718127076c57588e12747049c1d12747049ecaf4e6e12753049e473093c3166f8c05e24ece1b093d86e1274b1b6db6db6db872d51e5f238dc4250e068327227127624e049c49c49c49d81271271271276f7cc49c49db6db6db6db8b4396a5f238dc424ee02712862609965598381636db6dc396a8f2f91c6e210f13c005971b6db70e5aa3cee471b88499c01964f64b849c49eca3093893917913893893817893893893993893b327024e45e24e24e44e24f635849cc9c49c8bc49cc9c49cc9c89c49c49e733093943b7b6227127650e24e64e24e64edb6db6db6dc09ceb52f91c6e2128702be93893893893893b127024e24e24e24e24ec093893893893b7ae624e24edb6db6db6dc3a04b52f91c6e21277015c
def Q87 := o5 W D9 8 0x81e892cdb141ca0e507294a0e507b35d669881e40f207903d941c103ca0e507283878507283958507283903c81ee058a0e507283941cac283d996283941ca0e36141c81e40f930a0e507283941c61b36db6db6db6dbe5ceb54797c8e210d944017ec9124b33c92000e380e0701c0720c185cdb6db70e7cad51e5f23884364f001dd83983a96ccf107907907983983820f307307307060e41e41ee018c1cc1cc1cc1cd860f6638c1c83c83e5860e60e60e60e3099b6db6db6db813e56a5f23884364ee04114966780380e37fe0701c0b060f36db6dbe5cedf5a97c8e210d93c006b5200dfd8382c182cdb6db8b3e56a5f23884364ce013dc2501c25114b31c0e0106d0606fdcdb6db6f973afd6a8f2f91c424f001c1140e070082e8606fccdb6db813e57eb52f91c424ce01511f12a43a43a47a43a43c47a43a43a43a43c43a43a47a43a83a43c83e0b10e90e90e91e90e11e90e91e91e121e21d21d23d21d23d21d21d23d23dbef243a8387890e90e91e91e9d48748f88788f48748f48748f48f2ea43a47a43a47a4797521d23d41cac48783ccdb6db6db6db9d6a8f2f91c421b28703b1
def W59 := o5 W D9 8 0x67033938067033a38067033d9f6033819c0ce067033819c0ce8e019c0cf67b80ce067b39c067033819c0ce067033819c019d80bc00bc05e02f033819c4a019c05e02f033c35e38fcdb6db6db6db6f973b616a8f2f91c4251005859c19e380ce0ce0cf671819c19c19c19c29c29c053833833833c35638ecdb6db6db6dc51f2b54797c8e21277015dce0cf1c067067b38c0ce0ce0ce0ce0ce0ce0ce0ce00bc0bc017817817833817817c34e38dcdb6db6db6dc09f2d85a97c8e21277019cce45e0ce8e033d9de06706722f06722f22f4e833917917d9d6067067b39c0ce0ce45e0ce45e0ce45e0ce0ce0ce14ec8bc05391783383385391785391383391790792a0ce45e14f3a1819c19c8bc89c83e1a31138539079c666db6db6db6df2e75aaacbe4710943819ce70670674e033833833a7019c19ece3033833833a7019c19c19c19d85380a70670a706706745019c19e19f1c5e6db6db6db6e1cf95aaacbe471093b80ee670ce4bc97ce867b38c19c3392f0ce19c338670ce19c5392f25e05392f0ce29c9386725e49c3390f9cfc19c87c33624e29c879c566db6db6db85be56a5f238849d808273833833a7019c19ece3033833833833833833b0a7014e14e0ce2a033833c32e389cdb6db6db6dbe5cee55a97c8e212770182ce19e70338a714e053867864c7119b6db6db6e32f95a97c8e2126600d8
def x88 := o5 W D9 8 0x5200729ad1b131b6db7167cad4be471088099c025780e4f36db7167cad4f6471092b0035e70670672e033833da260670670674e033833833a7019c19c19c19d85380670a706706706745019c19dc831c966db6db6db6e1cf96fad4be471093b80ee670ceb819c3386714e29c0a70cee3f860b36db6db6dc59f2b52f91c424cc01dd4e14e14e14e14e14e24e24e049c29c29ed0b053853853a4814ee3d8ecf093b6db6db6db6f973ad4be471a0849dc05af38670ce19c3386714e29c0a70ce540cee3b8e5f36db6db6dbe5eeb52f91c424cc020b9c19c8bc8be3a0cf67d819c19c8bc19c19c8bc8beceb033833833917833da0606706706722f22f00ce0ce0ce45e0ce0ce14e45e45e029c8bc19c19c19c8bc29c89c19c8bc89c19c83e747033833917833907c36e2270a720f391cdb6db6db6dbf5f2b54797c8e212870349ce0cf1c067067b38c0ce0ce0ce0ce0ce019c29c29c033853833833c366390cdb6db6db6dbf5f2df5a97c8e21277016c
def K75 := o5 W D9 8 0x670678e033833da2606706706706700ce0ce0ce0ce0ce0ce14e14e019c19c29c19c19c19dc9f1cee6db6db6db6e04f96fad4be471093b80da6717019ed372389d067b4cd697ad2b033833d78606747019ed170338338b80ce8e033da06067067b39c0ce0ce0ce14ec1d00ce0cf687829eba7033853893833a1b669915067a1fc14e0cf241819e74f033c37e726c05e14e76b8e7336db6db6db6f973b7d6a5f23884a1c0d473833da16067067067067067067067067614e019c29c19c54067067725c7379b6db6db6db7cb9db6b52f91c424ee02db9c19c19cb80ce0ce0ce0ce0ce0ce0ce0ce0ce0ce14e14f4c614e029c19c19c540670a7724c7359b6db6db6db8b3e5ceb52f91c424ee03599c19e380ce0ce0ce019c19c19c19c19c29c29c033833853833833833b91e399cdb6db6db6dc59f2df5a97c8e212770175ce19c3b685a7433d77e0ce19ece3067b49c19c338670ce19c53b303a053d7460ce29c9386791fd68f833d99e9d2c19e1bb391605e29ced31cc66db6db6db8b3e56a5f238849d808cb38679c0ce29c53814e19ed231cb66db6db6db8b3e56a5e238849980362501cae6db6e2cf95a9e88e21256006e
def G63 := o5 W D9 8 0xdf3ab3aceb3ccf33b4ed3d4f9b33acf33ace97c9f33a9ee5f96769cedb36db6db6f15a97c8e212750140ce0ce0ce5c0670670670e833833806706706706796033833833853853b3019c29c29d9814e0ce32033817b9763a1cdb6db6db6dc5a04f95a97c8e2127701e8ce0cf1c0670670670e833833d3ae0670670670670a70a7014e14e5c0a70a71e033833daa606772dc7419b6db6db6db813e56ab42f91c424ee03875038041739666db6dc09f2bd5a97c8e212670091ce19cd3867c60670ce4bc338670ce19c338670ce29f1386714e49c339270ce61f0386760ee578938a724ec9db6db6db6e04f95a97c762127601c4a715e29c538a714e29c93a2f14e49c538a715e29c538af14e29d8388f14e23dcab0a724ec1c93b2714edb6db6db6f95a97c8e3b1093b00d8e7033938067033938067033da86033819c0ce067033819c5c033819d1c033819ed3f019c0cec019c0ce067033819c0ce06760a70067033829c0ce067033894033819c0ce067033b94e39fcdb6db6db6db6f973b7d6a8f2f91c4251005b59c19d380ce0ce0ce0ce019c19c19c19c19c19c29c29c053833833833833833b94639ecdb6db6db6dc59f2b54797c8e21277018d
def f70 := o5 W D9 8 0xce0ce0ce9c0670670674e033833d1f6067067067067067614e029c19c19c19c19d14067067737c74f9b6db6db6db873e56a8d2f91c424ee03779c19c19cb80ce0cf47d819c19c19cb80ce0ce0ce0ce0cec29c033853833833a280ce0ce0cee6d8e9b36db6db6db6f973b796a5f238849dc06ef7c7533a674de9bed5f2678cf1bd33a674cf19e33a674de99d53aa794f8d8cea9d33a6f4cf19d33aa789f19d33a6f4ce93dcd726754e7719b6db6db6dceb54697c8e212860222ce34e0ce34e34e5d067b4cc0ce0ce25e0ce0e833dade0671a706712f06706712f06712f06712f0671a70670670670a71a71a7b5ac14ec69c0538978338538938338d38938338d38c38aa0ce34e14e34f3b5819c43dcd30938538c39d2e6db6db6db6e04f973ad4be471094381aee7067b44c0ce0ce0ce4d0670672e03383383387419c19c19c19c19c3a0ce0ce0ce0ce0ce0cec29c053853e3029c19c19c6406706705419dccf1d266db6db6db6e1d027cad4be471093b8126672ce19c33c70338670ce19c338670ce19cd38a714e8bc338a70ce19cb39470ce29d2386728ee658338a724edb6db6db6f973ad4be3b1093b00e2670672a72a74e833da8606706722f0670672a70672a72a700cf69f819ca9c19c8bc19c19c19c19c19c19c8bc19ca9c19c29ca9ca9c053917833833953833953853913833953913833943cece0670672a70672a720f731c44e14e50e7479b6db6db6db813e56a8f2f91c4250e06bda734e5da4ed6afad5b5a5634e4bebf35aae25f67589792f25f67b8979a734f6a7ad4b025f5d5aa1b12f25e69e48712f34f66ba7634ac6870ce618979a73b7c7459b6db6db6e04f95a97c8e21286026d
def t14 := o5 W D9 8 0x33819c8d033819c9c033819c0ce0eb0338033819ed33019c0ce06703383a067033dade033819c0ce067033819c0ce067033819d829db053b053819c0ce06714806702a067053819c0cee778ebf36db6db6db6dc39f2e75aa3cbe47109440175e7b04c0ce0ed3d68e833d8260674b11c4e833db2eb50d695819c19d1c067b5fc8e27419ed17033833d9f606706707419d1c067067067b3bc0ce0ce14ec1d014f5d7819d2c067067a5fc14e44e0cf3bbad93033a1b66d9159dcc0cf2b3819e48b033c38e73ac05e14e7738ebb36db6db6db70e7cad51e5f23884a1c0f57383383387419c19ebbf03383397019c19c19c3a0ce0ce0ce0ce0ce0ce14e14f8c067614e029c19c19c19ed8f03382a0cee738eb736db6db6db716873e56a5f238849dc086248925b1e4900450eb3038160380e5b166db6db70e7cad51e5f238843c4f001e3480eaf072d8706db6dc59f2b52f91c421e2670095e072d87070230eab36db6e1cf95aa3cee47109338050f01d4e6db6e2cf95a9dc8e21256006bce45e0ce8e033dafe0670672a72a7a4ec0ce0cf6bd819c19c8bc19c8bc19c8bc19c19c19c19c8bc19c29d95380a722f0670670672a70a72270672a728725419ca9c29e76f033833953833907b9c62270a72873a8cdb6db6db6dbe5ceb54697c8e212870318
def a91 := o5 W D9 8 0xdf3b338df33ccf33a5e97d4f9b33a5f338de97c9f33c9f0e9a674bcef736db6db6f35a97c8e21275014093c549392724f11e2392745e49c93c4f24e49d17a2724e49c93a2f24e49d1392724e8bc9392788f11e23c4f88e49d078f1b6db6db6dceb52f9348e2127601ecdf0ea33a33a37a33a33c37a33a33a33c33c33a33b46f08ce8de8ce8df0cf0de8ce8dea4ea4f24f86c33a33a33a37a33c33a33a37a33a37a33a17c27c33a33a37a33a27c39e46744fb6cc8ce8dea4e7799b6db6db6db73ad51e5f2d11c4252e05ef9e1506706744f06706784f06706744f06744f06784f06744f06744f44f2e833a27833833833833833b44f00ce0ce89e89e013819d13d21d11e21f0506706744744f06744f44723419e11d11d11e11e13c19c19d13d11d833a27a23a27a43a239dde6db6db6db6dceb547998be471094381c145f615adab23b6cfad9b15395393a54f6c189db5dc54f6b9ad675ac62a7b51d69d8a9c8bc9d22f4748bed07153d9fe22f22fb3cc54e54eec7b022faecd50f8a9ca9e983117917953a3e6b37d6618a9e883153cf0695ac54f2478a9e1cb39fe22f2a73bac7659b6db6db6db7cb9d6a8f2f91c4252e07459c0ce0e819c0cf16019c0cf4f580ce067033819d1c033819ed57019c0ce067b69c067033819c0ce067033819d829c029c14e26829c14e2e019c0ce067428067b68c067033b9f63b1cdb6db6db6db6f973ad5688f2f91c4251005919c19c19cb80ce0cf4eb819c19c19c19c19c19c19c19d85380670a706715019c19dcf71d866db6db6db6df2e76ead4be471093b80cd709407054b54c0e0106c0e39e66db6db7cb9d7ab54797c8e2127800d3
def e87 := o5 W D9 8 0x127b76c49c9392705e49c93a2f45e09392745e49c93a2f44e49d17a2f9d24e49edd712724e8bd1392724f3c3893a0f87cc89c93a2f41e49d17a276db6db6db73ad4be471e8849d808de4e49c12724e49c939279c24e49c9392787bc49c93b6db6db6dc396a5f238f4424cc021b4e29e70538a714e29c0a714e29c538a714e29e1eb0a76db6db6db73b416a5f23884998045ecf6e78b386f8ec672ce59e33c67b39d63f8b3c678df0bf1b19cb3c672cf13cb3c5568cf13e33c4f879d19d1f71e066db6db6db73b956a5f23884a180773386f0ce19c338670ce19c53db960cf6718538a7868670ce19c3396728e19c53a470ce19e1e306714e77f9b6db6db6e32e75a97c8e2127601ba9392724e09392724e49e7093927877c49c93b6db6db6db9d6a5f23914424cc01ef5f2d94e2be53ca794e8bd17a2fc6ca745e7c94e2bedc34b6dbf4a794f2be53ca795f29d17a2f91f29e47c3b694e8bcefb22fb6ed29db6db6db6dceb52f91c5a212860211ce1bc338670de19c378670de19c3386f0ce1bc338670ce29c9786725e29c978a725e19c538670ce1bc938670de29c9784f0ce13e1d706714e43db6db6db6de6e75a97c8e212760234
def Q22 := o5 W D9 8 0x6fb7ed19e33c6f8ce1be33c678cf6f9adeb42fc6c678df19e33c6f8cf19c37c4f89f19e3786f8abd19e27c4268ce8fd8f1b36db6db6dc396aab2f91c4250c03e59c338670ce19c53dbee0cf6f78538a7868670de19c338670de91c3384f48e19c37867883c19c539e2e6db6db6db8cc396a5f238849d806be4e49c12724e49c939279c24e49c93927882c49c93b6db6db6dc396a5f23914424cc021b9c19c19d380ce0cf6f7819c19c19c19d380cec29c053833853833c188a23419c19c19e2071e266db6db6db6e270e5aaacbe471093b80d5670cf3819c538a7029c3386786067880c7879b6db6db6e33135a97c8e2126600f793893b127024e24e24e24e24e24e9c1271270e893893893893893c3fe624e24edb6db6db6dc396aab2f91c7e212770174b3db9e0de1bede31672ce59c3786f2ce4beddf12fb3ac4bc97d56e0de59c379672de4bcb392f9e2c1bca7c3f62ce4bcf0b36db6db6dc2dceb52f91c4250c03df9c378670de19c378670de19c338670ce19c9a29c338a7b76c29e1a19c378670ce19c278670df11e238670de19e1f706714e7839b6db6db6e1d0b5a97c8e212760201
def x51 := o5 W D9 8 0x15f2d94e2bee1b4a794f2be538af85f0be538afb85d29c57ca794f2be53ca795f29e17ab9694ea3d47cc7caca794f29e57a8fb84d29e53b6db6db6db9d6a8f3597c8e50c04394e2bc538a715e29c538af44e29cc3a2714e29c578a715e29c538a715e29c53ab8e14e29c6398f14e63c638c731e29cc390f14e29db6db6db6e04e75a9acbe472760209a715e29c538af14e29c578a714f09e138a714e29c538af14e29c578a714f0be138a718e31d478a714f09d47c4784e29e13b6db6db6db9d6aaf3597c8e4ec03df0a207c23c23c23c23c23c23a76640f887847710e103d03c5b08f08f08f08f08e2d8478478470ec23b6db6db6db6e75aa3cd65f238949dc06df7c3a8ce8ce8de8ce8de8cf0df0cf0de8ce8de8ce8de8cf0de8ce8de8ce8cf0cf0ce8ced1bc217a17a17e1b0ce8ce8df0cf0de8ce8de8ce8de8cf0ce8ce85f09f0ce8ce8de8ce8de8ce8de8ce8de89f113919d0bcf2736db6db6db6e75aaad1e5f23884a5c0c92e075bfe4de9bede726f8df6e9a37a6f4df1be37d9e6b21d5dbaabb46f4df1bedc726f8de9be8574f1e8de9be2b326f888d10f937a3fe3c8cdb6db6db6e75aaacbe471094b0113e760de019c1bc1bedcf033837833837837dbc606706f06706f06706706f06706f06706f06706f06706706723429ee03033d9de0a7b20c14f0683383783383383783383383383782792a0ce0de14e8a827833837833837833833c4360670a73c7cdb6db6db6dc39ceb55597c8e21287037793893893b127024e24e24e24e9c1271271271271272e093893893893c42e624e24edb6db6db6db9d6aab2f91c7e212770180
def L96 := o5 W D9 8 0x14f16053853a17853853c53853853a17853a17853c53853c53853c53853c53c5397429c29e09c29c29d0bc29c29d0bd09d0bc29d0bc29d0bc29e29c29e29c29e29c29e29e29d5a14e85e84e85e14e14f10e14e14e85e14e14e85f10f71d903e23b213853a17c439e666db6db6db6dceb5479fcbe471094381dd44890f10e90ea0f20e90e90e90e90f11b941d84874874e243c43a43a43a4397121d21d21cb890ea0ea0e5c4876db6db6db6dceb54797c8e210893b80ec57cb6338afb8cd19e33caf8ce8bd17c67c6c678cf19e578af94f29e33ca795f19e53ca715e8be47c6715f24ba33a2fb8bd23e2334a76db6db6db73ad51e7f2f884a18084738af0ce19c578670ce19c9786725e19c3392f0ce19c578a70ce19c538670ce29c338af24e19c33a870ce19c878a788bc29db6db6db6e04e75a9fcbe2127601f289103e21d03e21e21e41e21e21d890790788ac81e81e2d88788788788788716c43c83c8387621db6db6db6db73ad51e7f2f884224ee03573e15847847b89d08f08f09f08e09e0ec23c27c23c27c23c27c23c27c2797611e13e11e11e11e13e11e11e13e11e11e13e13c027423c27a07a07c43e0b08f08f08f09f10e46c23dc4684784704f0b611e13e11e13e11e13e11e13e13e493423c27c23c27c27ab9684784f88729611cf2f36db6db6db6e75aa3cd65f23884a1c0fde23827a23a2397111c13c13d11d11d11d11d11d11d11c6a88e41e41e41e41e41e88e88e2d44704f04f447447447447571c88e41e41edb6db6db6dc09ceb53597c8e21277021e89121e21d21d03e41d21d21d21d3890f10e90e90e90e5c4874874872e243a43a43a43a7669076121d21e9890edb6db6db6db9d6a8f2f91c4a2127701d8
def Y75 := o5 W D9 8 0x2f02f02f02f02f005e05e00bc0bc0bc0bc0be3805e05e5c02f02f02f02f02f896c05e05edb6db6db6db9db0b52f91c76212770192df0ec33837dcae86786786f86706f86786786f86f10cf0df0ce0df729a1db92d0cf0df0cf0df0df721a19e1bd0bd0be49f0d86786786786f867867927c36e3f5c6e86786f06f42f84f86706f927d0cf09f12ba19e13f0db8ad70fa19e1bd0bcf3f36db6db6db6e75aa3cbe5b23884a5c0dfb3837833833837833833837833837833833833837837806706f06f2e833837833837837dc9e06706f06712722f06722f12712722f06706706712722f22fb8cc0ce0de0ce0de44e0ce44e88e0ce0cf129819d11e0db89d70d819c1bc89c83db6db6db6db8139d6a5f2d91c4250e06cb9c1bc19c1bc19c1bc19c1bc19c1bc1bcba0ce0de0ce0de0df727819c1bc19c1bc19c19c1bc19c1bc19c1bc19c1bc19c19c19c1bc19c19c8bc29c8bc19c8bc29c8bc29c8bc19c19c19c1bc19c19c19c1bc89c8bc19c1bc89c8bc13c19c19c1bc19c19e24f033853907b6db6db6db6fc73ad51e5f23884a1c0eef386f0ce1bc3386f0ce19c378670ce1bc3386f0ce19c338670ce29c9786725e29c5392f0ce19c338670de49c3392748e19c33c4960ce29c87b6db6db6dc09f8b52f91c424ec0453be3b19c37dc8e8cf19e37c670df19e33c678cf1be33a2f45f29f1b19e33c678df19e3386f45f13e3386f926d19e27c48e8ce8bcf3b36db6db6dbf16a8f2f91c4250c04219c378670ce1bc338670de19c378670ce19c3386714e4bc3392f14e29c978670ce19c3386f24e19c93a470ce19e24306714e43db6db6db6e14fc5a97c8e2127601fddf1d4ce99d37a674cf1be33a674cf19e33a674de99d17a2f94f8d8ce99e33c6f4cf19d33a2f89f19d33a6f4ce93e23f26745e79b9b6db6db6dceb55497c8e212860208
def d15 := o5 W D9 8 0x6f87519d19d1bd19d19e1bd19d19da37886786746746f46786786f46746f46746f46fb9ec8ce8dea4ea4e85f86c33a33a33a37a33c33a93dcee46746f46752784f86746746f46744f89dc8ce89f739919d1bd49cf5b36db6db6db6e75aa3cbe5c23884a5c0c877c7533a674de99d33c6f4ce99d33c678ce99d37a6754ea9d17e3633a674ce9bd33c674cea9e27c674ce9bd33a4f89cc99d539eae6db6db6db73ad5545f23884a1808229e0d0a70a74a70a70a782f0a70a74a70a74a70a742f0a782f0a74a70a74a74a72e853a17853c13a13853a17853853a17a13a17853853b0a742f0a70a70a74a70a742742f0a70a780f8270a74a70a70a74a748725503e26f213853a439ea66db6db6db6dceb547a00be471094381b3cf85511d11d13d11d11e13d11d11d13d11d13e11e13d11d13d11d13d13cba88e89e88ed11d11e11d11d13d11d11d13d13c027223a27a43a23a07e0b08e88e88e89e90e5622391a88f08e88e88ee11e13d11d11d13d11d11d13d11d13d21d11cf4f36db6db6db6e75aa3ce05f23884a1c0df77dcd686786f06f87619c1bee63433c33c37c37dba686786f86786f86706f86786786f86f10cf0df0cf67fac8b433c37c33c37c17e1b0cf0cf0cf0df0cf0ce0df09e0df163a19e1be13e19c1be4a3433c27c4d6867480c7a59b6db6db6db73b616a8f2f91c4252e06739c1bc19c19c99c99edcf033933833933833833933833833833933833833833933833833933853dcce067b3ec14e14f0683383383393383383383393392392a0ce48e88e0ce0ce4ce0ce0cf133819c29cf4736db6db6db71473ad51e5f23884a1c0c0e4e24e24e24e24e24e049c49c49c49c49c49e3824e24e24e24e24e5c127127427127898c24e24e05edb6db6db6db9d6a8f2f91c822127701b6ce0de0df6e7819c1bc19c1bc19c1bc19c1bc19c19c1bc19c19c1bc19c19c19c19c1bc1bc033817dcbe067b3dc05e0ce0de0ce0de05f068338338338338378a38338a3833837833837a23833833c4be06702f3d0cdb6db6db6dc09ced85a97c8e212870314
def x96 := o5 W D9 8 0x267b9ac0de8e837dd3626726726f26fb79c4ce4de4ce4de4ce4cf74b899c99d937806f06f26726f26726726f22fba4c45f68388bc8beabf037933933937933837933937917dd0626722f9e5c0de4ce4de4ce49f149899c8bcf6736db6db6db6fd73ad51e5f23884a5c0d133837833837837c7419c1bc19c1bc1bc033837833833837837dbc606706f06706f06706706760de019c19c19c1bc19c19c8d0a706706f0a7ba3c14f06833837833833837833833833827833837c23a2b08e0ce0de0ce0de0ce0cf147819c29cf6336db6db6db70e7ead51e5f23884a1c0df338b38b3db9e06716706716706706716706706f06706f06706762ce019c59c19c19c19c19c59c29ee8b033da060a706706706f0a783419c19c19c19c59c51d150671270671670674470670678a2c0ce14e7af9b6db6db6db7eb9dbeb52f91c4250e061327ba3c24e24e85e24e24f745849c49d09c0bc49c49d0bc49c49d0bd0bc093893a17893893a17893a17893a17a13893a17a17c7449d0bc49ee87093a17893a17a1797449d0bc49d0bd09d0bc49d09e793093893a17893a07c50e42712742f40f12742f42742f6db6db6db6dceb54797c8e391094381d149c49d89389389381271271271271271271278e09389389389381271270e893893a13893893c50612712702f6db6db6db6e1cb54797c8e391093b80ea49c49c49c49c49c093893893893893893c7049c49c49cb824e24e24e24e44e24f13f849c49c0bdb6db6db6db73b7d6a5f238e4424ee03554e14f1c0a70a70a70a70a72e05385385391385385385380a70a74e053853853853853853853817853853c4f60a76db6db6db6dcecc5aa3cbe471093b80f14f89511d11d13d11d21e23d11d11d11d21d11d11d13d11d11d11d11d13e21d11d11d13d11d11d21d23d11e21d21d21d23d11d21d23d23c223a23a43a23a27a23a27c43c47a23a27a23a27a2797511d13d11d13d13cba88e89e88e89e88e89edb6db6db6db9d6a8f2f91c421c287036b
def u11 := o5 W D9 8 0xdf0ea33a33a37a33c33c37b08ce8de8df75d919d1bd19d19e19e19d19d1bd19d19d1bd19d1bd29d29e29f0d86786746746f4a7a36eb75d5e46746f4678674674a784f86706f94ac8ce89f753919d1bd13de87233a539eee6db6db6db6dceb547a28be471094b8198ef8ea674ce9bd33c678de99d33a678cf19d33a6f4cea9d53ca7c6c678ce99d37a678ce99d53c4f8ce99d37a6749ef41933aa73dccdb6db6db7005aa3cbe4710943010453c5814e14e94e14e94e14f14e14f14e14e94e14e14f14e14e14e94e14e94e94e5d0a70a78270a70a742f42742f0a742f0a70a74a70a74a70a78a70a78a70a74a70a74a74a736853a17a13a17853853c43853853a53a43dd660a74a70a740f79fc84e14e94e90e7b79b6db6db6db73ad5408f2f91c4250e077512243c43a43a83c83a43a43a43a43bcf65076121d21d3890f10e90e90e90e5c4874874872e243a83a8397121db6db6db6db73ad51e5f23884284ee03b12fa6a674ce99e33e3633a6765e99e33d2f4ce99d33b2f64e99e93c6764f49d93b2f4ce99d33d0f8ce99eeab26765e99d87bcee64edb6db6db6e75aa811e5f10943010544890f10e90f10e90ec0e90ec243b03b03bce64874874e243c43a43a43a4397121d81d81cd890edb6db6db6db9d6aa04797c421427701ab9f0aa23a23a27a23a27c23c27a23a27a23a27a23c23c27a23a23a27a2797511d13d11d11d11e11d11d13d11d13d11d13d11d21d11e21f058474872b111eea3423a23a27a23c23a23a23c23a23a27a23a27a23a27a23a27a27bcde4474874476db6db6db6dceb54ba3cbe471094381b6c4890f10e90ea0f20e90e90e90e9c4878874874874872e243a43a43a43a43a43bcd6690e90edb6db6db6db9d6a8f2f91c5421277019f
def T90 := o5 W D9 8 0x49c49d89381271271271271270e893893893893a7049c49c49c49de9b31271276db6db6db6e1cdf5a97c8e3f1093b80ba57cb6538af94f29e53da1eb23d49f1b29e53ca715f76ba5b769a53ca795f29e53caf94e2be47c8f94f23de974a7482c7c1a47dd9694edb6db6db6e75a97c8e3410943010a670de19c3386f0ce1bc339670ce19cb38672ce19c3386714f487833da1614e5c14e2d0ce19c338672ce51c3396714e9509e19c33bd260ce29cf7f36db6db6dbddceb52f91c424ec0475be766759d6799e67b42d767aa7cd99d6799d6793e4f99e4f7a3d33a40e3decdb6db6dbdd6a5f238849d4053e4e49c93824e49c9392744ef4589392705edb6db6db6f75a97c8e43109330077c9e2a49c9392748f11c939709392789e49c93c4f44e49c939272692724e89c93927058c49c93c4788e91e27a4724f11c78db6db6db6e75a97ca4471093b00f66716706716706716706716706706f0670670670671670671670671670671670670670670a70671670a7bb0c0ce2ce14f09e14f068338338938338538a3b84f108e0ce0cf09e28e14f08edb6db6db6db9dc4df5a97c8e2128702c39389389389391389389389381271271271270e89389389397049c49d3824e24e24e44e24f10f10e24e24f10edb6db6db6db9dbeb52f91c6a2127701d4
def P24 := o5 W D9 8 0x338670ce19c33ddf6b46d0c0ce91c339f366db6db6db8b39d6a7b2388499803c38db6db9d6a7b2390c424ac00b39c1bc1beef3033837833837837ddce06706f06760de019c1bc19c1bc19c1bc19c1bc19c1bc19c19c19c19ebc3053ddde067b45c14f649819c19c1bc29e0d06706f06706706706f04f45419c1bc29d1506706f06704f06706f0677acc0ce14e7cb9b6db6db6db8739dbeb52f91c4250e06f99c378670ce59c339670ce19c338670ce29e90f067b44c29c53c34338670ce19cb39470ce29d238670cef578338a73e4cdb6db6db71673ad4be471093b00f349c49c49d89381271271271272e09389389397049c49c49c49c49c49deab31271276db6db6db6dcedf5a97c8e3f1093b80c06fbb9d19c37c678cf1be33c678cf771aedf4678cf1be53e3633c6f8cf19c37c4f0df261a33c4f8cf1be27bd4e8ce9098f8f36db6db6dc39beb52f91c4250c03e59c378670de19c338670ce19c53d30e0cf5df8538a7868670de19c338670de91c3384f48e19c378677a8c19c539f166db6db6db8b4396a5f238849d8076f3833833a7019c19ebbf033833833a7019c19d85380670a70670678311446833833833bd3e3e1cdb6db6db6dc4e1cdf5a97c8e2127701aa
def B83 := o5 W D9 8 0xce19c338670cf789ad234303394748e7d39b6db6db6e2ce75a9e88e2126600f093893913913de2e127127024e24f8c1271271270e893893893893913893de067afc24e24e05edb6db6db6dc59ceb52f91c862127701a49392724e09392724e49e7093927bc4c49c93b6db6db6db9d6a5e2390c424cc01ef28db6db9d6a7a2390c424ac00b927a61c49c9392705e49c93a705a0939272692724e89c93972ecf4e92724f4798939272e22724e49e79b1278b2cf5b817927485c7d1893de1605edb6db6db6e75a97c8e431093b011b49c9392724e49c9392748e1c6db6db6db73ad4be582388499803163ca1ca1ef035a3ea10a1ca1c143a439439f3e287287487487287287bbfc50e1601adb6db6db6dc59ceb52f91c42202770182a4177d8381c6db6db9d6a5f2390c4220267008c
def P81 := o5 W D9 8 0x127127127127127127127127127024e24e24e049c49c49d3824e24e24e24e24e5c1271272e093a13893893bdbe12712702f6db6db6db6dceb54797c8e431093b80ff67167167bbcc0ce2ce2ce5d06716706716716700ce2ce0ce0de0de019c1bc19c19c59c19c59c19c19c19c59c19c59c19c19c19c59c29ef37033da7e0a706716706706f0a783419c19c19c19c59c51d150670a706716706706f4470670677b6c0ce14e7dd9b6db6db6db8139dbeb52f91c4250e072d27127127127127127127024e24e049c49c49c49e3824e24e24e5c1271272e093893893913893893bdae12712702f6db6db6db6dcedf5a97c8e3b1093b80f35e5ebc9d1beef75dd68df74ba37c6fb74d1be37c6fb4ed64da37c6fbb6d5e5aad746f8df1be89750bebb1d267a37cf468df1699ed346f487c7db9b6db6db6dcedf5a97c8e212960237ce2ce2ce019c1bc19c19c59c19c59c59d3a0ce0ce0ce2ce0ce2ce0ce0ce0ce2ce14f795819ed2f0538338b3833837853c1a0ce0ce0ce0ce2ce28e8a8338538338b3833837a23833833bd9e0670a73eccdb6db6db6dc59cedf5a97c8e2128702f4938938938938938938938127127024e24e24e24f1c1271271272e093893a7049c49c49c89c49c49decb093893817b6db6db6db6e76fad4be47218849dc079b7ddce0de59edcf167bc8c59cb386f0de59ef1b5e1eb4cd695ac97578eab4c1bcb386f2cf265af07167a16d3cf837c59e7b1c1bd21b1f5e6db6db6db8b39d6a5f23884a180883386f0ce19c338670ce19c53de2e0cf6938538a7868670ce19c3396728e19c53a470ce19ef1f06714e7d59b6db6db6e2ce75a9788e2127601ba
def g68 := o5 W D9 8 0x50f7ad891c13ef57123923927923923923943923923923927923927923923927a43923923943947947828728f24748728728728f24724728724724f24724f487bd4c48e49e48e49e49e3d24724f24724f24724f6db6db6db6e04e75a97c8e210e94381884f28728704f04f04f2872872872872874874872872870e943827827b6db6db6db71673ad4be47108749dc054621c13e21e21e21c13c13c13e21e21e21c443c43827827c43c43c4397221e21c3b10e09e09edb6db6db6dc3a04b52f91c421d277019e88e88e5c44702f02f44744702f44744744702f02f02f02f02f4474474474474476db6db6db6e04e7602d4be471093b80bcef87519d19d1bd1bc233c37a33c33c37a33a37a33a33c33c33a33a37a33a33a37a33a37a53a53c53e1b0ce8ce8ce8de94f7a5919d1bd19e19d19d29e13e19d19d1bd19d19d1bd19d1bd13deef233a539f966db6db6db6dceb547a30be471094b8180678b019c19d29c19d29c19e29c19e29c19d29d29c033833c53833833a53833a53a5397419c19c19c19c19d0bc19d0bc19d0bc19c19c29d853c53833833853b4a7014e84e0ce14f10e0ce0ce94e90e4a833a53853a07bdd64270a74873f1cdb6db6db6db9d6aa34797c8e21287036399ef43133c37837c3b0ce4cf79d899e1be19e1bd826726726786f26786f86786726786f26786fb51d64f899e1be19e1be29f0d86726786f86786f26786726784f26794dd0cf0df09f0ce4cf297a19e1be13dee7433a4463f0cdb6db6db6db9dbeb54797c8e21297033cce0de0ce0ce4ce0ce4ce4ce019c99c19c1bc19c99c19c99c99cba0ce0ce0ce0ce0ce4ce0ce4ce0ce4ce14f79f819ed43053853c1a0ce0ce4ce0ce0de0ce0ce0ce4ce48e4a833853a23833833933833933833bdc60670a73efcdb6db6db6dc59ceb54797c8e21287033c
def O60 := o5 W D9 8 0x49d1382f24e49d382d049c93d7c624f511893a2724e1da4cd3a49c93d80e24e9c24e1d44e49ef7b4f7e24ecc8b6cf8381792748ac7e9893dec605edb6db6db70e5a97c8e3b1093b011e490132f7707038db6db872d4be471d8843c4ce012dc6db6e1cb53b91c7621256005993893d266127127127227127127024e24e4d127127127127127a4bc24e24e24e049c89c49c0bc49df03093893817b6db6db6db6e7672d4be471d8849dc079a9c3b7b5a74538a7b01c29c538a714e5c24e0bc538a7660740a714f567853d21e14f5678539705392714e29c53cf7605f3db853cade8b5cf7f8178a7489c7e79b6db6db6dcece5a97c8e212760262938a724e29c53814e29d70538a714e29c178a77bec29db6db6db6e22ce5a97c8e21266011893dec624e49c93a4788e49d9392724f3dd89392745e89c93b2724e49d1792724e89c9392764e49c93c4748e91d27a4724e91c78db6db6db6e75a97caa471093b0100c9c9392724e49c9392724f11e23871b6db6db6e1cb52f9548e2126600db
def g84 := o5 W D9 8 0x11e11e11e11e11e11e42def681423d847808f08f08f08f3f7c11e11e1d08f08f08f08f4e047847df3608f0b02c6db6db6db6e1d025a97c8e210f13b80ed670ce19c338670ce19c997bba1819c33c470ce19cfdb36db6db6dc3a04b53b91c424cc022d27be4c24e64e24f7c7849c49c8bc89c8bc49c49c0bc49c49cc9cc9c093993993da9e12712722f1271272271273273272e893993893df1612732712722f22722f12732722722f1271279f1c24e50ef8f889c49cc9ca1c49cc9c89c8bdb6db6db6db8139d6a5f238ec4250e06a927127227227a60938938127127127c609389389387449c49c49c49c89c49ca47c6c24e24e05edb6db6db6dc59ceb52f91c762127701a593893893b3049c49c49d3824e44e24e24f8c127127024e24e24e24e1d1271271271272e093913893817893be2e12712702f6db6db6db6e1d025a97c8e3b1093b8100d385397029c29cd814e14e1d0a70a70a70a7014e14e24e14e24e14e14e029c29c29f1814e14e2d0a70a70a70a702f0a702f0a77c4c14edb6db6db6dc09cece5a97c8e212770227be0d7bf993a2f64f72f917b27b5ad6a5832745f5f3aa2722f45ec9cbb49bad5f327bdcd7b7993a2f2ea2f64ec9e7c34ae68b7cf87917b2748bc7eb993dece45edb6db6db6e75a97c8e3b109430132e24e049c89c49c49c49c49cb824e24e24e9c1271271271271270e89389389387449c49c49c49c49ca41271271277c2c24e24edb6db6db6dc39ceb52f91c76212770207
def m58 := o5 W D9 8 0x17ddaf2716fbecd7d58b796fb79c5bcb796fb98d72b8b7df2ebe1d6b9ad63594eafed57daa2f16fa30c5be4eb5ebe2df433a7cf4aee8bacfa18b7a46e3fccdb6db6db70273ad4be471094b012b6706f06f00ce0de0ce0ce2ce0ce2ce2ce3d0671670671670670670670670671670a7bedc0ce2ce14f7c9819ed5b053853c1a0ce0ce0ce0ce2ce28e2a8338b38a3deb60670a72470670677cfc0ce14e7f79b6db6db6db8b409ceb52f91c4250e05f527127127127227127127024e24e24f8c1271271272e0938939b049c49cb824e24e24e24e44e24e05ef9d849c49c0bdb6db6db6db8139d6a5f2390c424ee03d99c1bc1beef3033837833837833837833b06f00ce0de0ce0de0ce0de0ce0ce0de0ce0de0ce0ce0ce26853df5e0670a7be0c0cf6b7829eca3053c1a0ce0de0ce0ce0ce0de09e2a833837817833837853d0c604f06706f0677cdc0ce14e7f59b6db6db6db87409ceb52f91c4250e06c927127127127624e049c49c49cb824e24e24e5c1271271271271271277cccc49c49db6db6db6db8139d6a5f238fc424ee0301beee706f2e86fbb9c1bdb81bc3786fb78c1bc3786fbe9d5f9afa306fbe3d7bfabef55de0df51583786f0df7cf837c9cebd5d3e5837a762e73e5e0de9198fe736db6db6dc3a04b52f91c4250c04c19c19c19c3a0ce0cf5df819c19c19c19c19c19c3a0ce0ce0cec29c053853d3029c19c19e0c0561a0ce22833833be4e3f8cdb6db6db6dc4e1d025a97c8e2127701f993893893893893b127024e24e24e24e24e1d1271271271270e893893893893be46624e24edb6db6db6dc3a04b52f91c7e212770198
def l85 := o5 W D9 8 0x123927923927827c2a48f08f09e48e49e48e49e48e48e49e49e5d24724f24784f24724724724724f24724f24784724724f2472872472872b091efdb443e0b08e48e48e49e48f08e48e48e49f08e48e49e48e49e48e48e49e49efaf891ca1c91db6db6db6db73aed6a8f2f91c4250e06e112243c43a43a83c83a43a43a43a7121e21d21d21d21cb890e90e90e90e90e90efad9a43a43b6db6db6db6e75aa3cbe47188849dc067e67bd0c4ce4de0df7e9899c99c9bc9bc133de7626726f26726f26726f26726706f06f26726f26726f26726f2a7bf3c54f6b38a9c8beaff037933937933937933837933937917df862672a79f5c0de4ce4de4ce4de49efab899ca9cffb36db6db6db70273ad51e5f23884a5c0d633837833837837a7419c1bc19c1bc1bc033837833837837806706f06706f06706706706f06706f06706706706f06706f06723429c19c1bc29efcb053c1a0ce0de0ce0de0ce0de0ce0ce0ce09e0ce0df08e8ac23833837833837833837833bea60670a73fdcdb6db6db6dc3a04b54797c8e21287039a93df96127127527127527127bcdc24ea4e24e24e05e24e24e85e24ea4e24ea4ea4e049c49d0bc49c49d49d49c093a93893a13893a93a93a7449d49c49efc7093a93893a93a9397449d49d49cba24e85e84e85e24e24f3e9849c49d49c49d49d21df4f213893a93a43893a93a13a17b6db6db6db6e75aa3cbe471d884a1c0faa4e24e24e24e24e24e24e24e049c49c49c49c093893893c7049c49c49c49c09389387449c49d3824e84e24e24e24efa5849c49c0bdb6db6db6db872d51e5f238ec424ee04334e14f1c0a70a70a70a70a70a72e05385397029c29c29c89c29c29c29c29c053853a7029c29c29c29c29c053853817853853853be8e0a76db6db6db6dcece5aa3cbe471093b81154f89511d11d13d11d21e23d11d11d11d21d11d11d13d11d11d11d11d13e21d11d11d13d11d11d21d23d11e21d21d21d23d23c223a43a47a23a23a43a23a27a23a27c43c47a23a27a23a27a2797511d13d11d13d13cba88e89e88e89e88e89edb6db6db6db9d6a8f2f91c421d287036b
def A33 := o5 W D9 8 0x381c6db6dc396a8f3b91c7e21267006e93893893893893893893893a7049c49c49d3824e84ec49c49c49c49e41c49e03c49e41e41d1b20f20e1b6db6db6db872d51e5f2b91c424ee037fbdc3a119d1bd19e19e1bd19d19d1bd1beff3233a37a33a33c33c33a33a37a33a37a33a37a33a53a53c53e1b0ce94f46dfdebf9c8ce8df0ce8ce8df0cf0ce0de94f09f0ce89f7ef919d1bd19d1bd19d13df77233a53a0166db6db6db6dceb559a3cbe471094b819759cb79670df1d2ce59e379672ce59cb396f2cf19e339a734e59cb396f94f8d8ce59e3396734e59cb796789f19ca7bee62ce69d00736db6db6db9db8b52f91c4250c04154e54e14e54e14f16053853c53853c5385395385385395385395395397429e29c29c29c29c29c8bc89c8be09c29c29c8bc29c29ca9c29ca9c29e29c29e29c29ca9c29ca9ca9cda14e45e44e45e14e14e14e54e50f7f5a21c29c29ca9c29c83df6f113853953943a0066db6db6db6dcec85aa3cbe471094381dd44890f10e90ea0f20e90e90e90e90efb5941d84874874e243c43a43a43a4397121d21d21cb890ea0ea0e5c4876db6db6db6dceb54797c8e210b93b80ec59cb3a2fc69678cf8d8ce59d979672ce59d97c67c5e59d9396764f89f13c6764ecbcb39672ce59efe360f8ce59d9796761efb3993b6db6db6db9d90b54797c4250c041543c4910e50e50f10ec0e50ec143b03b03bec62872872e143c439439439438f0a1d81d81cd850edb6db6db6db9d90b54797c421727701a9
def n78 := o5 W D9 8 0x926036094228102b0380e600e6db6db713872d51e5f238843c4f001a724128409c1cc00c1b6db71689ad4be471087899c027e481286260997ff98381636db6dc396a8f2f91c7e210f13c005fe7c03c19c33c4f0ce19c338670cf13c33c4f0cf803afff487c286789e19c33c4f0cf03c27c4788f13c33c4f0cf13c3386789f11e43c47408cdb6db6db70e5aa3cee471093b0114670ce19c33e016c00d0c0ce19d238670ce80f9b6db6db6e2d0e5a9dc8e2126600fbe36db70e5a9dc8e431092b002cf300307023101b36db6e270e5aa3cee4710933804c7070202e6db6e2d135a9dc8e212560073
def N46 := o5 W D9 8 0x670de19c3386f0ce1bc338670ce19c3386f0ce19c3a29c53c343386f0ce29e9870670ce19c27c470ce1bc3386f88e19df8706714e81f9b6db6db6e1cb55297c8e21276021793893893893893893893893a7049c49c3a24e24e84e24e24e24e24e24e24ee11c49e11c2c6db6db6db6e1cb54797cac471093b80cce706f06f93fc0ce0de0ce0de0ce0ce0de0ce0ce0de0ce0de0ce0ce0ce0ce0ce0de0ce0ce86853e066067c0bc14e14f06833837833833837853913827b454027833837833837833827bf0604f0a740ecdb6db6db6dc421cb54797c8e2128702ef9389389389389381271271271271270e893893893893a7049c49c3a24e24e84ec49c49df7f3127451b6db6db6db872d51e5f23900424ee036f9c19c3a0ce0ce0cf279819c19c19c19c29c29c053833833c188a00670677dec81b9b6db6db6db89c416a8f2f91c424ee03011f813a21e21e23e21c23c23e21e21e21e23e21f01f602e907c1621e23e41e21e23c23c23c23dc4a221e23e21e23e21e23e21e21e23e21e41e21d033443c47c43c47c47a7621e23e23d3b10f11f10f11f11f809a21e23e41effb443a58db6db6db6dc396a8f2f91c421e28703598f08f08fc08d80da0508f08f611e023c23c23d02f04784784787423c23f00f0478581636db6db6db716872d4be47108789dc063a480998058381c6db6dc396a5f2390c421e2670096
def i36 := o5 W D9 8 0x3383383387419c19f05b03383383383387419c19d85380a7067067067067067c15c8299b6db6db6db89c396a8f2f91c3e4ee031b9c338e8670ce19c338e8a714e0538670ce19f053209e6db6db6db8b44d6a5f2387c998045f982982a104b36db6e270e5aa3cf0470f9338047f054208e6db6e2d135a9e08e1f2560073ce1bc338670de19c338670ce19c3386f0ce19c538a7868670de19c3386f0ce19c3386f88f11c3386f0ce1bc3386789e19c53c476db6db6db872d51e5f2387c9d8080a4f823849c49eedf093893a13817893893dbd61271276168127affc24f519849c49e98f093a13893d81e127472a3327449c1dc10d81f849d1c12707449d1c127c05d3ed849e57b093c9de1278bccfcb80bc49da086127c0ec24e9636db6db6db70e5aa3cbe471f884a1c0d324e44e24ec49c09389389389389387449c49c49c49df9331271276db6db6db6e2d0e5a97c8e3f1093b80a3c9c49c49c49d89381271271271271271270e893893893893bf16624e24edb6db6db6dc396aa52f91c7e21277015f
def S38 := o5 W D9 8 0x670cf3819c338a714e0538670cf0c0ac6867c1dc8319b6db6db6e2d135a9748e21266011394c1dc1508c417cdb6db89c396a8f3b11c424ce0137282a020b66db6e2d135a9d88e212560079ce0cf1c067067b7bc0ce0ce0ce0ce019c29c29c053833833833c180ce0cf17b905736db6db6db71489ad51e5f238849dc060a4983582500e0380e038fcf90530380e0398338de736db6dc4e1cb54797c8e210f93c0089c904a038038fcd904f070398318dbf36db6e2d135a97c8e210f933806c7306305423104b36db6e270e5aa3cf04710933804c7054208e6db6e2d135a9e08e212560073
def S53 := o5 W D9 8 0x670670670e83383383383383387419c19c29c29e98c29c053833833833c180ac3419f01b033bfa6420cdb6db6db6dc5a270e5a97c8e2127701bfce0cf1c06706706700ce0ce0ce0ce0ce0ce0ce14e14e029c19c19c19c19e0c0670670677f3c83f9b6db6db6db8b44d6a8f2f91c424ee035f9c338769074e867b7bc19f0930670cf83f8338670ce29d981d029eac7067a8dc29c9386793cd845833e0d6c16d3ef833cafe8becfe58178a7423c83d9b6db6db6e2d135a97c8e212760249ce19e70338a714e0538670cf0c0cf847907736db6db6dc5a26b52f11c424cc01ef282a107336db71689ad4f4471092b003b490041bc1cc21c4c6db6dc5a26b52f91c4220267009fe0e041acdb6dc5a26b53d91c424ac00e79c19c19d380ce0cf83f819c19c19d85380a70670670678301586833833833e0f6419cdb6db6db6dc4e1cb5479748e212770189
def o63 := o5 W D9 8 0x487487c2ed845a84487487487011e90e90e90e84f823c23d21d21d21c3a90e90f85b921c2c035b6db6db6db8b4396a5f23884404ee034d2404cc2cc1c0e36db6e1cb52f91c862110133804b670ce19c33e166c21d0c0ce19d238670ce84d9b6db6db6e2d0e5a9ec8e2126600fbe36db70e5a9ec8e431092b002ce706f06fb7ec0ce0de0ce0de0ce0ce0de0ce0cec1bc033833833837833833837853e156067c1cc14e14f06833837833833837833833833837a23a2a0ce09e88e0ce0de0ce0de0ce0cf183819c29d09736db6db6db714872d51e5f23884a1c0bc64e24ec49c49c49c093893893893893893893c7049c49c49c49d3824e24e1d1271274271271278c0c24e24e05edb6db6db6dc396a8f2f91c822127701dace8e033e1464713a0cf84fb09b612e067067bb8c0ce0ce0e833e1064713a0cf839819c19c19c19edf3033853b074053d61e067a8ec0ce0cf4c9829c89c19d0dc1bd82f915c13c0cf817b01f4fc6067960c0cf27b819e2ff3fb602f0a7424c8459b6db6db6db89c396a8f2f91c4250e06ef9c19e907033833833833a7019c19d85380a70670670678311446833833833bfae421cdb6db6db6dc4e1cb54717c8e212770189
def A21 := o5 W D9 8 0xdf6fd837e1b60de1bc3786f0df869b0c7613ec25d823ac0b560e0df52183786f0df27fb0bf06fc09d3f5837cb168c6d005837a47e42bcdb6db6db716872d4be4710943010ce70ce19c3386714f867833e12614e29e1a19c378670ce19c37a470ce13d238670de19f0d706714e8559b6db6db6e2d0e5a9788e2127601afce19c33867c32d847a1819c33a4748e19d0a736db6db6dc5a1cb53d11c424cc01f727227227c33c24e24e049c49f1824e24e24e24e1d1271271271270e893913893e176127800c24e24e05edb6db6db6dc5a1cb52f91c862127701c593927049c9392724e49e709392724e49f0cb12724edb6db6db70e5a9788e43109330086ca36db70e5a9e88e431092b002e49d1382f24e49d382d049c93d80624f51f893a2724e1da40d3a49c93d80e24f51f89387513927c08d3f3893cb0e8c5cffd81792748ec851893e18605edb6db6db70e5a97c8e431093b012449c9392724e49c9392724f11e23871b6db6db6e1cb52f9608e2126600db
def Y72 := o5 W D9 8 0xce19c338670cf87dad8743033a470ce8619b6db6db6e2ce75a9dc8e2126600f0e36db6e75a9dc8e431092b002cf038db6db73ad51e77238fc424ce00dd1f12a43a43a47a43a43c47a43a43a43a43c43a43a47a43a83a43c83e0b10e90e90e91e90e11e90ed23c243c43c47a43a43a47a43a43a47a43a83a43a17e48748f48f4ea43a47c43c47a43a47a43a47a4797521d23d21d23d23f0ef243a47a8395890e5636db6db6db6e75aa3cbe4710878a1c0e4f3c54338674ce19c33c4f0ce19c338670ce19d3386744e89d13e14338670ce99c33a2748e89e23c4f0ce19d278670ce93d23a2748e85d9b6db6db6dceb5479dc8e21276021ac39d86fa37c6fbbad1bf0af46f8df1be37dbfe8df853b04b582eac4d1bea4746f8df4cba37c6fc0dd815a7ef46f963d29da50346f8c7d00ba37a48642dcdb6db6db70e5aa3cbe471094b0128e706f06f00ce0de0ce0de0ce0de0ce0de0de9d06706706706706706f06706f06706f0a7c38c0cf84d829c29e0d06706f06706f06706f06706706706f44745419c13d11c19c1bc19c1bc19c1bc19e013033853a1666db6db6db6e2d0e5aa3cbe4710943818c49c49c49c49c49c49c49c49c09389389389381271271278e093893893893a7049c49c3a24e24e9c127427127127127803c24e24e05edb6db6db6dc396a8f2f91c8621277021f
def P20 := o5 W D9 8 0x24e24e24e24ec49c093893893893a7049c49c49c49c49c49e01f31271276db6db6db6dceb55297c8e3f1093b80afe70de19c33a670ce19d338670ce19c338670ce99c338670e8a714e4d0ce19c53d21e0ce19c338a788e19c33a6748e19e01b06714e8699b6db6db6dceb55297c8e2127602179389389389389389389389389389397049c49d09c49c49c49c49c49c49d11c2c6db6db6db6dceb54797cac471093b80bae08f008f047e21e047823c11f7cf811e08f047823c11e08f047905c41d6c9acaf405047823d823db047b047823c11e08f047a19e047823c1d047823d15047823c11e0e823c11e0e823c11e08fc40c08f0580b1b6db6db6db6e1ce75aa3cbe4710878a200c663ca1ca1ca1f10b5b1e814a1d943808f287432c50e50e5c28708f08f287287c3fc50e16058db6db6db6dc59ceb52f91c421e277019aa404cc3ec1c0e36db6dceb52f91c86210f133804ac90a40c4c1330f730702c6db6db73ad51e5f238fc421e27800bfc19c033833e1fe067067067be6c0ce0ce0ce0ce0ce0ce0ce0ce4661eeb62d655a0c06706704f04f04f04f04f067067067431cdb6db6db6dc39ceb5479dc8e212770208
def g65 := o5 W D9 8 0x19d837806706f06706f06706f06706f06706f06706f0670670670a7c4ec0cf899829f12b033db2e0a7b2cc14f06833837833833833837827833837827e21e06706f0a7a1ac09e0ce0de0cf021819c29d0e336db6db6db7168739d6a5f23884a1c0bff127024e44e24e24e24e24e5c1271271274e09389389389389387449c49c49c3a24e24e24e24e24f885849c49c49e03f093893b6db6db6db70e73ad4be47218849dc08330338033819c0ce0e819c0cf89980ce067033df4e033819c0ce06703383a067033819c0ce06760a7606760a760a7033819c0cf0300ac1a06710a067053819c0cf01b90df36db6db6db6dc4e1ce75aa3cbe47109440151e70670670e83383383383383383383387419c19c29c29e580cec29c053833833833c182a4b019c29c19e03321b66db6db6db6e2d1373ad4be471093b80f061270127093e256093849c24f7d1824e127093909c24e127093b093b61276127093849c24e12709383a127093d8e6093849c24e0e849c24e0e849c24e127093e20e093849c24e12780bcc24e1276db6db6db6db8739d6a8f2f91c7e2128802ef93893913893b127024e24e24e5c12712712712712712780acc49c49db6db6db6db8b39d6a5f238fc424ee02a727c48c24e24f7d7849c49eeef093893893817893893dc06127127616812712723449c49c49e99b093a138939394f3a3a24e56093d83e12747049c9cc47d88d849c9c12727049c9c1271279fcc24e24f283849e323404e02f127686b849f117093958db6db6db6db9d6a8f2f91c7e21287038593893893b127024e24e24e24e24e24e9c1271270e893893893893893c046624e24edb6db6db6dc396a8f2f91c7e212770180
def P69 := o5 W D9 2 0x18a1b0eb5feebf5d7dfaf4f5e8ebccd75fae9f5cfeb9bd72dae0f5c16b6dd6d7acbf585eaccd527a9b7535ea68d469a8c7513ea1dd407a5974a7e943d19da32f409649ac92590eb36db6db6db9d6a8f2f91c4254c0541bda3a01bf13f5e86bc9c0de4e837df66bf4d7d581bd1d06fbbdc0de0df73581bd1d06fba6c0de8e837837837dc0e06fc4dd615b12f624eb67d6cdacbb596eb08d58f81bea4b037837d33e06f06f06fa00d889b0f3037d136a1cd437a7f7037cb2606f942c0df195a047037a48e439cdb6db6db6dc39ceb54797c8e2129703ed
def X : List (List (List (N8 × Nat))) := [[R94, Z69, N71, K14, h68, J70, s15, s74, Q94, V25, t42, D51, B45, C95, S12, z95],
 [T26, y10, G23, X86, Y20, L74, p72, J83, N39, f67, C41, F84, k82, C96, s93, W47],
 [O26, l64, j22, m48, M20, x31, M76, m23, G73, r37, D61, S24, F95, V73, N74, t76],
 [e92, f40, N59, Q39, S45, U20, R29, h75, V53, i87, n28, N25, T69, P42, i19, q34],
 [v44, m30, s98, u68, N69, X38, v83, j50, T61, e29, b40, Y57, J72, I29, V91, r38],
 [v42, n88, i91, L92, u90, e40, D29, D15, o67, A25, q61, N27, z50, I18, O74, L13],
 [d66, f39, P76, o32, M23, o93, a25, E34, X32, i38, I54, q48, k73, Q10, q54, q21],
 [g79, R45, o19, P96, p40, a30, q53, z28, O49, V69, T76, C17, n12, k65, p77, d34],
 [W45, Y18, a87, i96, d81, v71, g57, e19, E23, H36, I72, l84, O84, v14, M88, d68],
 [r42, Z79, A81, x72, E53, T55, D47, W94, Z42, d46, F70, T20, L35, N16, a89, s65],
 [m70, Y52, F14, Y10, M29, I32, O83, B67, P90, P86, z98, Q19, b31, w24, M86, t66],
 [Z38, L31, B46, V40, r89, L70, I35, M43, S61, G55, o79, G75, f59, s36, A48, C76],
 [C77, T95, b77, Z72, Q37, W34, x30, U41, l70, J97, i39, q32, R50, n44, d95, S36],
 [n69, I50, L95, p48, Y54, T84, t30, z11, p44, H45, X51, o29, M31, m84, S10, t43],
 [O16, g95, y59, L44, Y98, D22, F75, N47, C23, o52, v59, h84, u97, H46, v68, J34],
 [J45, J20, m33, w21, w63, f72, B80, D59, z96, S77, r22, b28, s59, U93, B41, X43],
 [S82, A53, r77, w96, l58, l98, s46, n31, u85, U30, d11, g16, w34, h43, U32, j38],
 [k44, V10, u74, U56, K83, C30, G17, f57, x79, f85, J95, S11, t72, n59, g21, O53],
 [S95, b74, g97, h79, q75, k85, J71, u52, b96, m51, o54, u48, t57, s20, G85, G99],
 [Z52, S99, j84, T15, a88, E43, F13, w89, E10, o40, S63, W29, g45, A16, T88, y81],
 [J52, B95, e13, f56, L54, o24, t67, v69, j16, g28, W25, O70, Y45, A63, F90, U21],
 [F10, t54, p34, Y90, E15, n72, Q54, H16, e80, o14, n87, F35, y17, K42, e48, t83],
 [q23, v60, E40, z84, N73, b73, Q87, W59, x88, K75, G63, f70, t14, a91, e87, Q22],
 [x51, L96, Y75, d15, x96, u11, T90, P24, B83, P81, g68, O60, g84, m58, l85, A33],
 [n78, N46, i36, S38, S53, o63, A21, Y72, P20, g65, P69]]
def d5 : List (List (List N8)) := w3 X
def P : N8 × Nat → Bool := v7 T d5 N0
set_option maxHeartbeats 0 in
theorem Z37 : R94.all P ∧ Z69.all P ∧ N71.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem B2 : K14.all P ∧ h68.all P ∧ J70.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem I7 : s15.all P ∧ s74.all P ∧ Q94.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem W1 : V25.all P ∧ t42.all P ∧ D51.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem E68 : B45.all P ∧ C95.all P ∧ S12.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem G76 : z95.all P ∧ T26.all P ∧ y10.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem j45 : G23.all P ∧ X86.all P ∧ Y20.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem J79 : L74.all P ∧ p72.all P ∧ J83.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem N62 : N39.all P ∧ f67.all P ∧ C41.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem I57 : F84.all P ∧ k82.all P ∧ C96.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem E24 : s93.all P ∧ W47.all P ∧ O26.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem j17 : l64.all P ∧ j22.all P ∧ m48.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem K67 : M20.all P ∧ x31.all P ∧ M76.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem p23 : m23.all P ∧ G73.all P ∧ r37.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem f22 : D61.all P ∧ S24.all P ∧ F95.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem z76 : V73.all P ∧ N74.all P ∧ t76.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem w85 : e92.all P ∧ f40.all P ∧ N59.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem l73 : Q39.all P ∧ S45.all P ∧ U20.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem H56 : R29.all P ∧ h75.all P ∧ V53.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem o76 : i87.all P ∧ n28.all P ∧ N25.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem x24 : T69.all P ∧ P42.all P ∧ i19.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem i51 : q34.all P ∧ v44.all P ∧ m30.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem A49 : s98.all P ∧ u68.all P ∧ N69.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem t39 : X38.all P ∧ v83.all P ∧ j50.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem M49 : T61.all P ∧ e29.all P ∧ b40.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem r14 : Y57.all P ∧ J72.all P ∧ I29.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem q33 : V91.all P ∧ r38.all P ∧ v42.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem t97 : n88.all P ∧ i91.all P ∧ L92.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem z66 : u90.all P ∧ e40.all P ∧ D29.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem K29 : D15.all P ∧ o67.all P ∧ A25.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem O28 : q61.all P ∧ N27.all P ∧ z50.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem p76 : I18.all P ∧ O74.all P ∧ L13.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem z97 : d66.all P ∧ f39.all P ∧ P76.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem r84 : o32.all P ∧ M23.all P ∧ o93.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem y48 : a25.all P ∧ E34.all P ∧ X32.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem u65 : i38.all P ∧ I54.all P ∧ q48.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem O90 : k73.all P ∧ Q10.all P ∧ q54.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem R88 : q21.all P ∧ g79.all P ∧ R45.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem n71 : o19.all P ∧ P96.all P ∧ p40.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem o86 : a30.all P ∧ q53.all P ∧ z28.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem n43 : O49.all P ∧ V69.all P ∧ T76.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem U31 : C17.all P ∧ n12.all P ∧ k65.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem O92 : p77.all P ∧ d34.all P ∧ W45.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem Q57 : Y18.all P ∧ a87.all P ∧ i96.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem t64 : d81.all P ∧ v71.all P ∧ g57.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem m69 : e19.all P ∧ E23.all P ∧ H36.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem I46 : I72.all P ∧ l84.all P ∧ O84.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem W10 : v14.all P ∧ M88.all P ∧ d68.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem K10 : r42.all P ∧ Z79.all P ∧ A81.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem E39 : x72.all P ∧ E53.all P ∧ T55.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem E84 : D47.all P ∧ W94.all P ∧ Z42.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem r12 : d46.all P ∧ F70.all P ∧ T20.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem z26 : L35.all P ∧ N16.all P ∧ a89.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem P98 : s65.all P ∧ m70.all P ∧ Y52.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem p98 : F14.all P ∧ Y10.all P ∧ M29.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem j15 : I32.all P ∧ O83.all P ∧ B67.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem M63 : P90.all P ∧ P86.all P ∧ z98.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem d90 : Q19.all P ∧ b31.all P ∧ w24.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem j51 : M86.all P ∧ t66.all P ∧ Z38.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem n54 : L31.all P ∧ B46.all P ∧ V40.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem A51 : r89.all P ∧ L70.all P ∧ I35.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem b97 : M43.all P ∧ S61.all P ∧ G55.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem m25 : o79.all P ∧ G75.all P ∧ f59.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem l18 : s36.all P ∧ A48.all P ∧ C76.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem Q51 : C77.all P ∧ T95.all P ∧ b77.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem n95 : Z72.all P ∧ Q37.all P ∧ W34.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem A18 : x30.all P ∧ U41.all P ∧ l70.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem t37 : J97.all P ∧ i39.all P ∧ q32.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem a43 : R50.all P ∧ n44.all P ∧ d95.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem L57 : S36.all P ∧ n69.all P ∧ I50.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem A93 : L95.all P ∧ p48.all P ∧ Y54.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem J66 : T84.all P ∧ t30.all P ∧ z11.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem C92 : p44.all P ∧ H45.all P ∧ X51.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem a17 : o29.all P ∧ M31.all P ∧ m84.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem t98 : S10.all P ∧ t43.all P ∧ O16.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem j54 : g95.all P ∧ y59.all P ∧ L44.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem R47 : Y98.all P ∧ D22.all P ∧ F75.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem K48 : N47.all P ∧ C23.all P ∧ o52.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem Z63 : v59.all P ∧ h84.all P ∧ u97.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem d43 : H46.all P ∧ v68.all P ∧ J34.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem n66 : J45.all P ∧ J20.all P ∧ m33.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem Q15 : w21.all P ∧ w63.all P ∧ f72.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem b68 : B80.all P ∧ D59.all P ∧ z96.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem h53 : S77.all P ∧ r22.all P ∧ b28.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem x26 : s59.all P ∧ U93.all P ∧ B41.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem d41 : X43.all P ∧ S82.all P ∧ A53.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem F20 : r77.all P ∧ w96.all P ∧ l58.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem X24 : l98.all P ∧ s46.all P ∧ n31.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem v85 : u85.all P ∧ U30.all P ∧ d11.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem m53 : g16.all P ∧ w34.all P ∧ h43.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem L87 : U32.all P ∧ j38.all P ∧ k44.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem j67 : V10.all P ∧ u74.all P ∧ U56.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem E16 : K83.all P ∧ C30.all P ∧ G17.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem x61 : f57.all P ∧ x79.all P ∧ f85.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem n81 : J95.all P ∧ S11.all P ∧ t72.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem W92 : n59.all P ∧ g21.all P ∧ O53.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem I55 : S95.all P ∧ b74.all P ∧ g97.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem v72 : h79.all P ∧ q75.all P ∧ k85.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem Y84 : J71.all P ∧ u52.all P ∧ b96.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem M61 : m51.all P ∧ o54.all P ∧ u48.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem d47 : t57.all P ∧ s20.all P ∧ G85.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem a35 : G99.all P ∧ Z52.all P ∧ S99.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem t48 : j84.all P ∧ T15.all P ∧ a88.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem x46 : E43.all P ∧ F13.all P ∧ w89.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem Q73 : E10.all P ∧ o40.all P ∧ S63.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem o57 : W29.all P ∧ g45.all P ∧ A16.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19 : T88.all P ∧ y81.all P ∧ J52.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem Z78 : B95.all P ∧ e13.all P ∧ f56.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem W69 : L54.all P ∧ o24.all P ∧ t67.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem I81 : v69.all P ∧ j16.all P ∧ g28.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem H34 : W25.all P ∧ O70.all P ∧ Y45.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem L85 : A63.all P ∧ F90.all P ∧ U21.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem H93 : F10.all P ∧ t54.all P ∧ p34.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem O10 : Y90.all P ∧ E15.all P ∧ n72.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem T13 : Q54.all P ∧ H16.all P ∧ e80.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem f94 : o14.all P ∧ n87.all P ∧ F35.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem P80 : y17.all P ∧ K42.all P ∧ e48.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem s83 : t83.all P ∧ q23.all P ∧ v60.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem Q83 : E40.all P ∧ z84.all P ∧ N73.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem L71 : b73.all P ∧ Q87.all P ∧ W59.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem X37 : x88.all P ∧ K75.all P ∧ G63.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem G94 : f70.all P ∧ t14.all P ∧ a91.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem y21 : e87.all P ∧ Q22.all P ∧ x51.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem p66 : L96.all P ∧ Y75.all P ∧ d15.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem E12 : x96.all P ∧ u11.all P ∧ T90.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem t47 : P24.all P ∧ B83.all P ∧ P81.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem s82 : g68.all P ∧ O60.all P ∧ g84.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem B87 : m58.all P ∧ l85.all P ∧ A33.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem L42 : n78.all P ∧ N46.all P ∧ i36.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem o17 : S38.all P ∧ S53.all P ∧ o63.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem I20 : A21.all P ∧ Y72.all P ∧ P20.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem r24 : g65.all P ∧ P69.all P := by decide +kernel
theorem g2 : X.all (fun I7 => I7.all (fun B2 => B2.all P)) = true := by
 simp only [X, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Z37, B2, I7, W1, E68, G76, j45, J79, N62, I57, E24, j17, K67, p23, f22, z76, w85, l73, H56, o76, x24, i51, A49, t39, M49, r14, q33, t97, z66, K29, O28, p76, z97, r84, y48, u65, O90, R88, n71, o86, n43, U31, O92, Q57, t64, m69, I46, W10, K10, E39, E84, r12, z26, P98, p98, j15, M63, d90, j51, n54, A51, b97, m25, l18, Q51, n95, A18, t37, a43, L57, A93, J66, C92, a17, t98, j54, R47, K48, Z63, d43, n66, Q15, b68, h53, x26, d41, F20, X24, v85, m53, L87, j67, E16, x61, n81, W92, I55, v72, Y84, M61, d47, a35, t48, x46, Q73, o57, s19, Z78, W69, I81, H34, L85, H93, O10, T13, f94, P80, s83, Q83, L71, X37, G94, y21, p66, E12, t47, s82, B87, L42, o17, I20, r24]
def d8 : Nat := 0xc51cd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem I4 : N7 (mkD T) ((C9 X).map Prod.fst) ((N6 B).filter (fun k => Nat.ble k.2.2 o0)) d8 = true := by decide +kernel
theorem S78 (C : PEqualNP.CircuitLowerBounds.Circuit) (X9 : PEqualNP.MetaComplexity.FanInTwo C)
  (hs : C.size ≤ 12) (l9 : PEqualNP.NotBracket.notCount C ≤ 2)
  (C5 : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (361850981887360955 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) : False :=
 R67 T B o0 (by decide +kernel) (by decide +kernel) (by decide +kernel) X d5 rfl N0 g2 d8 I4
  C X9 hs l9 C5
end U
end PEqualNP.Outside.L_meta_139323_aux
theorem PEqualNP.Outside.L_meta_139323 :
  ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
    C.size = 12 ∧ PEqualNP.NotBracket.notCount C ≤ 2 ∧
    ∀ x : Fin 6 → Bool,
      C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (361850981887360955 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x) := by
  rintro ⟨C, X9, _, b8, hnot, C5⟩
  exact PEqualNP.Outside.L_meta_139323_aux.U.S78 C X9 (Nat.le_of_eq b8) hnot C5
