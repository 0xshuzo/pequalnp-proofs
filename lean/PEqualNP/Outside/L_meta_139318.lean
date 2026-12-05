import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_139318_aux
namespace X3
def F5 (c u v : Bool) : Bool := cond c (u || v) (u && v)
def p6 : Bool → Nat
 | true => 1
 | false => 0
theorem X6 (c u v : Bool) : F5 c u v = F5 c v u := by
 cases c <;> cases u <;> cases v <;> rfl
theorem h64 {c u A8 v : Bool} (h : F5 c u v ≠ F5 c A8 v) :
  F5 c u v = u ∧ F5 c A8 v = A8 ∧ v = !c := by
 cases c <;> cases u <;> cases A8 <;> cases v <;> simp_all [F5]
theorem L15 {c u v A8 q8 : Bool} (h1 : F5 c u v = true) (h2 : F5 c A8 q8 = false) :
  (u = true ∧ A8 = false) ∨ (v = true ∧ q8 = false) := by
 cases c <;> cases u <;> cases v <;> cases A8 <;> cases q8 <;> simp_all [F5]
theorem y5 {u v : Bool} (h : u ≠ v) : (!u) ≠ (!v) := by
 cases u <;> cases v <;> simp_all
def S8 {W : Type} [DecidableEq W] (k : Bool) (w : W) (X : Finset W) : Finset W := cond k X (X.erase w)
theorem i0 {W : Type} [DecidableEq W] {k : Bool} {w v : W} {X : Finset W} :
  v ∈ S8 k w X ↔ v ∈ X ∧ (v = w → k = true) := by
 cases k
 ·simp only [S8, Bool.cond_false, Finset.mem_erase]
  constructor
  ·rintro ⟨h1, h2⟩
   exact ⟨h2, fun h => absurd h h1⟩
  ·rintro ⟨h1, h2⟩
   exact ⟨fun h => Bool.false_ne_true (h2 h), h1⟩
 ·simp [S8]
theorem I3 {W : Type} [DecidableEq W] (k : Bool) {w : W} {X : Finset W} (h : w ∈ X) :
  (S8 k w X).card + 1 = X.card + p6 k := by
 cases k
 ·simp only [S8, Bool.cond_false, p6, Finset.card_erase_add_one h, Nat.add_zero]
 ·simp only [S8, Bool.cond_true, p6]
theorem g3 {W : Type} [DecidableEq W] (X : Finset W) (w : W) : X.card ≤ (X.erase w).card + 1 := by
 by_cases h : w ∈ X
 ·exact (Finset.card_erase_add_one h).ge
 ·rw [Finset.erase_eq_of_notMem h]
  omega
section j54
variable {W P : Type} [DecidableEq W] (ev : W → P → Bool) (g4 : P → Bool)
def K1 (S : Finset W) (w : W) (x q : P) : Prop :=
 g4 x ≠ g4 q ∧ ev w x ≠ ev w q ∧ ∀ v ∈ S, v ≠ w → ev v x = ev v q
def E0 (S : Finset W) (w : W) (x : P) : Prop := ∃ q, K1 ev g4 S w x q
def U0 (S : Finset W) (i j : W) : Prop :=
  i ≠ j ∧ ∃ x y, E0 ev g4 S i x ∧ E0 ev g4 S j x ∧ E0 ev g4 S i y ∧ E0 ev g4 S j y ∧
    (ev i x ≠ ev i y ∨ ev j x ≠ ev j y)
def w8 (S : Finset W) (w : W) : Prop :=
 ∃ x y, E0 ev g4 S w x ∧ E0 ev g4 S w y ∧ g4 x = g4 y ∧ ev w x ≠ ev w y
def U9 (S C : Finset W) (β : Bool) : Prop :=
 C ⊆ S ∧ (∀ i ∈ C, ∀ j ∈ C, i ≠ j → U0 ev g4 S i j) ∧ (β = true → ∀ i ∈ C, w8 ev g4 S i)
def Sep (S : Finset W) : Prop := ∀ x q, g4 x ≠ g4 q → ∃ w ∈ S, ev w x ≠ ev w q
def M3 (ok : W → Prop) (S S' : Finset W) : Prop :=
 ∃ a z k, a ∈ S ∧ z ∉ S ∧ ok z ∧ (∀ x, ev z x = !ev a x) ∧ S' = insert z (S8 k a S)
def Q1 (ok : W → Prop) (S S' : Finset W) : Prop :=
  ∃ a d g c B6 H8, a ∈ S ∧ d ∈ S ∧ a ≠ d ∧ g ∉ S ∧ ok g ∧ (∀ x, ev g x = F5 c (ev a x) (ev d x)) ∧
    S' = insert g (S8 H8 d (S8 B6 a S))
def Closed (ok : W → Prop) (f3 : W) (Q : Finset W → Nat → Nat → Prop) : Prop :=
  (∀ b t, Q {f3} b t) ∧ (∀ S S' b t, M3 ev ok S S' → Q S' b t → Q S b (t + 1)) ∧
    (∀ S S' b t, Q1 ev ok S S' → Q S' b t → Q S (b + 1) t)
def I4 (ok : W → Prop) (f3 : W) (S : Finset W) (b t : Nat) : Prop :=
 ∀ Q, Closed ev ok f3 Q → Q S b t
def x1 (S S' : Finset W) (w w' : W) : Prop :=
  (∀ x, E0 ev g4 S w x → E0 ev g4 S' w' x) ∧
    (∀ x y, E0 ev g4 S w x → E0 ev g4 S w y → ev w x ≠ ev w y → ev w' x ≠ ev w' y)
theorem G1 {S S' : Finset W} {i j i' D7 : W} (h : U0 ev g4 S i j) (hi : x1 ev g4 S S' i i')
  (hj : x1 ev g4 S S' j D7) (t6 : i' ≠ D7) : U0 ev g4 S' i' D7 := by
 obtain ⟨-, x, y, h1, h2, V4, s0, h5⟩ := h
 refine ⟨t6, x, y, hi.1 x h1, hj.1 x h2, hi.1 y V4, hj.1 y s0, ?_⟩
 rcases h5 with h5 | h5
 ·exact Or.inl (hi.2 x y h1 V4 h5)
 ·exact Or.inr (hj.2 x y h2 s0 h5)
theorem f84 {S : Finset W} {i j : W} (h : U0 ev g4 S i j) : U0 ev g4 S j i := by
 obtain ⟨t6, x, y, h1, h2, V4, s0, h5⟩ := h
 exact ⟨Ne.symm t6, x, y, h2, h1, s0, V4, h5.symm⟩
theorem P5 {S S' : Finset W} {w w' : W} (h : w8 ev g4 S w) (hw : x1 ev g4 S S' w w') :
  w8 ev g4 S' w' := by
 obtain ⟨x, y, h1, h2, V4, s0⟩ := h
 exact ⟨x, y, hw.1 x h1, hw.1 y h2, V4, hw.2 x y h1 h2 s0⟩
theorem P6 {S S' C D : Finset W} {β : Bool} (h : U9 ev g4 S C β) (hD : D ⊆ C)
  (b6 : ∀ w ∈ D, w ∈ S' ∧ x1 ev g4 S S' w w) : U9 ev g4 S' D β := by
 refine ⟨fun w hw => (b6 w hw).1, fun i hi j hj hij => ?_, fun hb i hi => ?_⟩
 ·exact G1 ev g4 (h.2.1 i (hD hi) j (hD hj) hij) (b6 i hi).2 (b6 j hj).2 hij
 ·exact P5 ev g4 (h.2.2 hb i (hD hi)) (b6 i hi).2
theorem N0 {S S' C D : Finset W} {β : Bool} {e g : W} (h : U9 ev g4 S C β) (hD : D ⊆ C)
  (b6 : ∀ w ∈ D, w ∈ S' ∧ x1 ev g4 S S' w w) (he : e ∈ C) (r71 : e ∉ D) (hg : g ∈ S')
  (r5 : g ∉ D) (z0 : x1 ev g4 S S' e g) : U9 ev g4 S' (insert g D) β := by
 refine ⟨?_, ?_, ?_⟩
 ·intro w hw
  rcases Finset.mem_insert.1 hw with h1 | hw
  ·exact h1 ▸ hg
  ·exact (b6 w hw).1
 ·intro i j46 j B93 hij
  rcases Finset.mem_insert.1 j46 with h1 | hi <;> rcases Finset.mem_insert.1 B93 with h2 | hj
  ·exact absurd (h1.trans h2.symm) hij
  ·rw [h1] at hij ⊢
   exact G1 ev g4 (h.2.1 e he j (hD hj) (fun V4 => r71 (V4 ▸ hj))) z0 (b6 j hj).2 hij
  ·rw [h2] at hij ⊢
   exact G1 ev g4 (h.2.1 i (hD hi) e he (fun V4 => r71 (V4 ▸ hi))) (b6 i hi).2 z0 hij
  ·exact G1 ev g4 (h.2.1 i (hD hi) j (hD hj) hij) (b6 i hi).2 (b6 j hj).2 hij
 ·intro hb i hi
  rcases Finset.mem_insert.1 hi with h1 | hi
  ·subst h1
   exact P5 ev g4 (h.2.2 hb e he) z0
  ·exact P5 ev g4 (h.2.2 hb i (hD hi)) (b6 i hi).2
theorem E56 {S S' : Finset W} {a d g u : W} {c : Bool}
  (hg : ∀ x, ev g x = F5 c (ev a x) (ev d x)) (U1 : ∀ v ∈ S', v ≠ g → v ∈ S)
  (ha : a ∈ S) (hd : d ∈ S) (z8 : u ≠ a) (O51 : u ≠ d) : x1 ev g4 S S' u u := by
 refine ⟨fun x ⟨q, h1, h2, V4⟩ => ⟨q, h1, h2, fun v hv L6 => ?_⟩, fun x y _ _ h => h⟩
 by_cases X1 : v = g
 ·subst X1
  rw [hg, hg, V4 a ha (Ne.symm z8), V4 d hd (Ne.symm O51)]
 ·exact V4 v (U1 v hv X1) L6
theorem I0 {S S' : Finset W} {a d g : W} {c : Bool}
  (hg : ∀ x, ev g x = F5 c (ev a x) (ev d x)) (hd : d ∈ S) (u9 : d ≠ a)
  (U1 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a) (d0 : Sep ev g4 S') :
  ∀ x q, K1 ev g4 S a x q → K1 ev g4 S' g x q ∧ ev g x = ev a x ∧ ev g q = ev a q ∧ ev d x = !c := by
 intro x q ⟨h1, h2, V4⟩
 have L4 : ev d x = ev d q := V4 d hd u9
 have z1 : ev g x ≠ ev g q := by
  obtain ⟨w, hw, t6⟩ := d0 x q h1
  by_cases T7 : w = g
  ·exact T7 ▸ t6
  ·exact absurd (V4 w (U1 w hw T7).1 (U1 w hw T7).2) t6
 rw [hg, hg, L4] at z1
 obtain ⟨e1, e2, r6⟩ := h64 z1
 refine ⟨⟨h1, ?_, fun v hv X1 => V4 v (U1 v hv X1).1 (U1 v hv X1).2⟩, ?_, ?_, ?_⟩
 ·rw [hg, hg, L4]; exact z1
 ·rw [hg, L4]; exact e1
 ·rw [hg]; exact e2
 ·rw [L4]; exact r6
theorem Y6 {S S' : Finset W} {a d g : W} {c : Bool}
  (hg : ∀ x, ev g x = F5 c (ev a x) (ev d x)) (hd : d ∈ S) (u9 : d ≠ a)
  (U1 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a) (d0 : Sep ev g4 S') : x1 ev g4 S S' a g := by
 have H := I0 ev g4 hg hd u9 U1 d0
 refine ⟨fun x ⟨q, hq⟩ => ⟨q, (H x q hq).1⟩, fun x y ⟨q, hq⟩ ⟨r, L3⟩ t6 => ?_⟩
 rw [(H x q hq).2.1, (H y r L3).2.1]
 exact t6
theorem z60 {S S' : Finset W} {a d g : W} {c : Bool}
  (hg : ∀ x, ev g x = F5 c (ev a x) (ev d x)) (ha : a ∈ S) (hd : d ∈ S) (i6 : a ≠ d)
  (U1 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a ∧ v ≠ d) (d0 : Sep ev g4 S') : ¬ U0 ev g4 S a d := by
 have x53 := I0 ev g4 hg hd (Ne.symm i6) (fun v hv X1 => ⟨(U1 v hv X1).1, (U1 v hv X1).2.1⟩) d0
 have hg' : ∀ x, ev g x = F5 c (ev d x) (ev a x) := fun x => by rw [hg, X6]
 have D48 := I0 ev g4 hg' ha i6 (fun v hv X1 => ⟨(U1 v hv X1).1, (U1 v hv X1).2.2⟩) d0
 rintro ⟨-, x, y, ⟨u6, s1⟩, ⟨N2, s2⟩, ⟨O1, j8⟩, ⟨K25, M6⟩, h5⟩
 have e1 := (x53 x u6 s1).2.2.2
 have e2 := (D48 x N2 s2).2.2.2
 have r6 := (x53 y O1 j8).2.2.2
 have j9 := (D48 y K25 M6).2.2.2
 rcases h5 with h5 | h5
 ·exact h5 (e2.trans j9.symm)
 ·exact h5 (e1.trans r6.symm)
theorem r12 {S S' : Finset W} {a z u : W} (f5 : ∀ x, ev z x = !ev a x)
  (U1 : ∀ v ∈ S', v ≠ z → v ∈ S) (ha : a ∈ S) (z8 : u ≠ a) : x1 ev g4 S S' u u := by
 refine ⟨fun x ⟨q, h1, h2, V4⟩ => ⟨q, h1, h2, fun v hv L6 => ?_⟩, fun x y _ _ h => h⟩
 by_cases K3 : v = z
 ·subst K3
  rw [f5, f5, V4 a ha (Ne.symm z8)]
 ·exact V4 v (U1 v hv K3) L6
theorem w91 {S S' : Finset W} {a z : W} (f5 : ∀ x, ev z x = !ev a x)
  (U1 : ∀ v ∈ S', v ≠ z → v ∈ S ∧ v ≠ a) : x1 ev g4 S S' a z := by
 refine ⟨fun x ⟨q, h1, h2, V4⟩ => ⟨q, h1, ?_, fun v hv K3 => V4 v (U1 v hv K3).1 (U1 v hv K3).2⟩,
  fun x y _ _ h => ?_⟩
 ·rw [f5, f5]; exact y5 h2
 ·rw [f5, f5]; exact y5 h
theorem k15 {S S' C : Finset W} {a d g : W} {c B6 H8 β : Bool}
  (hg : ∀ x, ev g x = F5 c (ev a x) (ev d x)) (ha : a ∈ S) (hd : d ∈ S) (i6 : a ≠ d) (G9 : g ∉ S)
  (l7 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ (v = a → B6 = true) ∧ (v = d → H8 = true))
  (E5 : ∀ v ∈ S, v ≠ a → v ≠ d → v ∈ S') (i1 : g ∈ S')
  (d0 : Sep ev g4 S') (hC : U9 ev g4 S C β) :
  ∃ C', U9 ev g4 S' C' β ∧ C.card ≤ C'.card + p6 B6 + p6 H8 := by
 have O8 : (C.erase a).erase d ⊆ C := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
 have r5 : g ∉ (C.erase a).erase d := fun h => G9 (hC.1 (O8 h))
 have tail : ∀ w ∈ (C.erase a).erase d, w ∈ S' ∧ x1 ev g4 S S' w w := by
  intro w hw
  obtain ⟨J45, hw⟩ := Finset.mem_erase.1 hw
  obtain ⟨s9, hw⟩ := Finset.mem_erase.1 hw
  exact ⟨E5 w (hC.1 hw) s9 J45, E56 ev g4 hg (fun v hv X1 => (l7 v hv X1).1) ha hd s9 J45⟩
 have hg' : ∀ x, ev g x = F5 c (ev d x) (ev a x) := fun x => by rw [hg, X6]
 have o72 := g3 (C.erase a) d
 have t26 := g3 C a
 have p7 := Finset.card_insert_of_notMem r5
 have N73 : a ∉ (C.erase a).erase d := fun h => Finset.notMem_erase a C (Finset.mem_of_mem_erase h)
 have F17 : d ∉ (C.erase a).erase d := Finset.notMem_erase d _
 cases B6 <;> cases H8
 ·have S9 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a := fun v hv X1 =>
   ⟨(l7 v hv X1).1, fun h => Bool.false_ne_true ((l7 v hv X1).2.1 h)⟩
  have t8 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ d := fun v hv X1 =>
   ⟨(l7 v hv X1).1, fun h => Bool.false_ne_true ((l7 v hv X1).2.2 h)⟩
  have J2 := Y6 ev g4 hg hd (Ne.symm i6) S9 d0
  have TD := Y6 ev g4 hg' ha i6 t8 d0
  by_cases a4 : a ∈ C
  ·have F4 : d ∉ C := fun F4 => z60 ev g4 hg ha hd i6
    (fun v hv X1 => ⟨(S9 v hv X1).1, (S9 v hv X1).2, (t8 v hv X1).2⟩) d0 (hC.2.1 a a4 d F4 i6)
   refine ⟨_, N0 ev g4 hC O8 tail a4 N73 i1 r5 J2, ?_⟩
   rw [Finset.erase_eq_of_notMem (fun h => F4 (Finset.mem_of_mem_erase h))] at p7 ⊢
   simp only [p6]
   omega
  ·by_cases F4 : d ∈ C
   ·refine ⟨_, N0 ev g4 hC O8 tail F4 F17 i1 r5 TD, ?_⟩
    rw [Finset.erase_eq_of_notMem a4] at p7 o72 ⊢
    simp only [p6]
    omega
   ·refine ⟨_, P6 ev g4 hC O8 tail, ?_⟩
    rw [Finset.erase_eq_of_notMem a4, Finset.erase_eq_of_notMem F4]
    simp only [p6]
    omega
 ·have S9 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a := fun v hv X1 =>
   ⟨(l7 v hv X1).1, fun h => Bool.false_ne_true ((l7 v hv X1).2.1 h)⟩
  have J2 := Y6 ev g4 hg hd (Ne.symm i6) S9 d0
  by_cases a4 : a ∈ C
  ·refine ⟨_, N0 ev g4 hC O8 tail a4 N73 i1 r5 J2, ?_⟩
   simp only [p6]
   omega
  ·refine ⟨_, P6 ev g4 hC O8 tail, ?_⟩
   rw [Finset.erase_eq_of_notMem a4] at o72 ⊢
   simp only [p6]
   omega
 ·have t8 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ d := fun v hv X1 =>
   ⟨(l7 v hv X1).1, fun h => Bool.false_ne_true ((l7 v hv X1).2.2 h)⟩
  have TD := Y6 ev g4 hg' ha i6 t8 d0
  by_cases F4 : d ∈ C
  ·refine ⟨_, N0 ev g4 hC O8 tail F4 F17 i1 r5 TD, ?_⟩
   simp only [p6]
   omega
  ·refine ⟨_, P6 ev g4 hC O8 tail, ?_⟩
   rw [Finset.erase_eq_of_notMem (fun h => F4 (Finset.mem_of_mem_erase h))]
   simp only [p6]
   omega
 ·refine ⟨_, P6 ev g4 hC O8 tail, ?_⟩
  simp only [p6]
  omega
theorem R83 {S S' C : Finset W} {a z : W} {k β : Bool}
  (f5 : ∀ x, ev z x = !ev a x) (ha : a ∈ S) (J5 : z ∉ S)
  (l7 : ∀ v ∈ S', v ≠ z → v ∈ S ∧ (v = a → k = true))
  (E5 : ∀ v ∈ S, v ≠ a → v ∈ S') (c19 : z ∈ S') (hC : U9 ev g4 S C β) :
  ∃ C', U9 ev g4 S' C' β ∧ C.card ≤ C'.card + p6 k := by
 have O8 : C.erase a ⊆ C := Finset.erase_subset _ _
 have q27 : z ∉ C.erase a := fun h => J5 (hC.1 (O8 h))
 have tail : ∀ w ∈ C.erase a, w ∈ S' ∧ x1 ev g4 S S' w w := by
  intro w hw
  obtain ⟨s9, hw⟩ := Finset.mem_erase.1 hw
  exact ⟨E5 w (hC.1 hw) s9, r12 ev g4 f5 (fun v hv K3 => (l7 v hv K3).1) ha s9⟩
 have t26 := g3 C a
 have p7 := Finset.card_insert_of_notMem q27
 cases k
 ·have S9 : ∀ v ∈ S', v ≠ z → v ∈ S ∧ v ≠ a := fun v hv K3 =>
   ⟨(l7 v hv K3).1, fun h => Bool.false_ne_true ((l7 v hv K3).2 h)⟩
  by_cases a4 : a ∈ C
  ·refine ⟨_, N0 ev g4 hC O8 tail a4 (Finset.notMem_erase a C) c19 q27
    (w91 ev g4 f5 S9), ?_⟩
   simp only [p6]
   omega
  ·refine ⟨_, P6 ev g4 hC O8 tail, ?_⟩
   rw [Finset.erase_eq_of_notMem a4]
   simp only [p6]
   omega
 ·refine ⟨_, P6 ev g4 hC O8 tail, ?_⟩
  simp only [p6]
  omega
def Bound (S : Finset W) (b : Nat) : Prop :=
 Sep ev g4 S ∧ ∀ C β, U9 ev g4 S C β → S.card + C.card + p6 β ≤ b + 2
theorem h20 (f3 : W) (S4 : ∀ x, ev f3 x = g4 x) (b : Nat) : Bound ev g4 {f3} b := by
 refine ⟨fun x q g6 => ⟨f3, Finset.mem_singleton_self _, by rw [S4, S4]; exact g6⟩, fun C β hC => ?_⟩
 have h1 : C.card ≤ 1 := by
  have := Finset.card_le_card hC.1
  rwa [Finset.card_singleton] at this
 rw [Finset.card_singleton]
 cases β
 ·simp only [p6]
  omega
 ·have d4 : C = ∅ := by
   rw [Finset.eq_empty_iff_forall_notMem]
   intro i hi
   have t57 := Finset.mem_singleton.1 (hC.1 hi)
   obtain ⟨x, y, -, -, U4, t6⟩ := hC.2.2 rfl i hi
   rw [t57, S4, S4] at t6
   exact t6 U4
  subst d4
  simp only [p6, Finset.card_empty]
  omega
theorem w79 (ok : W → Prop) {S S' : Finset W} {b : Nat} (hs : M3 ev ok S S')
    (h : Bound ev g4 S' b) : Bound ev g4 S b := by
  obtain ⟨a, z, k, ha, J5, -, f5, rfl⟩ := hs
  obtain ⟨d0, Y8⟩ := h
  have H30 : z ∉ S8 k a S := fun h => J5 (i0.1 h).1
  have s5 := Finset.card_insert_of_notMem H30
  have v7 := I3 k ha
  refine ⟨fun x q g6 => ?_, fun C β hC => ?_⟩
  · obtain ⟨w, hw, t6⟩ := d0 x q g6
    rcases Finset.mem_insert.1 hw with h1 | hw
    · subst h1
      exact ⟨a, ha, fun h2 => t6 (by rw [f5, f5, h2])⟩
    · exact ⟨w, (i0.1 hw).1, t6⟩
  · obtain ⟨C', D4, hle⟩ := R83 ev g4 f5 ha J5
      (fun v hv K3 => by
        rcases Finset.mem_insert.1 hv with h1 | hv
        · exact absurd h1 K3
        · exact i0.1 hv)
      (fun v hv d1 => Finset.mem_insert_of_mem (i0.2 ⟨hv, fun h => absurd h d1⟩))
      (Finset.mem_insert_self _ _) hC
    have := Y8 C' β D4
    omega
theorem Q71 (ok : W → Prop) {S S' : Finset W} {b : Nat} (hs : Q1 ev ok S S')
    (h : Bound ev g4 S' b) : Bound ev g4 S (b + 1) := by
  obtain ⟨a, d, g, c, B6, H8, ha, hd, i6, G9, -, hg, rfl⟩ := hs
  obtain ⟨d0, Y8⟩ := h
  have hd' : d ∈ S8 B6 a S := i0.2 ⟨hd, fun h => absurd h (Ne.symm i6)⟩
  have G21 : g ∉ S8 H8 d (S8 B6 a S) := fun h => G9 (i0.1 (i0.1 h).1).1
  have s5 := Finset.card_insert_of_notMem G21
  have v7 := I3 H8 hd'
  have N78 := I3 B6 ha
  refine ⟨fun x q g6 => ?_, fun C β hC => ?_⟩
  · obtain ⟨w, hw, t6⟩ := d0 x q g6
    rcases Finset.mem_insert.1 hw with h1 | hw
    · subst h1
      by_cases e1 : ev a x = ev a q
      · by_cases e2 : ev d x = ev d q
        · exact (t6 (by rw [hg, hg, e1, e2])).elim
        · exact ⟨d, hd, e2⟩
      · exact ⟨a, ha, e1⟩
    · exact ⟨w, (i0.1 (i0.1 hw).1).1, t6⟩
  · obtain ⟨C', D4, hle⟩ := k15 ev g4 hg ha hd i6 G9
      (fun v hv X1 => by
        rcases Finset.mem_insert.1 hv with h1 | hv
        · exact absurd h1 X1
        · have h2 := i0.1 hv
          have V4 := i0.1 h2.1
          exact ⟨V4.1, V4.2, h2.2⟩)
      (fun v hv d1 D72 => Finset.mem_insert_of_mem
        (i0.2 ⟨i0.2 ⟨hv, fun h => absurd h d1⟩, fun h => absurd h D72⟩))
      (Finset.mem_insert_self _ _) d0 hC
    have := Y8 C' β D4
    omega
theorem b0 (ok : W → Prop) (f3 : W) (S4 : ∀ x, ev f3 x = g4 x) {S : Finset W} {b t : Nat}
    (h : I4 ev ok f3 S b t) : Bound ev g4 S b :=
  h (fun S b _ => Bound ev g4 S b)
    ⟨fun b _ => h20 ev g4 f3 S4 b, fun _ _ _ _ hs h => w79 ev g4 ok hs h,
      fun _ _ _ _ hs h => Q71 ev g4 ok hs h⟩
def v62 (S : Finset W) : Prop := ∀ x q, g4 x = true → g4 q = false → ∃ w ∈ S, ev w x = true ∧ ev w q = false
theorem b22 (ok : W → Prop) (f3 : W) (S4 : ∀ x, ev f3 x = g4 x) {S : Finset W} {b : Nat}
  (h : I4 ev ok f3 S b 0) : v62 ev g4 S := by
 refine h (fun S _ t => t = 0 → v62 ev g4 S) ⟨?_, ?_, ?_⟩ rfl
 ·intro _ _ _ x q hx hq
  exact ⟨f3, Finset.mem_singleton_self _, by rw [S4]; exact hx, by rw [S4]; exact hq⟩
 ·intro _ _ _ t _ _ d4
  exact absurd d4 (Nat.succ_ne_zero t)
 ·intro S S' _ _ hs f7 d4 x q hx hq
  obtain ⟨a, d, g, c, B6, H8, ha, hd, -, -, -, hg, rfl⟩ := hs
  obtain ⟨w, hw, h1, h2⟩ := f7 d4 x q hx hq
  rcases Finset.mem_insert.1 hw with e | hw
  ·rw [e, hg] at h1 h2
   rcases L15 h1 h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
   ·exact ⟨a, ha, e1, e2⟩
   ·exact ⟨d, hd, e1, e2⟩
  ·exact ⟨w, (i0.1 (i0.1 hw).1).1, h1, h2⟩
end j54
end X3
namespace X3
def W2 : Nat := 18446744073709551615
theorem h8 : W2 = 2 ^ 64 - 1 := by decide
theorem d5 (i : Nat) : W2.testBit i = decide (i < 64) := by
 rw [h8]
 exact Nat.testBit_two_pow_sub_one 64 i
def O9 (v r : Nat) : Nat := if v.testBit r then v ^^^ W2 else v
theorem w7 {v r q : Nat} (hq : q < 64) : (O9 v r).testBit q = true ↔ v.testBit q ≠ v.testBit r := by
 unfold O9
 by_cases h : v.testBit r
 ·simp [h, Nat.testBit_xor, d5, hq]
 ·simp [h]
def notM (c : Nat) : Nat := W2 ^^^ (c &&& W2)
theorem l85 (c q : Nat) : (notM c).testBit q = true ↔ q < 64 ∧ c.testBit q = false := by
 unfold notM
 by_cases hq : q < 64
 ·simp [Nat.testBit_xor, Nat.testBit_and, d5, hq]
 ·simp [Nat.testBit_xor, Nat.testBit_and, d5, hq]
def cc (r : Nat) : List Nat → Nat → Nat → Nat
 | [], _, C7 => C7
 | v :: l, N4, C7 => cc r l (N4 ||| O9 v r) (C7 ||| (N4 &&& O9 v r))
theorem j82 (r q : Nat) : ∀ (l : List Nat) (N4 C7 : Nat), C7.testBit q = true → (cc r l N4 C7).testBit q = true
  | [], _, _, h => h
  | v :: l, N4, C7, h => by
    simp only [cc]
    exact j82 r q l _ _ (by simp [Nat.testBit_or, h])
theorem b8 (r q : Nat) : ∀ (l : List Nat) (N4 C7 u : Nat), N4.testBit q = true → u ∈ l →
    (O9 u r).testBit q = true → (cc r l N4 C7).testBit q = true
  | [], _, _, _, _, hu, _ => by simp at hu
  | v :: l, N4, C7, u, h1, hu, h2 => by
    simp only [cc]
    rcases List.mem_cons.1 hu with rfl | hu
    · exact j82 r q l _ _ (by simp [Nat.testBit_or, Nat.testBit_and, h1, h2])
    · exact b8 r q l _ _ u (by simp [Nat.testBit_or, h1]) hu h2
theorem A11 (r q : Nat) : ∀ (l : List Nat) (N4 C7 u v : Nat), u ∈ l → v ∈ l → u ≠ v →
    (O9 u r).testBit q = true → (O9 v r).testBit q = true → (cc r l N4 C7).testBit q = true
  | [], _, _, _, _, hu, _, _, _, _ => by simp at hu
  | w :: l, N4, C7, u, v, hu, hv, W5, h1, h2 => by
    simp only [cc]
    rcases List.mem_cons.1 hu with rfl | hu'
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact absurd rfl W5
      · exact b8 r q l _ _ v (by simp [Nat.testBit_or, h1]) hv' h2
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact b8 r q l _ _ u (by simp [Nat.testBit_or, h2]) hu' h1
      · exact A11 r q l _ _ u v hu' hv' W5 h1 h2
def V0 (S : List Nat) : Nat → Nat → List Nat
 | _, 0 => []
 | r, n + 1 => cc r S 0 0 :: V0 S (r + 1) n
def R0 (T k c r : Nat) : Bool := (O9 T r &&& O9 k r &&& notM c) != 0
def l5 (T k : Nat) : Nat → List Nat → Nat
 | _, [] => 0
 | r, c :: cs => (if R0 T k c r then 2 ^ r else 0) ||| l5 T k (r + 1) cs
theorem o45 (T k : Nat) (S : List Nat) (p : Nat) : ∀ n r, (l5 T k r (V0 S r n)).testBit p = true →
    r ≤ p ∧ p < r + n ∧ R0 T k (cc p S 0 0) p = true := by
  intro n
  induction n with
  | zero => intro r h; simp [V0, l5] at h
  | succ n R6 =>
    intro r h
    simp only [V0, l5, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · rw [Nat.testBit_two_pow] at h
        have e := of_decide_eq_true h
        subst e
        exact ⟨Nat.le_refl _, by omega, by assumption⟩
      · simp at h
    · obtain ⟨h1, h2, V4⟩ := R6 (r + 1) h
      exact ⟨by omega, by omega, V4⟩
def Z2 (w : Nat) (x : Fin 64) : Bool := w.testBit x.val
def Q5 (T : Nat) (x : Fin 64) : Bool := T.testBit x.val
theorem F1 {T k p : Nat} {S : List Nat} (hk : k ∈ S) (hp : p < 64)
  (h : R0 T k (cc p S 0 0) p = true) : E0 Z2 (Q5 T) S.toFinset k ⟨p, hp⟩ := by
 unfold R0 at h
 obtain ⟨q, hq⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.1 h)
 simp only [Nat.testBit_and, Bool.and_eq_true] at hq
 obtain ⟨⟨h1, h2⟩, V4⟩ := hq
 obtain ⟨n4, hc⟩ := (l85 _ _).1 V4
 refine ⟨⟨q, n4⟩, ?_, ?_, ?_⟩
 ·show T.testBit p ≠ T.testBit q
  exact fun e => ((w7 n4).1 h1) e.symm
 ·show k.testBit p ≠ k.testBit q
  exact fun e => ((w7 n4).1 h2) e.symm
 ·intro v hv t73
  show v.testBit p = v.testBit q
  by_contra t6
  have s0 : (O9 v p).testBit q = true := (w7 n4).2 (fun e => t6 e.symm)
  have h5 := A11 p q S 0 0 k v hk (List.mem_toFinset.1 hv) (Ne.symm t73) h2 s0
  rw [hc] at h5
  exact Bool.false_ne_true h5
def k2 (s w : Nat) : Bool := (s &&& W2 &&& w) != 0 && (s &&& notM w) != 0
theorem Z69 {s w : Nat} (h : k2 s w = true) : ∃ x y, x < 64 ∧ y < 64 ∧ s.testBit x = true ∧
  s.testBit y = true ∧ w.testBit x ≠ w.testBit y := by
 simp only [k2, Bool.and_eq_true] at h
 obtain ⟨h1, h2⟩ := h
 obtain ⟨x, hx⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.1 h1)
 obtain ⟨y, hy⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.1 h2)
 simp only [Nat.testBit_and, Bool.and_eq_true, d5, decide_eq_true_eq] at hx hy
 obtain ⟨⟨Z22, I8⟩, M36⟩ := hx
 obtain ⟨m40, w75⟩ := hy
 obtain ⟨F69, k93⟩ := (l85 _ _).1 w75
 exact ⟨x, y, I8, F69, Z22, m40, by rw [M36, k93]; decide⟩
def B4 (T : Nat) (S : List Nat) (k : Nat) : Nat := l5 T k 0 (V0 S 0 64)
theorem M9 {T k p : Nat} {S : List Nat} (hk : k ∈ S) (h : (B4 T S k).testBit p = true) :
  ∃ hp : p < 64, E0 Z2 (Q5 T) S.toFinset k ⟨p, hp⟩ := by
 obtain ⟨-, h2, V4⟩ := o45 T k S p 64 0 h
 have hp : p < 64 := by omega
 exact ⟨hp, F1 hk hp V4⟩
def y38 (w s w' s' : Nat) : Bool := k2 (s &&& s') w || k2 (s &&& s') w'
theorem e7 {T : Nat} {S : List Nat} {i j : Nat} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
  (h : y38 i (B4 T S i) j (B4 T S j) = true) : U0 Z2 (Q5 T) S.toFinset i j := by
 have key : ∀ w, k2 (B4 T S i &&& B4 T S j) w = true → ∃ x y : Fin 64,
   E0 Z2 (Q5 T) S.toFinset i x ∧ E0 Z2 (Q5 T) S.toFinset j x ∧
   E0 Z2 (Q5 T) S.toFinset i y ∧ E0 Z2 (Q5 T) S.toFinset j y ∧
   w.testBit x.val ≠ w.testBit y.val := by
  intro w hw
  obtain ⟨x, y, hx, hy, j1, X0, t6⟩ := Z69 hw
  simp only [Nat.testBit_and, Bool.and_eq_true] at j1 X0
  obtain ⟨_, s1⟩ := M9 hi j1.1
  obtain ⟨_, s2⟩ := M9 hj j1.2
  obtain ⟨_, j8⟩ := M9 hi X0.1
  obtain ⟨_, M6⟩ := M9 hj X0.2
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩, s1, s2, j8, M6, t6⟩
 simp only [y38, Bool.or_eq_true] at h
 rcases h with h | h
 ·obtain ⟨x, y, s1, s2, j8, M6, t6⟩ := key i h
  exact ⟨hij, x, y, s1, s2, j8, M6, Or.inl t6⟩
 ·obtain ⟨x, y, s1, s2, j8, M6, t6⟩ := key j h
  exact ⟨hij, x, y, s1, s2, j8, M6, Or.inr t6⟩
def W6 : List Nat → Bool
 | [] => true
 | x :: l => l.all (fun y => x != y) && W6 l
theorem D41 : ∀ l : List Nat, W6 l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    simp only [W6, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
    exact List.nodup_cons.2 ⟨fun hx => h.1 x hx rfl, D41 l h.2⟩
end X3
namespace U3
open X3
section x33
variable {W P : Type} [DecidableEq W] (ev : W → P → Bool) (g4 : P → Bool)
def Le (S : Finset W) (p q : P) : Prop := ∀ w ∈ S, ev w p = true → ev w q = true
def y9 (S : Finset W) : Nat → P → Prop
 | 0, _ => True
 | n + 1, r => ∃ p q, y9 S n p ∧ g4 p = true ∧ Le ev S p q ∧ g4 q = false ∧ Le ev S q r
theorem W52 {S : Finset W} {p q r : P} (h1 : Le ev S p q) (h2 : Le ev S q r) : Le ev S p r :=
 fun w hw h => h2 w hw (h1 w hw h)
theorem w96 {S : Finset W} (n : Nat) : ∀ {p r : P}, y9 ev g4 S n p → Le ev S p r → y9 ev g4 S n r := by
  cases n with
  | zero => intro _ _ _ _; exact trivial
  | succ n =>
    intro p r h f55
    obtain ⟨k5, q, h1, h2, V4, s0, h5⟩ := h
    exact ⟨k5, q, h1, h2, V4, s0, W52 ev h5 f55⟩
theorem i9 {S : Finset W} : ∀ (n m : Nat) {r : P}, m ≤ n → y9 ev g4 S n r → y9 ev g4 S m r
  | 0, m, r, hm, _ => by
    have : m = 0 := by omega
    subst this; exact trivial
  | n + 1, m, r, hm, h => by
    by_cases e : m = n + 1
    · subst e; exact h
    · obtain ⟨p, q, h1, h2, V4, s0, h5⟩ := h
      exact i9 n m (by omega) (w96 ev g4 n h1 (W52 ev V4 h5))
theorem Z36 {S S' : Finset W} (J0 : ∀ p q, Le ev S p q → Le ev S' p q) :
    ∀ (n : Nat) {r : P}, y9 ev g4 S n r → y9 ev g4 S' n r
  | 0, _, _ => trivial
  | n + 1, _, h => by
    obtain ⟨p, q, h1, h2, V4, s0, h5⟩ := h
    exact ⟨p, q, Z36 J0 n h1, h2, J0 _ _ V4, s0, J0 _ _ h5⟩
theorem j0 {S : Finset W} {a z : W} {k : Bool} (f5 : ∀ x, ev z x = !ev a x) {p q : P}
  (h : Le ev S p q) (e : ev a p = ev a q) : Le ev (insert z (S8 k a S)) p q := by
 intro w hw hp
 rcases Finset.mem_insert.1 hw with h1 | hw
 ·subst h1
  rw [f5] at hp ⊢
  rw [← e]; exact hp
 ·exact h w (i0.1 hw).1 hp
theorem i2 {S : Finset W} {a z : W} {k : Bool} (f5 : ∀ x, ev z x = !ev a x) (ha : a ∈ S) :
    ∀ (n : Nat) {r : P}, y9 ev g4 S n r → ev a r = false → y9 ev g4 (insert z (S8 k a S)) n r
  | 0, _, _, _ => trivial
  | n + 1, r, h, L3 => by
    obtain ⟨p, q, h1, h2, V4, s0, h5⟩ := h
    have hq : ev a q = false := by
      cases e : ev a q
      · rfl
      · rw [h5 a ha e] at L3; exact absurd L3 Bool.noConfusion
    have hp : ev a p = false := by
      cases e : ev a p
      · rfl
      · rw [V4 a ha e] at hq; exact absurd hq Bool.noConfusion
    exact ⟨p, q, i2 f5 ha n h1 hp, h2, j0 ev f5 V4 (hp.trans hq.symm),
      s0, j0 ev f5 h5 (hq.trans L3.symm)⟩
theorem p28 {S : Finset W} {a z : W} {k : Bool} (f5 : ∀ x, ev z x = !ev a x) (ha : a ∈ S) :
    ∀ (n : Nat) {r : P}, y9 ev g4 S n r → ev a r = true →
      ∃ i j, n ≤ i + j + 1 ∧ (∃ s, y9 ev g4 (insert z (S8 k a S)) i s) ∧ y9 ev g4 (insert z (S8 k a S)) j r
  | 0, r, _, _ => ⟨0, 0, by omega, ⟨r, trivial⟩, trivial⟩
  | n + 1, r, h, L3 => by
    obtain ⟨p, q, h1, h2, V4, s0, h5⟩ := h
    cases e : ev a p
    · exact ⟨n, 0, by omega, ⟨p, i2 ev g4 f5 ha n h1 e⟩, trivial⟩
    · have eq : ev a q = true := V4 a ha e
      obtain ⟨i, j, hij, hs, hj⟩ := p28 f5 ha n h1 e
      exact ⟨i, j + 1, by omega, hs, ⟨p, q, hj, h2, j0 ev f5 V4 (e.trans eq.symm), s0,
        j0 ev f5 h5 (eq.trans L3.symm)⟩⟩
theorem J81 {c u v A8 q8 : Bool} (h1 : u = true → A8 = true) (h2 : v = true → q8 = true)
  (h : F5 c u v = true) : F5 c A8 q8 = true := by
 cases c <;> cases u <;> cases v <;> cases A8 <;> cases q8 <;> simp_all [F5]
theorem N51 (ok : W → Prop) (f3 : W) (S4 : ∀ x, ev f3 x = g4 x) {S : Finset W} {b t : Nat}
  (h : I4 ev ok f3 S b t) : ∀ r, ¬ y9 ev g4 S (2 ^ t) r := by
 refine h (fun S _ t => ∀ r, ¬ y9 ev g4 S (2 ^ t) r) ⟨?_, ?_, ?_⟩
 ·intro _ t r hd
  have h1 := i9 ev g4 (2 ^ t) 1 (Nat.one_le_two_pow) hd
  obtain ⟨p, q, -, h2, V4, s0, -⟩ := h1
  have := V4 f3 (Finset.mem_singleton_self _) (by rw [S4]; exact h2)
  rw [S4, s0] at this
  exact Bool.noConfusion this
 ·intro S S' _ t hs f7 r hd
  obtain ⟨a, z, k, ha, -, -, f5, rfl⟩ := hs
  cases e : ev a r
  ·exact f7 r (i9 ev g4 _ _ (by rw [Nat.pow_succ]; omega) (i2 ev g4 f5 ha _ hd e))
  ·obtain ⟨i, j, hij, ⟨s, hs⟩, hj⟩ := p28 ev g4 f5 ha _ hd e
   rw [Nat.pow_succ] at hij
   by_cases hi : 2 ^ t ≤ i
   ·exact f7 s (i9 ev g4 _ _ hi hs)
   ·exact f7 r (i9 ev g4 _ _ (by omega) hj)
 ·intro S S' _ t hs f7 r hd
  obtain ⟨a, d, g, c, B6, H8, ha, hd', -, -, -, hg, rfl⟩ := hs
  refine f7 r (Z36 ev g4 ?_ _ hd)
  intro p q hpq w hw hp
  rcases Finset.mem_insert.1 hw with e | hw
  ·subst e
   rw [hg] at hp ⊢
   exact J81 (hpq a ha) (hpq d hd') hp
  ·exact hpq w (i0.1 (i0.1 hw).1).1 hp
end x33
abbrev m8 := Nat × Nat × Nat × Nat × Nat
theorem s7 (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or a b i
theorem a9 (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and a b i
theorem l9 (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor a b i
theorem F9 (a m i : Nat) : (Nat.shiftLeft a m).testBit i = (decide (i ≥ m) && a.testBit (i - m)) :=
 Nat.testBit_shiftLeft a
theorem v78 (a m i : Nat) : (Nat.shiftRight a m).testBit i = a.testBit (m + i) := Nat.testBit_shiftRight a
def M8 (Y m : Nat) : Nat := Nat.lor Y (Nat.shiftLeft Y m)
def z7 (Y m : Nat) : Nat := Nat.lor Y (Nat.shiftRight Y m)
def M4 (s : Nat) : Nat → Nat → Nat
 | 0, X => X
 | k + 1, X => M8 (M4 s k X) (s * 2 ^ k)
def m3 (s : Nat) : Nat → Nat → Nat
 | 0, X => X
 | k + 1, X => z7 (m3 s k X) (s * 2 ^ k)
def C3 (X : Nat) : Nat := M8 (M8 (M8 (M8 (M8 (M8 X 1) 2) 4) 8) 16) 32
def e9 (X : Nat) : Nat := M8 (M8 (M8 (M8 (M8 (M8 X 64) 128) 256) 512) 1024) 2048
def j3 (X : Nat) : Nat := z7 (z7 (z7 (z7 (z7 (z7 X 1) 2) 4) 8) 16) 32
def h44 (X : Nat) : Nat := z7 (z7 (z7 (z7 (z7 (z7 X 64) 128) 256) 512) 1024) 2048
theorem k55 (s X : Nat) (k : Nat) : ∀ i, (M4 s k X).testBit i = true ↔
    ∃ j, j < 2 ^ k ∧ s * j ≤ i ∧ X.testBit (i - s * j) = true := by
  induction k with
  | zero =>
    intro i
    simp only [M4, Nat.pow_zero]
    constructor
    · intro h; exact ⟨0, by omega, by simp, by simpa using h⟩
    · rintro ⟨j, hj, -, h⟩
      have : j = 0 := by omega
      subst this; simpa using h
  | succ k R6 =>
    intro i
    simp only [M4, M8, s7, F9, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, R6]
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    constructor
    · rintro (⟨j, hj, h1, h2⟩ | ⟨d4, j, hj, h1, h2⟩)
      · exact ⟨j, by omega, h1, h2⟩
      · refine ⟨j + 2 ^ k, by omega, ?_, ?_⟩
        · rw [Nat.mul_add]; omega
        · rw [Nat.mul_add, show i - (s * j + s * 2 ^ k) = i - s * 2 ^ k - s * j by omega]; exact h2
    · rintro ⟨j, hj, h1, h2⟩
      by_cases k3 : j < 2 ^ k
      · exact Or.inl ⟨j, k3, h1, h2⟩
      · obtain ⟨D7, rfl⟩ : ∃ D7, j = D7 + 2 ^ k := ⟨j - 2 ^ k, by omega⟩
        rw [Nat.mul_add] at h1 h2
        refine Or.inr ⟨by omega, D7, by omega, by omega, ?_⟩
        rw [show i - s * 2 ^ k - s * D7 = i - (s * D7 + s * 2 ^ k) by omega]; exact h2
theorem H41 (s X : Nat) (k : Nat) : ∀ i, (m3 s k X).testBit i = true ↔
    ∃ j, j < 2 ^ k ∧ X.testBit (i + s * j) = true := by
  induction k with
  | zero =>
    intro i
    simp only [m3, Nat.pow_zero]
    constructor
    · intro h; exact ⟨0, by omega, by simpa using h⟩
    · rintro ⟨j, hj, h⟩
      have : j = 0 := by omega
      subst this; simpa using h
  | succ k R6 =>
    intro i
    simp only [m3, z7, s7, v78, Bool.or_eq_true, R6]
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    constructor
    · rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩)
      · exact ⟨j, by omega, h⟩
      · refine ⟨j + 2 ^ k, by omega, ?_⟩
        rw [Nat.mul_add, show i + (s * j + s * 2 ^ k) = s * 2 ^ k + i + s * j by omega]; exact h
    · rintro ⟨j, hj, h⟩
      by_cases k3 : j < 2 ^ k
      · exact Or.inl ⟨j, k3, h⟩
      · obtain ⟨D7, rfl⟩ : ∃ D7, j = D7 + 2 ^ k := ⟨j - 2 ^ k, by omega⟩
        refine Or.inr ⟨D7, by omega, ?_⟩
        rw [Nat.mul_add, show i + (s * D7 + s * 2 ^ k) = s * 2 ^ k + i + s * D7 by omega] at h; exact h
theorem R43 (X i : Nat) : (C3 X).testBit i = true ↔ ∃ j, j < 64 ∧ j ≤ i ∧ X.testBit (i - j) = true := by
 have h := k55 1 X 6 i
 simp only [Nat.one_mul] at h
 exact h
theorem z56 (X i : Nat) : (e9 X).testBit i = true ↔
  ∃ j, j < 64 ∧ 64 * j ≤ i ∧ X.testBit (i - 64 * j) = true := k55 64 X 6 i
theorem f1 (X i : Nat) : (j3 X).testBit i = true ↔ ∃ j, j < 64 ∧ X.testBit (i + j) = true := by
 have h := H41 1 X 6 i
 simp only [Nat.one_mul] at h
 exact h
theorem E53 (X i : Nat) : (h44 X).testBit i = true ↔ ∃ j, j < 64 ∧ X.testBit (i + 64 * j) = true :=
 H41 64 X 6 i
def H9 (w : Nat) : Nat → Nat → Nat
 | _, 0 => 0
 | x, n + 1 => Nat.lor (cond (w.testBit x) (2 ^ (64 * x)) 0) (H9 w (x + 1) n)
def o8 (w : Nat) : Nat := H9 w 0 64
theorem F86 (w : Nat) : ∀ (n x i : Nat), (H9 w x n).testBit i = true ↔
    ∃ y, x ≤ y ∧ y < x + n ∧ i = 64 * y ∧ w.testBit y = true
  | 0, x, i => by
    constructor
    · intro h; simp [H9] at h
    · rintro ⟨y, h1, h2, -, -⟩; exact absurd h2 (by omega)
  | n + 1, x, i => by
    simp only [H9, s7, Bool.or_eq_true, F86 w n (x + 1) i]
    constructor
    · rintro (h | ⟨y, h1, h2, V4, s0⟩)
      · cases hw : w.testBit x
        · rw [hw] at h; simp at h
        · rw [hw] at h
          simp only [Bool.cond_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
          exact ⟨x, by omega, by omega, h.symm, hw⟩
      · exact ⟨y, by omega, by omega, V4, s0⟩
    · rintro ⟨y, h1, h2, V4, s0⟩
      by_cases e : y = x
      · subst e
        left
        rw [s0]
        simp only [Bool.cond_true, Nat.testBit_two_pow, decide_eq_true_eq]
        exact V4.symm
      · exact Or.inr ⟨y, by omega, by omega, V4, s0⟩
theorem Q0 (w i : Nat) : (o8 w).testBit i = (decide (i < 4096) && decide (i % 64 = 0) && w.testBit (i / 64)) := by
 apply Bool.eq_iff_iff.2
 rw [o8, F86]
 simp only [Bool.and_eq_true, decide_eq_true_eq]
 constructor
 ·rintro ⟨y, -, h2, rfl, s0⟩
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rwa [show 64 * y / 64 = y by omega]
 ·rintro ⟨⟨h1, h2⟩, V4⟩
  exact ⟨i / 64, by omega, by omega, by omega, V4⟩
def U49 (n : Nat) : Nat := Nat.pow 2 n - 1
theorem i75 (n i : Nat) : (U49 n).testBit i = decide (i < n) := Nat.testBit_two_pow_sub_one n i
def O7 : Nat := U49 4096
theorem p4 (i : Nat) : O7.testBit i = decide (i < 4096) := i75 4096 i
def Q2 : Nat := O7 / W2
theorem H96 : Q2 = o8 W2 := by decide +kernel
theorem z4 (i : Nat) : Q2.testBit i = (decide (i < 4096) && decide (i % 64 = 0)) := by
 rw [H96, Q0, d5]
 by_cases h : i < 4096
 ·have : i / 64 < 64 := by omega
  simp [h, this]
 ·simp [h]
def Good (e : m8) : Prop :=
  ∀ i, e.2.1.testBit i = (decide (i < 4096) && e.1.testBit (i / 64)) ∧
    e.2.2.1.testBit i = (decide (i < 4096) && e.1.testBit (i % 64)) ∧
    e.2.2.2.1.testBit i = (decide (i < 4096) && decide (i % 64 = 0) && e.1.testBit (i / 64)) ∧
    e.2.2.2.2.testBit i = (decide (i < 4096) && (e.1.testBit (i / 64) != e.1.testBit (i % 64)))
def l2 (w r c s : Nat) : m8 := (w, r, c, s, Nat.xor r c)
def m6 (w s : Nat) : m8 := l2 w (C3 s) (e9 w) s
def mkD (w : Nat) : m8 := m6 w (o8 w)
theorem Y1 {w r c s : Nat}
  (L3 : ∀ i, r.testBit i = (decide (i < 4096) && w.testBit (i / 64)))
  (hc : ∀ i, c.testBit i = (decide (i < 4096) && w.testBit (i % 64)))
  (hs : ∀ i, s.testBit i = (decide (i < 4096) && decide (i % 64 = 0) && w.testBit (i / 64))) :
  Good (l2 w r c s) := by
 intro i
 refine ⟨L3 i, hc i, hs i, ?_⟩
 show (Nat.xor r c).testBit i = (decide (i < 4096) && (w.testBit (i / 64) != w.testBit (i % 64)))
 rw [l9, L3, hc]
 cases decide (i < 4096) <;> cases w.testBit (i / 64) <;> cases w.testBit (i % 64) <;> rfl
theorem J55 {w k : Nat} (hw : w < 2 ^ 64) (hk : 64 ≤ k) : w.testBit k = false :=
 Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) hk))
theorem n8 {w : Nat} (hw : w < 2 ^ 64) : Good (mkD w) := by
 apply Y1
 ·intro i
  apply Bool.eq_iff_iff.2
  rw [R43]
  simp only [Q0, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  ·rintro ⟨j, hj, s28, ⟨h1, h2⟩, V4⟩
   have e : (i - j) / 64 = i / 64 := by omega
   rw [e] at V4
   exact ⟨by omega, V4⟩
  ·rintro ⟨h1, h2⟩
   refine ⟨i % 64, by omega, by omega, ⟨by omega, by omega⟩, ?_⟩
   rwa [show (i - i % 64) / 64 = i / 64 by omega]
 ·intro i
  apply Bool.eq_iff_iff.2
  rw [z56]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  ·rintro ⟨j, hj, s28, h⟩
   have J0 : i - 64 * j < 64 := by
    by_contra hc
    rw [J55 hw (by omega)] at h
    exact Bool.noConfusion h
   rw [show i - 64 * j = i % 64 by omega] at h
   exact ⟨by omega, h⟩
  ·rintro ⟨h1, h2⟩
   refine ⟨i / 64, by omega, by omega, ?_⟩
   rwa [show i - 64 * (i / 64) = i % 64 by omega]
 ·exact Q0 w
def Z5 (a : m8) : m8 := l2 (Nat.xor a.1 W2) (Nat.xor a.2.1 O7) (Nat.xor a.2.2.1 O7) (Nat.xor a.2.2.2.1 Q2)
def G4 (c : Bool) (a d : m8) : m8 :=
 cond c (l2 (Nat.lor a.1 d.1) (Nat.lor a.2.1 d.2.1) (Nat.lor a.2.2.1 d.2.2.1) (Nat.lor a.2.2.2.1 d.2.2.2.1))
  (l2 (Nat.land a.1 d.1) (Nat.land a.2.1 d.2.1) (Nat.land a.2.2.1 d.2.2.1) (Nat.land a.2.2.2.1 d.2.2.2.1))
theorem W21 {a : m8} (h : Good a) : Good (Z5 a) := by
 apply Y1
 ·intro i
  simp only [l9, (h i).1, p4, d5]
  by_cases hi : i < 4096
  ·have : i / 64 < 64 := by omega
   simp [hi, this]
  ·simp [hi]
 ·intro i
  simp only [l9, (h i).2.1, p4, d5]
  by_cases hi : i < 4096
  ·have : i % 64 < 64 := by omega
   simp [hi, this]
  ·simp [hi]
 ·intro i
  simp only [l9, (h i).2.2.1, z4, d5]
  by_cases hi : i < 4096
  ·have : i / 64 < 64 := by omega
   by_cases h2 : i % 64 = 0 <;> simp [hi, this, h2]
  ·simp [hi]
theorem p15 (c : Bool) {a d : m8} (ha : Good a) (hd : Good d) : Good (G4 c a d) := by
 cases c
 ·apply Y1
  ·intro i; simp only [a9, (ha i).1, (hd i).1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [a9, (ha i).2.1, (hd i).2.1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [a9, (ha i).2.2.1, (hd i).2.2.1]
   cases decide (i < 4096) <;> cases decide (i % 64 = 0) <;> simp
 ·apply Y1
  ·intro i; simp only [s7, (ha i).1, (hd i).1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [s7, (ha i).2.1, (hd i).2.1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [s7, (ha i).2.2.1, (hd i).2.2.1]
   cases decide (i < 4096) <;> cases decide (i % 64 = 0) <;> simp
theorem y7 {e : m8} (h : Good e) (i : Nat) : e.2.2.2.2.testBit i = true ↔
  i < 4096 ∧ e.1.testBit (i / 64) ≠ e.1.testBit (i % 64) := by
 rw [(h i).2.2.2]; simp [bne_iff_ne]
theorem I1 {e : m8} (h : Good e) (i : Nat) : (Nat.land e.2.1 e.2.2.2.2).testBit i = true ↔
  i < 4096 ∧ e.1.testBit (i / 64) = true ∧ e.1.testBit (i % 64) = false := by
 rw [a9, (h i).1, (h i).2.2.2]
 by_cases hi : i < 4096
 ·simp only [hi, decide_true, Bool.true_and, true_and]
  cases e.1.testBit (i / 64) <;> cases e.1.testBit (i % 64) <;> simp
 ·simp [hi]
theorem i52 {e : m8} (h : Good e) (i : Nat) : (Nat.land e.2.2.1 e.2.2.2.2).testBit i = true ↔
  i < 4096 ∧ e.1.testBit (i % 64) = true ∧ e.1.testBit (i / 64) = false := by
 rw [a9, (h i).2.1, (h i).2.2.2]
 by_cases hi : i < 4096
 ·simp only [hi, decide_true, Bool.true_and, true_and]
  cases e.1.testBit (i / 64) <;> cases e.1.testBit (i % 64) <;> simp
 ·simp [hi]
def acc : List m8 → Nat → Nat → Nat × Nat
 | [], N4, C7 => (N4, C7)
 | e :: l, N4, C7 => acc l (Nat.lor N4 e.2.2.2.2) (Nat.lor C7 (Nat.land N4 e.2.2.2.2))
theorem k68 (i : Nat) : ∀ (l : List m8) (N4 C7 : Nat), C7.testBit i = true → (acc l N4 C7).2.testBit i = true
 | [], _, _, h => h
 | _ :: l, _, _, h => k68 i l _ _ (by rw [s7, h]; rfl)
theorem t9 (i : Nat) : ∀ (l : List m8) (N4 C7 : Nat) (u : m8), N4.testBit i = true → u ∈ l →
    u.2.2.2.2.testBit i = true → (acc l N4 C7).2.testBit i = true
  | [], _, _, _, _, hu, _ => by simp at hu
  | v :: l, N4, C7, u, h1, hu, h2 => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact k68 i l _ _ (by rw [s7, a9, h1, h2]; simp)
    · exact t9 i l _ _ u (by rw [s7, h1]; rfl) hu h2
theorem e8 (i : Nat) : ∀ (l : List m8) (N4 C7 : Nat) (u v : m8), u ∈ l → v ∈ l → u ≠ v →
    u.2.2.2.2.testBit i = true → v.2.2.2.2.testBit i = true → (acc l N4 C7).2.testBit i = true
  | [], _, _, _, _, hu, _, _, _, _ => by simp at hu
  | w :: l, N4, C7, u, v, hu, hv, W5, h1, h2 => by
    rcases List.mem_cons.1 hu with rfl | hu'
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact absurd rfl W5
      · exact t9 i l _ _ v (by rw [s7, h1, Bool.or_true]) hv' h2
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact t9 i l _ _ u (by rw [s7, h2, Bool.or_true]) hu' h1
      · exact e8 i l _ _ u v hu' hv' W5 h1 h2
def nl : List m8 → Nat → Nat
 | [], a => a
 | e :: l, a => nl l (Nat.lor a (Nat.land e.2.1 e.2.2.2.2))
def T4 : List m8 → Nat → Nat
 | [], a => a
 | e :: l, a => T4 l (Nat.lor a (Nat.land e.2.2.1 e.2.2.2.2))
theorem A26 (i : Nat) : ∀ (l : List m8) (a : Nat), a.testBit i = true → (nl l a).testBit i = true
 | [], _, h => h
 | _ :: l, _, h => A26 i l _ (by rw [s7, h]; rfl)
theorem O5 (i : Nat) : ∀ (l : List m8) (a : Nat) (u : m8), u ∈ l →
    (Nat.land u.2.1 u.2.2.2.2).testBit i = true → (nl l a).testBit i = true
  | [], _, _, hu, _ => by simp at hu
  | v :: l, a, u, hu, h => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact A26 i l _ (by rw [s7, h, Bool.or_true])
    · exact O5 i l _ u hu h
theorem I40 (i : Nat) : ∀ (l : List m8) (a : Nat), a.testBit i = true → (T4 l a).testBit i = true
 | [], _, h => h
 | _ :: l, _, h => I40 i l _ (by rw [s7, h]; rfl)
theorem M73 (i : Nat) : ∀ (l : List m8) (a : Nat) (u : m8), u ∈ l →
    (Nat.land u.2.2.1 u.2.2.2.2).testBit i = true → (T4 l a).testBit i = true
  | [], _, _, hu, _ => by simp at hu
  | v :: l, a, u, hu, h => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact I40 i l _ (by rw [s7, h, Bool.or_true])
    · exact M73 i l _ u hu h
theorem B35 (i : Nat) (l : List m8) (h : (nl l 0).testBit i = false) (u : m8) (hu : u ∈ l) :
  (Nat.land u.2.1 u.2.2.2.2).testBit i = false := by
 cases e : (Nat.land u.2.1 u.2.2.2.2).testBit i
 ·rfl
 ·rw [O5 i l 0 u hu e] at h; exact absurd h Bool.noConfusion
theorem s83 (i : Nat) (l : List m8) (h : (T4 l 0).testBit i = false) (u : m8) (hu : u ∈ l) :
  (Nat.land u.2.2.1 u.2.2.2.2).testBit i = false := by
 cases e : (Nat.land u.2.2.1 u.2.2.2.2).testBit i
 ·rfl
 ·rw [M73 i l 0 u hu e] at h; exact absurd h Bool.noConfusion
theorem w6 {a b : Nat} (h : Nat.beq (Nat.land a b) a = false) : ∃ i, a.testBit i = true ∧ b.testBit i = false := by
 obtain ⟨i, hi⟩ := Nat.exists_testBit_ne_of_ne (Nat.ne_of_beq_eq_false h)
 refine ⟨i, ?_⟩
 rw [a9] at hi
 revert hi
 cases a.testBit i <;> cases b.testBit i <;> simp
def S26 (sh y : Nat) : Bool := !(Nat.beq y 0) && !(Nat.beq y sh)
def A5 (sh a : Nat) : Bool := S26 sh (Nat.land sh a)
theorem w5 {sh a : Nat} (h : A5 sh a = true) : ∃ p k5, sh.testBit p = true ∧ sh.testBit k5 = true ∧
  a.testBit p = true ∧ a.testBit k5 = false := by
 simp only [A5, S26, Bool.and_eq_true, Bool.not_eq_true'] at h
 obtain ⟨p, hp⟩ := Nat.exists_testBit_of_ne_zero (Nat.ne_of_beq_eq_false h.1)
 obtain ⟨k5, e6⟩ := Nat.exists_testBit_ne_of_ne (Nat.ne_of_beq_eq_false h.2)
 rw [a9] at hp e6
 refine ⟨p, k5, ?_⟩
 revert hp e6
 cases sh.testBit p <;> cases a.testBit p <;> cases sh.testBit k5 <;> cases a.testBit k5 <;> simp
def v5 (u C7 : Nat) : Nat := Nat.land (j3 (Nat.xor u (Nat.land u C7))) Q2
def o3 (TD e : m8) (C7 : Nat) : Nat := v5 (Nat.land TD.2.2.2.2 e.2.2.2.2) C7
def k6 (sh a b : Nat) : Bool := A5 sh a || A5 sh b
def pr (p k5 : m8 × Nat) : Bool := k6 (Nat.land p.2 k5.2) p.1.2.2.2.1 k5.1.2.2.2.1
def q5 (TD : m8) (p : m8 × Nat) : Bool :=
 A5 (Nat.land p.2 TD.2.2.2.1) p.1.2.2.2.1 || A5 (Nat.land p.2 (Nat.xor TD.2.2.2.1 Q2)) p.1.2.2.2.1
def t4 {α : Type} : List α → Nat → List α
 | [], _ => []
 | w :: l, m => cond (Nat.beq (Nat.land m 1) 1) (w :: t4 l (Nat.shiftRight m 1)) (t4 l (Nat.shiftRight m 1))
theorem z2 {α : Type} : ∀ (l : List α) (m : Nat), (t4 l m).Sublist l
  | [], _ => List.Sublist.slnil
  | w :: l, m => by
    simp only [t4]
    cases Nat.beq (Nat.land m 1) 1
    · exact (z2 l _).cons w
    · exact (z2 l _).cons_cons w
def V7 {α : Type} (f : α → α → Bool) : List α → Bool
 | [] => true
 | p :: l => l.all (f p) && V7 f l
theorem q0 {α : Type} (f : α → α → Bool) : ∀ (L : List α), V7 f L = true → ∀ p ∈ L, ∀ k5 ∈ L, p ≠ k5 →
    f p k5 = true ∨ f k5 p = true
  | [], _, p, hp, _, _, _ => by simp at hp
  | p0 :: l, h, p, hp, k5, e6, t6 => by
    simp only [V7, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases List.mem_cons.1 hp with e1 | hp1 <;> rcases List.mem_cons.1 e6 with e2 | hp2
    · exact (t6 (by rw [e1, e2])).elim
    · rw [e1]; exact Or.inl (h1 k5 hp2)
    · rw [e2]; exact Or.inr (h1 p hp1)
    · exact q0 f l h2 p hp1 k5 hp2 t6
def l97 (TD : m8) (L : List m8) (b : Nat) (β : Bool) (C : List (m8 × Nat)) : Bool :=
 Nat.blt (b + 2) (L.length + C.length + p6 β) && V7 pr C && (!β || C.all (q5 TD))
def o4 (TD : m8) (L : List m8) (b : Nat) (β : Bool) (m : Nat) : Bool :=
 l97 TD L b β ((t4 L m).map (fun e => (e, o3 TD e (acc L 0 0).2)))
def i7 (TD : m8) (N4 : Nat) : Bool := !(Nat.beq (Nat.land TD.2.2.2.2 N4) TD.2.2.2.2)
def O6 (x4 b31 : Nat) : Bool := !(Nat.beq (Nat.land x4 b31) x4)
def y1 (TD : m8) (L : List m8) (t : Nat) : Bool :=
 Nat.beq t 0 && O6 (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0)
def r44 (GE X : Nat) : Nat := Nat.land (j3 (Nat.land GE (e9 X))) Q2
def r4 (LE Y : Nat) : Nat := Nat.land (h44 (Nat.land LE (C3 Y))) W2
def N5 (LE GE f8 NT E : Nat) : Nat := r4 LE (Nat.land (r44 GE (Nat.land E f8)) NT)
def V5 (LE GE f8 NT : Nat) : Nat → Nat → Nat
 | 0, E => E
 | n + 1, E => V5 LE GE f8 NT n (N5 LE GE f8 NT E)
def o20 (LE GE f8 NT t : Nat) : Bool := !(Nat.beq (V5 LE GE f8 NT (2 ^ t) W2) 0)
def x2 (TD : m8) (L : List m8) (t : Nat) : Bool :=
 o20 (Nat.xor O7 (nl L 0)) (Nat.xor O7 (T4 L 0)) TD.1 (Nat.xor TD.2.2.2.1 Q2) t
def X4 (L : List m8) (b : Nat) : Bool := Nat.blt (b + 1) L.length
section B94
variable {T : Nat} {TD : m8} {L : List m8}
theorem M0 {v : Nat} (h : v ∈ (L.map Prod.fst).toFinset) : ∃ e ∈ L, e.1 = v := by
 rw [List.mem_toFinset, List.mem_map] at h; exact h
theorem F1 (b6 : TD.1 = T) (b4 : Good TD) (hL : ∀ e ∈ L, Good e) {e : m8} (he : e ∈ L) {p : Nat}
  (h : (o3 TD e (acc L 0 0).2).testBit p = true) :
  p < 4096 ∧ p % 64 = 0 ∧ ∀ hp : p / 64 < 64, E0 Z2 (Q5 T) (L.map Prod.fst).toFinset e.1 ⟨p / 64, hp⟩ := by
 unfold o3 v5 at h
 simp only [a9, z4, Bool.and_eq_true, decide_eq_true_eq] at h
 obtain ⟨h1, hp1, hp2⟩ := h
 refine ⟨hp1, hp2, fun hp => ?_⟩
 obtain ⟨j, hj, k9⟩ := (f1 _ _).1 h1
 simp only [l9, a9] at k9
 have e1 : (p + j) / 64 = p / 64 := by omega
 have e2 : (p + j) % 64 = j := by omega
 have hu : TD.2.2.2.2.testBit (p + j) = true ∧ e.2.2.2.2.testBit (p + j) = true ∧
   (acc L 0 0).2.testBit (p + j) = false := by
  revert k9
  cases TD.2.2.2.2.testBit (p + j) <;> cases e.2.2.2.2.testBit (p + j) <;>
   cases (acc L 0 0).2.testBit (p + j) <;> simp
 obtain ⟨D5, q7, X8⟩ := hu
 rw [y7 b4, e1, e2, b6] at D5
 have Y9 := (y7 (hL e he) _).1 q7
 rw [e1, e2] at Y9
 refine ⟨⟨j, hj⟩, D5.2, Y9.2, fun v hv H5 => ?_⟩
 obtain ⟨e', t3, rfl⟩ := M0 hv
 show e'.1.testBit (p / 64) = e'.1.testBit j
 by_contra t6
 have V4 : e'.2.2.2.2.testBit (p + j) = true := by
  rw [y7 (hL e' t3), e1, e2]; exact ⟨D5.1, t6⟩
 have G3 : e' ≠ e := fun d4 => H5 (by rw [d4])
 rw [e8 (p + j) L 0 0 e' e t3 he G3 V4 q7] at X8
 exact Bool.noConfusion X8
theorem e7 (b6 : TD.1 = T) (b4 : Good TD) (hL : ∀ e ∈ L, Good e) {e e' : m8} (he : e ∈ L) (t3 : e' ∈ L)
    (t6 : e.1 ≠ e'.1) (h : pr (e, o3 TD e (acc L 0 0).2) (e', o3 TD e' (acc L 0 0).2) = true) :
    U0 Z2 (Q5 T) (L.map Prod.fst).toFinset e.1 e'.1 := by
  have key : ∀ f : m8, Good f → A5 (Nat.land (o3 TD e (acc L 0 0).2) (o3 TD e' (acc L 0 0).2)) f.2.2.2.1 = true →
      ∃ x y : Fin 64, E0 Z2 (Q5 T) (L.map Prod.fst).toFinset e.1 x ∧
        E0 Z2 (Q5 T) (L.map Prod.fst).toFinset e'.1 x ∧
        E0 Z2 (Q5 T) (L.map Prod.fst).toFinset e.1 y ∧
        E0 Z2 (Q5 T) (L.map Prod.fst).toFinset e'.1 y ∧ f.1.testBit x.val ≠ f.1.testBit y.val := by
    intro f hf hv
    obtain ⟨p, k5, h1, h2, V4, s0⟩ := w5 hv
    rw [a9, Bool.and_eq_true] at h1 h2
    obtain ⟨Y5, Q8, U6⟩ := F1 b6 b4 hL he h1.1
    obtain ⟨-, -, J6⟩ := F1 b6 b4 hL t3 h1.2
    obtain ⟨N4, C7, R9⟩ := F1 b6 b4 hL he h2.1
    obtain ⟨-, -, p3⟩ := F1 b6 b4 hL t3 h2.2
    have u6 : p / 64 < 64 := by omega
    have N2 : k5 / 64 < 64 := by omega
    rw [(hf p).2.2.1] at V4
    rw [(hf k5).2.2.1] at s0
    simp only [Y5, Q8, N4, C7, decide_true, Bool.true_and] at V4 s0
    refine ⟨⟨p / 64, u6⟩, ⟨k5 / 64, N2⟩, U6 u6, J6 u6, R9 N2, p3 N2, ?_⟩
    show f.1.testBit (p / 64) ≠ f.1.testBit (k5 / 64)
    rw [V4, s0]; exact Bool.noConfusion
  unfold pr k6 at h
  dsimp only at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨x, y, s1, s2, j8, M6, hd⟩ := key e (hL e he) h
    exact ⟨t6, x, y, s1, s2, j8, M6, Or.inl hd⟩
  · obtain ⟨x, y, s1, s2, j8, M6, hd⟩ := key e' (hL e' t3) h
    exact ⟨t6, x, y, s1, s2, j8, M6, Or.inr hd⟩
theorem h68 (b6 : TD.1 = T) (b4 : Good TD) (hL : ∀ e ∈ L, Good e) {e : m8} (he : e ∈ L)
  (h : q5 TD (e, o3 TD e (acc L 0 0).2) = true) : w8 Z2 (Q5 T) (L.map Prod.fst).toFinset e.1 := by
 unfold q5 at h
 dsimp only at h
 rw [Bool.or_eq_true] at h
 rcases h with h | h
 ·obtain ⟨p, k5, h1, h2, V4, s0⟩ := w5 h
  rw [a9, Bool.and_eq_true] at h1 h2
  obtain ⟨Y5, Q8, U6⟩ := F1 b6 b4 hL he h1.1
  obtain ⟨N4, C7, R9⟩ := F1 b6 b4 hL he h2.1
  have u6 : p / 64 < 64 := by omega
  have N2 : k5 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [(b4 p).2.2.1] at t1
  rw [(b4 k5).2.2.1] at t2
  rw [(hL e he p).2.2.1] at V4
  rw [(hL e he k5).2.2.1] at s0
  simp only [Y5, Q8, N4, C7, decide_true, Bool.true_and, b6] at V4 s0 t1 t2
  refine ⟨⟨p / 64, u6⟩, ⟨k5 / 64, N2⟩, U6 u6, R9 N2, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (k5 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (k5 / 64)
   rw [V4, s0]; exact Bool.noConfusion
 ·obtain ⟨p, k5, h1, h2, V4, s0⟩ := w5 h
  rw [a9, Bool.and_eq_true] at h1 h2
  obtain ⟨Y5, Q8, U6⟩ := F1 b6 b4 hL he h1.1
  obtain ⟨N4, C7, R9⟩ := F1 b6 b4 hL he h2.1
  have u6 : p / 64 < 64 := by omega
  have N2 : k5 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [l9, (b4 p).2.2.1, z4] at t1
  rw [l9, (b4 k5).2.2.1, z4] at t2
  rw [(hL e he p).2.2.1] at V4
  rw [(hL e he k5).2.2.1] at s0
  simp only [Y5, Q8, N4, C7, decide_true, Bool.true_and, b6, Bool.xor_true, Bool.not_eq_true'] at V4 s0 t1 t2
  refine ⟨⟨p / 64, u6⟩, ⟨k5 / 64, N2⟩, U6 u6, R9 N2, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (k5 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (k5 / 64)
   rw [V4, s0]; exact Bool.noConfusion
theorem Z7 (ok : Nat → Prop) (t : Nat) (b6 : TD.1 = T) (b4 : Good TD) (hL : ∀ e ∈ L, Good e)
  (R1 : (L.map Prod.fst).Nodup) {b : Nat} {β : Bool} {m : Nat} (h : o4 TD L b β m = true) :
  ¬ I4 Z2 ok T (L.map Prod.fst).toFinset b t := by
 intro L3
 have W7 := b0 Z2 (Q5 T) ok T (fun _ => rfl) L3
 unfold o4 l97 at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨⟨D9, o7⟩, k4⟩ := h
 have o5 := z2 L m
 have T6 : ((t4 L m).map Prod.fst).Nodup := R1.sublist (o5.map Prod.fst)
 have d8 : ∀ i ∈ ((t4 L m).map Prod.fst).toFinset, ∃ e ∈ t4 L m, e.1 = i := by
  intro i hi; rw [List.mem_toFinset, List.mem_map] at hi; exact hi
 have Y8 : U9 Z2 (Q5 T) (L.map Prod.fst).toFinset ((t4 L m).map Prod.fst).toFinset β := by
  refine ⟨fun w hw => ?_, ?_, ?_⟩
  ·obtain ⟨e, he, rfl⟩ := d8 w hw
   exact List.mem_toFinset.2 (List.mem_map_of_mem (o5.subset he))
  ·intro i hi j hj hij
   obtain ⟨K5, Y2, rfl⟩ := d8 i hi
   obtain ⟨W3, R3, rfl⟩ := d8 j hj
   have t6 : (K5, o3 TD K5 (acc L 0 0).2) ≠ (W3, o3 TD W3 (acc L 0 0).2) :=
    fun d4 => hij (by rw [(Prod.mk.inj d4).1])
   rcases q0 pr _ o7 _ (List.mem_map_of_mem (f := fun e => (e, o3 TD e (acc L 0 0).2)) Y2)
    _ (List.mem_map_of_mem (f := fun e => (e, o3 TD e (acc L 0 0).2)) R3) t6 with h1 | h1
   ·exact e7 b6 b4 hL (o5.subset Y2) (o5.subset R3) hij h1
   ·exact f84 Z2 (Q5 T) (e7 b6 b4 hL (o5.subset R3) (o5.subset Y2) (Ne.symm hij) h1)
  ·intro hb i hi
   obtain ⟨K5, Y2, rfl⟩ := d8 i hi
   rw [hb] at k4
   simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at k4
   exact h68 b6 b4 hL (o5.subset Y2)
    (k4 _ (List.mem_map_of_mem (f := fun e => (e, o3 TD e (acc L 0 0).2)) Y2))
 have h1 := W7.2 _ β Y8
 rw [List.toFinset_card_of_nodup R1, List.toFinset_card_of_nodup T6, List.length_map, List.length_map] at h1
 have h2 : b + 2 < L.length + ((t4 L m).map (fun e => (e, o3 TD e (acc L 0 0).2))).length + p6 β := by
  rw [← Nat.blt_eq]; exact D9
 rw [List.length_map] at h2
 omega
theorem u4 (ok : Nat → Prop) (b t : Nat) (b6 : TD.1 = T) (b4 : Good TD) (hL : ∀ e ∈ L, Good e)
  (h : y1 TD L t = true) : ¬ I4 Z2 ok T (L.map Prod.fst).toFinset b t := by
 intro L3
 unfold y1 O6 at h
 rw [Bool.and_eq_true, Bool.not_eq_true'] at h
 obtain ⟨G7, h⟩ := h
 have a51 : t = 0 := Nat.eq_of_beq_eq_true G7
 subst a51
 have hm := b22 Z2 (Q5 T) ok T (fun _ => rfl) L3
 obtain ⟨i, h1, h2⟩ := w6 h
 obtain ⟨E3, C2, E16⟩ := (I1 b4 i).1 h1
 rw [b6] at C2 E16
 obtain ⟨w, hw, J8, S53⟩ := hm ⟨i / 64, by omega⟩ ⟨i % 64, by omega⟩ C2 E16
 obtain ⟨e, he, rfl⟩ := M0 hw
 have V4 := (I1 (hL e he) i).2 ⟨E3, J8, S53⟩
 rw [O5 i L 0 e he V4] at h2
 exact Bool.noConfusion h2
theorem h50 (hL : ∀ e ∈ L, Good e) {i x y : Nat} (hi : i < 4096) (hx : i / 64 = x) (hy : i % 64 = y)
  (A7 : x < 64) (O0 : y < 64) (h : (Nat.xor O7 (nl L 0)).testBit i = true) :
  Le Z2 (L.map Prod.fst).toFinset ⟨x, A7⟩ ⟨y, O0⟩ := by
 subst hx hy
 rw [l9, p4] at h
 simp only [hi, decide_true, Bool.true_xor, Bool.not_eq_true'] at h
 intro w hw h1
 obtain ⟨e, he, rfl⟩ := M0 hw
 have d4 := B35 i L h e he
 show e.1.testBit (i % 64) = true
 cases e2 : e.1.testBit (i % 64)
 ·rw [(I1 (hL e he) i).2 ⟨hi, h1, e2⟩] at d4; exact absurd d4 Bool.noConfusion
 ·rfl
theorem g77 (hL : ∀ e ∈ L, Good e) {i x y : Nat} (hi : i < 4096) (hx : i / 64 = x) (hy : i % 64 = y)
  (A7 : x < 64) (O0 : y < 64) (h : (Nat.xor O7 (T4 L 0)).testBit i = true) :
  Le Z2 (L.map Prod.fst).toFinset ⟨y, O0⟩ ⟨x, A7⟩ := by
 subst hx hy
 rw [l9, p4] at h
 simp only [hi, decide_true, Bool.true_xor, Bool.not_eq_true'] at h
 intro w hw h1
 obtain ⟨e, he, rfl⟩ := M0 hw
 have d4 := s83 i L h e he
 show e.1.testBit (i / 64) = true
 cases e2 : e.1.testBit (i / 64)
 ·rw [(i52 (hL e he) i).2 ⟨hi, h1, e2⟩] at d4; exact absurd d4 Bool.noConfusion
 ·rfl
def Inv (L : List m8) (T E j : Nat) : Prop :=
  (∀ i, 64 ≤ i → E.testBit i = false) ∧
    ∀ r (L3 : r < 64), E.testBit r = true → y9 Z2 (Q5 T) (L.map Prod.fst).toFinset j ⟨r, L3⟩
theorem I86 (b6 : TD.1 = T) (b4 : Good TD) (hL : ∀ e ∈ L, Good e) {E j : Nat} (C60 : Inv L T E j) :
  Inv L T (N5 (Nat.xor O7 (nl L 0)) (Nat.xor O7 (T4 L 0)) TD.1 (Nat.xor TD.2.2.2.1 Q2) E) (j + 1) := by
 refine ⟨fun i hi => ?_, fun r L3 h => ?_⟩
 ·unfold N5 r4
  rw [a9, d5]
  simp only [show ¬ i < 64 by omega, decide_false, Bool.and_false]
 unfold N5 r4 at h
 rw [a9, Bool.and_eq_true] at h
 obtain ⟨F6, Q9, W63⟩ := (E53 _ _).1 h.1
 rw [a9, Bool.and_eq_true] at W63
 obtain ⟨g75, z93⟩ := W63
 have u76 : r + 64 * F6 < 4096 := by omega
 have m39 := h50 hL u76 (show (r + 64 * F6) / 64 = F6 by omega) (show (r + 64 * F6) % 64 = r by omega) Q9 L3 g75
 obtain ⟨D7, L28, S93, s25⟩ := (R43 _ _).1 z93
 rw [a9, Bool.and_eq_true] at s25
 obtain ⟨W9, K12⟩ := s25
 rw [l9, (b4 _).2.2.1, z4] at K12
 have U58 : decide (r + 64 * F6 - D7 < 4096) = true ∧ decide ((r + 64 * F6 - D7) % 64 = 0) = true ∧
   TD.1.testBit ((r + 64 * F6 - D7) / 64) = false := by
  revert K12
  cases decide (r + 64 * F6 - D7 < 4096) <;> cases decide ((r + 64 * F6 - D7) % 64 = 0) <;>
   cases TD.1.testBit ((r + 64 * F6 - D7) / 64) <;> simp
 obtain ⟨W51, I23, l3⟩ := U58
 have Y55 := of_decide_eq_true W51
 have q67 := of_decide_eq_true I23
 have K5 : r + 64 * F6 - D7 = 64 * F6 := by omega
 rw [K5] at W9 l3
 rw [show 64 * F6 / 64 = F6 by omega, b6] at l3
 unfold r44 at W9
 rw [a9, Bool.and_eq_true] at W9
 obtain ⟨W46, -⟩ := W9
 obtain ⟨p, hp, hP⟩ := (f1 _ _).1 W46
 rw [a9, Bool.and_eq_true] at hP
 obtain ⟨Q83, k9⟩ := hP
 have N96 : 64 * F6 + p < 4096 := by omega
 have U10 := g77 hL N96 (show (64 * F6 + p) / 64 = F6 by omega) (show (64 * F6 + p) % 64 = p by omega) Q9 hp Q83
 obtain ⟨k, hk, X13, L63⟩ := (z56 _ _).1 k9
 rw [a9, Bool.and_eq_true] at L63
 obtain ⟨Q4, X7⟩ := L63
 have D9 : 64 * F6 + p - 64 * k < 64 := by
  by_contra hc
  rw [C60.1 _ (by omega)] at Q4
  exact Bool.noConfusion Q4
 rw [show 64 * F6 + p - 64 * k = p by omega] at Q4 X7
 rw [b6] at X7
 exact ⟨⟨p, hp⟩, ⟨F6, Q9⟩, C60.2 p hp Q4, X7, U10, l3, m39⟩
theorem D52 (b6 : TD.1 = T) (b4 : Good TD) (hL : ∀ e ∈ L, Good e) :
    ∀ (n : Nat) {E j : Nat}, Inv L T E j →
      Inv L T (V5 (Nat.xor O7 (nl L 0)) (Nat.xor O7 (T4 L 0)) TD.1 (Nat.xor TD.2.2.2.1 Q2) n E) (j + n)
  | 0, _, _, h => h
  | n + 1, E, j, h => by
    have := D52 b6 b4 hL n (I86 b6 b4 hL h)
    rw [show j + 1 + n = j + (n + 1) by omega] at this
    exact this
theorem q53 (ok : Nat → Prop) (b t : Nat) (b6 : TD.1 = T) (b4 : Good TD) (hL : ∀ e ∈ L, Good e)
  (h : x2 TD L t = true) : ¬ I4 Z2 ok T (L.map Prod.fst).toFinset b t := by
 intro R7
 have hI : Inv L T W2 0 := ⟨fun i hi => by rw [d5]; exact decide_eq_false (by omega), fun _ _ _ => trivial⟩
 have Z0 := D52 b6 b4 hL (2 ^ t) hI
 rw [Nat.zero_add] at Z0
 unfold x2 o20 at h
 rw [Bool.not_eq_true'] at h
 obtain ⟨r, V9⟩ := Nat.exists_testBit_of_ne_zero (Nat.ne_of_beq_eq_false h)
 have L3 : r < 64 := by
  by_contra hc
  rw [Z0.1 r (by omega)] at V9
  exact Bool.noConfusion V9
 exact N51 Z2 (Q5 T) ok T (fun _ => rfl) R7 ⟨r, L3⟩ (Z0.2 r L3 V9)
theorem o1 (ok : Nat → Prop) (b t : Nat) (R1 : (L.map Prod.fst).Nodup)
    (h : X4 L b = true) : ¬ I4 Z2 ok T (L.map Prod.fst).toFinset b t := by
  intro L3
  have W7 := b0 Z2 (Q5 T) ok T (fun _ => rfl) L3
  have Y8 : U9 Z2 (Q5 T) (L.map Prod.fst).toFinset ∅ true :=
    ⟨Finset.empty_subset _, fun i hi => absurd hi (Finset.notMem_empty i),
      fun _ i hi => absurd hi (Finset.notMem_empty i)⟩
  have h1 := W7.2 ∅ true Y8
  rw [List.toFinset_card_of_nodup R1, List.length_map, Finset.card_empty] at h1
  unfold X4 at h
  rw [Nat.blt_eq] at h
  simp only [p6] at h1
  omega
end B94
end U3
namespace l0
def l1 : Nat := 2 ^ 64 - 1
theorem P3 (p : Nat) : l1.testBit p = decide (p < 64) := Nat.testBit_two_pow_sub_one 64 p
theorem b5 : l1 < 2 ^ 64 := by unfold l1; omega
theorem r68 (a : Nat) (ha : a < 2 ^ 64) : l1 ^^^ a < 2 ^ 64 := Nat.xor_lt_two_pow b5 ha
theorem Y7 (y : Nat) (hy : y < 2 ^ 64) : y &&& l1 = y := by
 unfold l1; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hy]
def bitsOf : List Bool → Nat
 | [] => 0
 | b :: l => cond b 1 0 + 2 * bitsOf l
theorem L86 : ∀ (l : List Bool) (n : Nat), (bitsOf l).testBit n = l.getD n false
  | [], n => by simp [bitsOf]
  | b :: l, 0 => by
      have h : (cond b 1 0 + 2 * bitsOf l) % 2 = cond b 1 0 := by cases b <;> simp only [cond] <;> omega
      simp only [bitsOf, Nat.testBit_zero, h, List.getD_cons_zero]
      cases b <;> rfl
  | b :: l, n + 1 => by
      have h : (cond b 1 0 + 2 * bitsOf l) / 2 = bitsOf l := by cases b <;> simp only [cond] <;> omega
      rw [bitsOf, Nat.testBit_succ, h, List.getD_cons_succ, L86 l n]
theorem X48 : ∀ (l : List Bool), bitsOf l < 2 ^ l.length
  | [] => by simp [bitsOf]
  | b :: l => by
      have := X48 l
      rw [bitsOf, List.length_cons, Nat.pow_succ]
      generalize 2 ^ l.length = m at *
      cases b <;> simp only [cond] <;> omega
theorem getD_eq (l : List Bool) (n : Nat) : l.getD n false = (l[n]?).getD false := by
 rw [List.getD_eq_getElem?_getD]
def B7 (i : Nat) : Nat := ((List.range 64).filter (fun p => p.testBit i)).foldr (fun p acc => acc ||| (1 <<< p)) 0
def A6 : List Nat := (List.range 6).map B7
theorem p59 : ∀ i < 6, B7 i = bitsOf ((List.range 64).map (fun p => p.testBit i)) := by
 decide +kernel
theorem O70 (i : Nat) (hi : i < 6) : B7 i < 2 ^ 64 := by
 rw [p59 i hi]
 have := X48 ((List.range 64).map (fun p => p.testBit i))
 simpa using this
theorem w98 (i : Nat) (hi : i < 6) (p : Nat) (hp : p < 64) : (B7 i).testBit p = p.testBit i := by
 rw [p59 i hi, L86, getD_eq, List.getElem?_map, List.getElem?_range hp]; rfl
theorem V1 : ∀ v ∈ A6, v < 2 ^ 64 := by
 intro v hv
 simp only [A6, List.mem_map, List.mem_range] at hv
 obtain ⟨i, hi, rfl⟩ := hv
 exact O70 i hi
open PEqualNP.CircuitLowerBounds in
def T8 : GateOp → List Nat → Nat
 | GateOp.and, xs => xs.foldr (fun x y => x &&& y) l1
 | GateOp.or, xs => xs.foldr (fun x y => x ||| y) 0
 | GateOp.not, xs => l1 ^^^ xs.headD 0
 | _, _ => 0
open PEqualNP.CircuitLowerBounds in
def O4 (w : List Nat) (g : Gate) : List Nat := w ++ [T8 g.op (g.inputs.map fun i => w.getD i 0)]
open PEqualNP.CircuitLowerBounds in
def F0 (t5 : List Gate) : List Nat := t5.foldl O4 A6
open PEqualNP.CircuitLowerBounds in
def x7 (op : GateOp) : Prop := op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not
def L0 (p : Nat) : List Bool := List.ofFn (fun i : Fin 6 => p.testBit i)
theorem Y72 : ∀ p < 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => p.testBit i) = p := by
 simp only [PEqualNP.MetaComplexity.tableIndex, Fin.sum_univ_six]
 decide +kernel
theorem p93 (p : Nat) (hp : p < 64) : ∀ xs : List Nat,
    (xs.foldr (fun x y => x &&& y) l1).testBit p = (xs.map fun v => v.testBit p).all id
  | [] => by simp [P3, hp]
  | x :: xs => by
      rw [List.foldr_cons, Nat.testBit_and, p93 p hp xs]; simp
theorem e94 (p : Nat) : ∀ xs : List Nat,
    (xs.foldr (fun x y => x ||| y) 0).testBit p = (xs.map fun v => v.testBit p).any id
  | [] => by simp
  | x :: xs => by
      rw [List.foldr_cons, Nat.testBit_or, e94 p xs]; simp
open PEqualNP.CircuitLowerBounds in
theorem F63 (op : GateOp) (L5 : x7 op) (xs : List Nat) (p : Nat) (hp : p < 64) :
  (T8 op xs).testBit p = op.eval (xs.map fun v => v.testBit p) := by
 rcases L5 with rfl | rfl | rfl
 ·exact p93 p hp xs
 ·exact e94 p xs
 ·show (l1 ^^^ xs.headD 0).testBit p = !((xs.map fun v => v.testBit p).headD false)
  rw [Nat.testBit_xor, P3, decide_eq_true hp]
  cases xs <;> simp
theorem G60 : ∀ xs : List Nat, xs.foldr (fun x y => x &&& y) l1 < 2 ^ 64
 | [] => b5
 | x :: xs => Nat.and_lt_two_pow x (G60 xs)
theorem h15 : ∀ xs : List Nat, (∀ v ∈ xs, v < 2 ^ 64) → xs.foldr (fun x y => x ||| y) 0 < 2 ^ 64
 | [], _ => by decide
 | x :: xs, h => Nat.or_lt_two_pow (h x (by simp)) (h15 xs (fun v hv => h v (by simp [hv])))
open PEqualNP.CircuitLowerBounds in
theorem a6 (op : GateOp) (xs : List Nat) (h : ∀ v ∈ xs, v < 2 ^ 64) : T8 op xs < 2 ^ 64 := by
  cases op with
  | and => exact G60 xs
  | or => exact h15 xs h
  | not =>
    apply r68
    cases xs with
    | nil => show 0 < 2 ^ 64; decide
    | cons x xs => exact h x (by simp)
  | mod m => show 0 < 2 ^ 64; decide
  | maj => show 0 < 2 ^ 64; decide
theorem K4 (w : List Nat) (p i : Nat) : (w.getD i 0).testBit p = (w.map fun v => v.testBit p).getD i false := by
 rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
 cases w[i]? <;> simp
theorem B2 (w : List Nat) (hw : ∀ v ∈ w, v < 2 ^ 64) (i : Nat) : w.getD i 0 < 2 ^ 64 := by
 rw [List.getD_eq_getElem?_getD]
 cases h : w[i]? with
 | none => show 0 < 2 ^ 64; decide
 | some v => exact hw v (List.mem_of_getElem? h)
open PEqualNP.CircuitLowerBounds in
theorem z9 (p : Nat) (hp : p < 64) : ∀ (t5 : List Gate) (w : List Nat) (w' : List Bool),
    (∀ g ∈ t5, x7 g.op) → w.map (fun v => v.testBit p) = w' → (∀ v ∈ w, v < 2 ^ 64) →
    (t5.foldl O4 w).map (fun v => v.testBit p) =
      t5.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w' ∧
    ∀ v ∈ t5.foldl O4 w, v < 2 ^ 64
  | [], w, w', _, h, J0 => ⟨h, J0⟩
  | g :: t5, w, w', L5, h, J0 => by
      rw [List.foldl_cons, List.foldl_cons]
      apply z9 p hp t5
      · exact fun g' hg' => L5 g' (by simp [hg'])
      · rw [O4, List.map_append, h, List.map_cons, List.map_nil,
          F63 g.op (L5 g (by simp)) _ p hp, List.map_map]
        congr 3
        apply List.map_congr_left
        intro i _
        simp only [Function.comp, K4, h]
      · intro v hv
        rw [O4, List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact J0 v hv
        · apply a6
          intro x hx
          simp only [List.mem_map] at hx
          obtain ⟨i, _, rfl⟩ := hx
          exact B2 w J0 i
theorem D79 (p : Nat) (hp : p < 64) : A6.map (fun v => v.testBit p) = L0 p := by
 simp only [A6, List.map_map, L0]
 have : ∀ i ∈ List.range 6, ((fun v : Nat => v.testBit p) ∘ B7) i = p.testBit i := by
  intro i hi; exact w98 i (List.mem_range.mp hi) p hp
 rw [List.map_congr_left this]
 rfl
theorem L8 (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : ∀ p < 64, x.testBit p = y.testBit p) :
  x = y := by
 apply Nat.eq_of_testBit_eq
 intro p
 rcases Nat.lt_or_ge p 64 with hp | hp
 ·exact h p hp
 ·rw [Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hp)),
   Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hp))]
open PEqualNP.CircuitLowerBounds in
theorem o38 (T s : Nat) (b6 : T < 2 ^ 64)
    (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x => T.testBit (PEqualNP.MetaComplexity.tableIndex x)) s) :
    ∃ (t5 : List Gate) (o : Nat), (∀ g ∈ t5, x7 g.op ∧ g.inputs.length ≤ 2) ∧ t5.length ≤ s ∧
      (F0 t5).getD o 0 = T ∧ ∀ v ∈ F0 t5, v < 2 ^ 64 := by
  obtain ⟨C, Z9, Q7, q9⟩ := h
  have L5 : ∀ g ∈ C.gates, x7 g.op := by
    intro g hg
    have := (Z9 g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact this
  have D9 := (z9 0 (by decide) C.gates A6 _ L5 rfl V1).2
  refine ⟨C.gates, C.output, fun g hg => ⟨L5 g hg, (Z9 g hg).2⟩, Q7, ?_, D9⟩
  apply L8 _ _ (B2 _ D9 _) b6
  intro p hp
  have hw := (z9 p hp C.gates A6 (L0 p) L5 (D79 p hp) V1).1
  have he : C.eval (L0 p) = T.testBit (PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => p.testBit i)) :=
    q9 (fun i : Fin 6 => p.testBit i)
  rw [Y72 p hp] at he
  rw [← he, K4]
  show _ = (C.wires (L0 p)).getD C.output false
  unfold Circuit.wires
  rw [← hw]
abbrev B3 := PEqualNP.CircuitLowerBounds.GateOp × List Nat
def G8 (g : B3) : Nat := T8 g.1 g.2
def P2 (L : List B3) : List Nat := L.map G8
def I5 : List Nat → List B3 → Prop
 | _, [] => True
 | A, g :: L => (∀ x ∈ g.2, x ∈ A ∨ x = 0 ∨ x = l1) ∧ I5 (A ++ [G8 g]) L
open PEqualNP.CircuitLowerBounds in
def H7 : List Nat → List Gate → List B3
 | _, [] => []
 | w, g :: t5 => (g.op, g.inputs.map fun i => w.getD i 0) :: H7 (O4 w g) t5
open PEqualNP.CircuitLowerBounds in
theorem l4 : ∀ (t5 : List Gate) (w : List Nat),
    I5 w (H7 w t5) ∧ w ++ P2 (H7 w t5) = t5.foldl O4 w ∧ (H7 w t5).length = t5.length ∧
    ∀ g ∈ H7 w t5, ∃ C5 ∈ t5, g.1 = C5.op ∧ g.2.length = C5.inputs.length
  | [], w => ⟨trivial, by simp [P2, H7], rfl, by simp [H7]⟩
  | g :: t5, w => by
      obtain ⟨h1, h2, V4, s0⟩ := l4 t5 (O4 w g)
      refine ⟨⟨?_, h1⟩, ?_, by simp [H7, V4], ?_⟩
      · intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨i, _, rfl⟩ := hx
        rw [List.getD_eq_getElem?_getD]
        cases h : w[i]? with
        | none => exact Or.inr (Or.inl rfl)
        | some v => exact Or.inl (List.mem_of_getElem? h)
      · rw [List.foldl_cons, ← h2, H7, P2, List.map_cons, O4]
        simp [P2, G8]
      · intro g' hg'
        simp only [H7, List.mem_cons] at hg'
        rcases hg' with rfl | hg'
        · exact ⟨g, by simp, rfl, by simp⟩
        · obtain ⟨C5, G5, e1, e2⟩ := s0 g' hg'
          exact ⟨C5, by simp [G5], e1, e2⟩
theorem m41 (T : Nat) (C8 : T ≠ 0)
    (t5 : List PEqualNP.CircuitLowerBounds.Gate) (o : Nat)
    (hg : ∀ g ∈ t5, x7 g.op ∧ g.inputs.length ≤ 2) (n9 : (F0 t5).getD o 0 = T) :
    ∃ L : List B3, I5 A6 L ∧ L.length = t5.length ∧ (∀ g ∈ L, x7 g.1 ∧ g.2.length ≤ 2) ∧
      T ∈ A6 ++ P2 L := by
  obtain ⟨h1, h2, V4, s0⟩ := l4 t5 A6
  refine ⟨H7 A6 t5, h1, V4, ?_, ?_⟩
  · intro g hg'
    obtain ⟨C5, G5, e1, e2⟩ := s0 g hg'
    rw [e1, e2]; exact hg C5 G5
  · rw [h2]
    rw [F0, List.getD_eq_getElem?_getD] at n9
    cases h : (t5.foldl O4 A6)[o]? with
    | none => rw [h] at n9; exact absurd n9.symm C8
    | some v => rw [h] at n9; subst n9; exact List.mem_of_getElem? h
open PEqualNP.CircuitLowerBounds in
def n7 : List Nat → List B3 → Prop
  | _, [] => True
  | A, g :: L => G8 g ∉ A ∧ (G8 g ≠ 0 ∧ G8 g ≠ l1) ∧
      ((∃ x y, (g.1 = GateOp.and ∨ g.1 = GateOp.or) ∧ g.2 = [x, y] ∧ x ∈ A ∧ y ∈ A ∧ x ≠ y ∧ x ≠ l1 ^^^ y) ∨
       (∃ x, g.1 = GateOp.not ∧ g.2 = [x] ∧ x ∈ A)) ∧
      (L = [] ∨ ∃ g' ∈ L, G8 g ∈ g'.2) ∧ n7 (A ++ [G8 g]) L
def f2 (C : List Nat) (u : Nat) : Prop := u ∈ C ∨ u = 0 ∨ u = l1
open PEqualNP.CircuitLowerBounds in
def S5 : B3 → B3
 | (GateOp.not, xs) => (GateOp.not, [xs.headD 0])
 | g => g
def r8 (C : List Nat) (u : Nat) : Bool := decide (u ∈ C) || u == 0 || u == l1
def O2 (T u : Nat) (R : List B3) : Bool := (R.isEmpty && u == T) || R.any (fun g' => decide (u ∈ g'.2))
def n6 (T : Nat) : List Nat → List B3 → List B3
  | _, [] => []
  | C, g :: L =>
    if r8 C (G8 g) then n6 T C L
    else if O2 T (G8 g) (n6 T (C ++ [G8 g]) L) then S5 g :: n6 T (C ++ [G8 g]) L
    else n6 T (C ++ [G8 g]) L
theorem B9 (T : Nat) (C : List Nat) (g : B3) (L : List B3) : n6 T C (g :: L) =
  if r8 C (G8 g) then n6 T C L
  else if O2 T (G8 g) (n6 T (C ++ [G8 g]) L) then S5 g :: n6 T (C ++ [G8 g]) L
  else n6 T (C ++ [G8 g]) L := rfl
theorem m0 (C : List Nat) (u : Nat) : r8 C u = true ↔ f2 C u := by
 simp [r8, f2, or_assoc]
theorem z3 (T u : Nat) (R : List B3) : O2 T u R = true ↔ (R = [] ∧ u = T) ∨ ∃ g' ∈ R, u ∈ g'.2 := by
 simp [O2, List.any_eq_true]
open PEqualNP.CircuitLowerBounds in
theorem C6 (g : B3) : G8 (S5 g) = G8 g := by
 obtain ⟨o, l⟩ := g
 cases o <;> rfl
theorem m7 (T : Nat) : ∀ (L : List B3) (C : List Nat), (n6 T C L).length ≤ L.length
  | [], _ => by simp [n6]
  | g :: L, C => by
      rw [B9]
      have h1 := m7 T L C
      have h2 := m7 T L (C ++ [G8 g])
      split
      · simp; omega
      · split
        · simp; omega
        · simp; omega
theorem Z8 (T : Nat) : ∀ (L : List B3) (C : List Nat), n6 T C L ≠ [] →
    (P2 (n6 T C L)).getLast? = some T
  | [], _, h => absurd rfl h
  | g :: L, C, h => by
      rw [B9] at h ⊢
      split
      · rw [if_pos (by assumption)] at h; exact Z8 T L C h
      · rw [if_neg (by assumption)] at h
        split
        · rename_i hk
          rw [z3] at hk
          cases R7 : n6 T (C ++ [G8 g]) L with
          | nil =>
            rw [R7] at hk
            rcases hk with ⟨_, hu⟩ | ⟨g', hg', _⟩
            · simp [P2, C6, hu]
            · simp at hg'
          | cons c70 R =>
            have := Z8 T L (C ++ [G8 g]) (by rw [R7]; simp)
            rw [R7] at this
            simpa [P2, List.getLast?_cons_cons] using this
        · rw [if_neg (by assumption)] at h; exact Z8 T L _ h
theorem L68 {C : List Nat} {x : Nat} (u : Nat) (h : f2 C x) : f2 (C ++ [u]) x := by
 rcases h with h | h | h
 ·exact Or.inl (List.mem_append_left _ h)
 ·exact Or.inr (Or.inl h)
 ·exact Or.inr (Or.inr h)
theorem S7 {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) {x : Nat} (h : f2 C x) : x < 2 ^ 64 := by
 rcases h with h | rfl | rfl
 ·exact hC x h
 ·exact Nat.two_pow_pos 64
 ·exact b5
theorem q6 (T : Nat) (k7 : T ≠ 0) (b1 : T ≠ l1) : ∀ (L : List B3) (C D : List Nat), I5 D L →
    (∀ x ∈ D, f2 C x) → T ∈ D ++ P2 L → n6 T C L = [] → T ∈ C
  | [], C, D, _, hD, b6, _ => by
      simp [P2] at b6
      rcases hD T b6 with h | h | h
      · exact h
      · exact absurd h k7
      · exact absurd h b1
  | g :: L, C, D, ⟨_, hw⟩, hD, b6, h => by
      have t91 : T ∈ (D ++ [G8 g]) ++ P2 L := by simpa [P2] using b6
      rw [B9] at h
      split at h
      · rename_i hd
        rw [m0] at hd
        apply q6 T k7 b1 L C _ hw _ t91 h
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hD x hx
        · rw [List.mem_singleton] at hx; subst hx; exact hd
      · split at h
        · cases h
        · rename_i hk
          have hC := q6 T k7 b1 L (C ++ [G8 g]) _ hw (fun x hx => by
            rcases List.mem_append.mp hx with hx | hx
            · exact L68 _ (hD x hx)
            · rw [List.mem_singleton] at hx; subst hx; exact Or.inl (List.mem_append_right _ (by simp))) t91 h
          rcases List.mem_append.mp hC with hC | hC
          · exact hC
          · rw [List.mem_singleton] at hC
            exact absurd ((z3 _ _ _).mpr (Or.inl ⟨h, hC.symm⟩)) hk
theorem r9 (y : Nat) (hy : y < 2 ^ 64) (p : Nat) (hp : 64 ≤ p) : y.testBit p = false :=
 Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hp))
theorem U99 (y : Nat) (hy : y < 2 ^ 64) : l1 &&& y = y := by
 rw [Nat.and_comm]; exact Y7 y hy
theorem b15 (y : Nat) (hy : y < 2 ^ 64) : l1 ||| y = l1 := by
 apply Nat.eq_of_testBit_eq; intro p
 rw [Nat.testBit_or, P3]
 rcases Nat.lt_or_ge p 64 with h | h
 ·simp [h]
 ·simp [Nat.not_lt.mpr h, r9 y hy p h]
theorem V55 (y : Nat) (hy : y < 2 ^ 64) : (l1 ^^^ y) &&& y = 0 := by
 apply Nat.eq_of_testBit_eq; intro p
 rw [Nat.testBit_and, Nat.testBit_xor, P3, Nat.zero_testBit]
 rcases Nat.lt_or_ge p 64 with h | h
 ·cases y.testBit p <;> simp [h]
 ·simp [Nat.not_lt.mpr h, r9 y hy p h]
theorem x65 (y : Nat) (hy : y < 2 ^ 64) : (l1 ^^^ y) ||| y = l1 := by
 apply Nat.eq_of_testBit_eq; intro p
 rw [Nat.testBit_or, Nat.testBit_xor, P3]
 rcases Nat.lt_or_ge p 64 with h | h
 ·cases y.testBit p <;> simp [h]
 ·simp [Nat.not_lt.mpr h, r9 y hy p h]
theorem H50 {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) (x y : Nat) (hx : f2 C x) (hy : f2 C y)
  (hu : ¬ f2 C (x &&& y)) : x ∈ C ∧ y ∈ C ∧ x ≠ y ∧ x ≠ l1 ^^^ y := by
 have E1 := S7 hC hx
 have S3 := S7 hC hy
 refine ⟨?_, ?_, ?_, ?_⟩
 ·rcases hx with h | rfl | rfl
  ·exact h
  ·exact absurd (Or.inr (Or.inl (Nat.zero_and y))) hu
  ·exact absurd (by rw [U99 y S3]; exact hy) hu
 ·rcases hy with h | rfl | rfl
  ·exact h
  ·exact absurd (Or.inr (Or.inl (Nat.and_zero x))) hu
  ·exact absurd (by rw [Y7 x E1]; exact hx) hu
 ·rintro rfl; exact hu (by rw [Nat.and_self]; exact hx)
 ·intro e; subst e; exact hu (Or.inr (Or.inl (V55 y S3)))
theorem R23 {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) (x y : Nat) (hx : f2 C x) (hy : f2 C y)
  (hu : ¬ f2 C (x ||| y)) : x ∈ C ∧ y ∈ C ∧ x ≠ y ∧ x ≠ l1 ^^^ y := by
 have E1 := S7 hC hx
 have S3 := S7 hC hy
 refine ⟨?_, ?_, ?_, ?_⟩
 ·rcases hx with h | rfl | rfl
  ·exact h
  ·exact absurd (by rw [Nat.zero_or]; exact hy) hu
  ·exact absurd (Or.inr (Or.inr (b15 y S3))) hu
 ·rcases hy with h | rfl | rfl
  ·exact h
  ·exact absurd (by rw [Nat.or_zero]; exact hx) hu
  ·exact absurd (Or.inr (Or.inr (by rw [Nat.or_comm]; exact b15 x E1))) hu
 ·rintro rfl; exact hu (by rw [Nat.or_self]; exact hx)
 ·intro e; subst e; exact hu (Or.inr (Or.inr (x65 y S3)))
theorem H17 {C : List Nat} (x : Nat) (hx : f2 C x) (hu : ¬ f2 C (l1 ^^^ x)) : x ∈ C := by
 rcases hx with h | rfl | rfl
 ·exact h
 ·exact absurd (Or.inr (Or.inr (Nat.xor_zero l1))) hu
 ·exact absurd (Or.inr (Or.inl (Nat.xor_self l1))) hu
open PEqualNP.CircuitLowerBounds in
theorem shape {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) (g : B3) (L5 : x7 g.1) (J0 : g.2.length ≤ 2)
    (E5 : ∀ x ∈ g.2, f2 C x) (hu : ¬ f2 C (G8 g)) :
    (∃ x y, ((S5 g).1 = GateOp.and ∨ (S5 g).1 = GateOp.or) ∧ (S5 g).2 = [x, y] ∧ x ∈ C ∧ y ∈ C ∧
      x ≠ y ∧ x ≠ l1 ^^^ y) ∨ (∃ x, (S5 g).1 = GateOp.not ∧ (S5 g).2 = [x] ∧ x ∈ C) := by
  obtain ⟨o, l⟩ := g
  simp only at L5 J0 E5
  rcases L5 with rfl | rfl | rfl
  · rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
    · exact absurd (Or.inr (Or.inr rfl)) hu
    · exfalso; apply hu
      show f2 C (x &&& l1)
      rw [Y7 x (S7 hC (E5 x (by simp)))]; exact E5 x (by simp)
    · left
      have e : G8 (GateOp.and, [x, y]) = x &&& y := by
        show x &&& (y &&& l1) = x &&& y
        rw [Y7 y (S7 hC (E5 y (by simp)))]
      rw [e] at hu
      exact ⟨x, y, Or.inl rfl, rfl, H50 hC x y (E5 x (by simp)) (E5 y (by simp)) hu⟩
    · simp at J0
  · rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
    · exact absurd (Or.inr (Or.inl rfl)) hu
    · exfalso; apply hu
      show f2 C (x ||| 0)
      rw [Nat.or_zero]; exact E5 x (by simp)
    · left
      have e : G8 (GateOp.or, [x, y]) = x ||| y := by
        show x ||| (y ||| 0) = x ||| y
        rw [Nat.or_zero]
      rw [e] at hu
      exact ⟨x, y, Or.inr rfl, rfl, R23 hC x y (E5 x (by simp)) (E5 y (by simp)) hu⟩
    · simp at J0
  · right
    refine ⟨l.headD 0, rfl, rfl, H17 _ ?_ hu⟩
    cases l with
    | nil => exact Or.inr (Or.inl rfl)
    | cons x l => exact E5 x (by simp)
theorem o9 (T : Nat) : ∀ (L : List B3) (C D B : List Nat), I5 D L → (∀ x ∈ D, f2 C x) →
    (∀ g ∈ L, x7 g.1 ∧ g.2.length ≤ 2) → (∀ v ∈ C, v < 2 ^ 64) → (∀ x ∈ B, x ∈ C) →
    (∀ x ∈ C, (∃ g ∈ n6 T C L, x ∈ g.2) → x ∈ B) → n7 B (n6 T C L)
  | [], _, _, _, _, _, _, _, _, _ => trivial
  | g :: L, C, D, B, ⟨J8, hw⟩, hD, hg, hC, P7, W7 => by
      have E5 : ∀ x ∈ g.2, f2 C x := by
        intro x hx
        rcases J8 x hx with h | h | h
        · exact hD x h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have a5 : ∀ g' ∈ L, x7 g'.1 ∧ g'.2.length ≤ 2 := fun g' hg' => hg g' (by simp [hg'])
      rw [B9] at W7 ⊢
      split
      · rename_i hd
        rw [if_pos hd] at W7
        rw [m0] at hd
        apply o9 T L C _ B hw _ a5 hC P7 W7
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hD x hx
        · rw [List.mem_singleton] at hx; subst hx; exact hd
      · rename_i hd
        rw [if_neg hd] at W7
        have y6 : ¬ f2 C (G8 g) := fun h => hd ((m0 _ _).mpr h)
        have c56 : ∀ x ∈ D ++ [G8 g], f2 (C ++ [G8 g]) x := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact L68 _ (hD x hx)
          · rw [List.mem_singleton] at hx; subst hx; exact Or.inl (List.mem_append_right _ (by simp))
        have D4 : ∀ v ∈ C ++ [G8 g], v < 2 ^ 64 := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact hC v hv
          · rw [List.mem_singleton] at hv; subst hv
            exact a6 _ _ (fun x hx => S7 hC (E5 x hx))
        split
        · rename_i hk
          rw [if_pos hk] at W7
          rw [z3] at hk
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [C6]; exact fun h => y6 (Or.inl (P7 _ h))
          · rw [C6]; exact ⟨fun h => y6 (Or.inr (Or.inl h)), fun h => y6 (Or.inr (Or.inr h))⟩
          · have f4 : ∀ x ∈ (S5 g).2, x ∈ C → x ∈ B := fun x hx Z62 =>
              W7 x Z62 ⟨S5 g, List.mem_cons_self .., hx⟩
            rcases shape hC g (hg g (by simp)).1 (hg g (by simp)).2 E5 y6 with
              ⟨x, y, L5, h2, hx, hy, U4, hc⟩ | ⟨x, L5, h2, hx⟩
            · exact Or.inl ⟨x, y, L5, h2, f4 x (by simp [h2]) hx, f4 y (by simp [h2]) hy, U4, hc⟩
            · exact Or.inr ⟨x, L5, h2, f4 x (by simp [h2]) hx⟩
          · rw [C6]
            rcases hk with ⟨h, _⟩ | h
            · exact Or.inl h
            · exact Or.inr h
          · rw [C6]
            apply o9 T L (C ++ [G8 g]) _ (B ++ [G8 g]) hw c56 a5 D4
            · intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact List.mem_append_left _ (P7 x hx)
              · exact List.mem_append_right _ hx
            · intro x hx L3
              rcases List.mem_append.mp hx with hx | hx
              · obtain ⟨g', hg', K13⟩ := L3
                exact List.mem_append_left _ (W7 x hx ⟨g', List.mem_cons_of_mem _ hg', K13⟩)
              · exact List.mem_append_right _ hx
        · rename_i hk
          rw [if_neg hk] at W7
          apply o9 T L (C ++ [G8 g]) _ B hw c56 a5 D4
          · intro x hx; exact List.mem_append_left _ (P7 x hx)
          · intro x hx L3
            rcases List.mem_append.mp hx with hx | hx
            · exact W7 x hx L3
            · rw [List.mem_singleton] at hx; subst hx
              exact absurd ((z3 _ _ _).mpr (Or.inr L3)) hk
theorem normalize (T : Nat) (C8 : T ≠ 0 ∧ T ≠ 2 ^ 64 - 1) (L : List B3) (X2 : I5 A6 L)
    (hg : ∀ g ∈ L, x7 g.1 ∧ g.2.length ≤ 2) (b6 : T ∈ A6 ++ P2 L) :
    ∃ o0 : List B3, n7 A6 o0 ∧ o0.length ≤ L.length ∧
      ((o0 = [] ∧ T ∈ A6) ∨ (P2 o0).getLast? = some T) := by
  have K2 : ∀ x ∈ A6, f2 A6 x := fun x hx => Or.inl hx
  refine ⟨n6 T A6 L, o9 T L A6 A6 A6 X2 K2 hg V1 (fun x hx => hx) (fun x hx _ => hx),
    m7 T L A6, ?_⟩
  by_cases he : n6 T A6 L = []
  · exact Or.inl ⟨he, q6 T C8.1 C8.2 L A6 A6 X2 K2 b6 he⟩
  · exact Or.inr (Z8 T L A6 he)
end l0
namespace l0
open X3
def A4 (w : Nat) : Prop := w < 2 ^ 64 ∧ w ≠ 0 ∧ w ≠ W2
abbrev V8 (T : Nat) (S : List Nat) (b t : Nat) : Prop := I4 Z2 A4 T S.toFinset b t
section f15
variable {W P : Type} [DecidableEq W] (ev : W → P → Bool) (ok : W → Prop) (f3 : W)
theorem W0 (b t : Nat) : I4 ev ok f3 {f3} b t := fun _ f7 => f7.1 b t
theorem z5 {S S' : Finset W} {b t : Nat} (hs : M3 ev ok S S') (h : I4 ev ok f3 S' b t) :
  I4 ev ok f3 S b (t + 1) := fun Q f7 => f7.2.1 S S' b t hs (h Q f7)
theorem g9 {S S' : Finset W} {b t : Nat} (hs : Q1 ev ok S S') (h : I4 ev ok f3 S' b t) :
  I4 ev ok f3 S (b + 1) t := fun Q f7 => f7.2.2 S S' b t hs (h Q f7)
theorem d45 {S : Finset W} {b t : Nat} (h : I4 ev ok f3 S b t) :
  ∀ b', b ≤ b' → I4 ev ok f3 S b' t := by
 refine h (fun S b t => ∀ b', b ≤ b' → I4 ev ok f3 S b' t) ⟨?_, ?_, ?_⟩
 ·intro b t b' _
  exact W0 ev ok f3 b' t
 ·intro S S' b t hs f7 b' hb
  exact z5 ev ok f3 hs (f7 b' hb)
 ·intro S S' b t hs f7 b' hb
  obtain ⟨C9, rfl⟩ : ∃ C9, b' = C9 + 1 := ⟨b' - 1, by omega⟩
  exact g9 ev ok f3 hs (f7 C9 (by omega))
theorem C13 {S : Finset W} {b t : Nat} (h : I4 ev ok f3 S b t) :
    S = {f3} ∨ (∃ t' S', t = t' + 1 ∧ M3 ev ok S S' ∧ I4 ev ok f3 S' b t') ∨
      (∃ b' S', b = b' + 1 ∧ Q1 ev ok S S' ∧ I4 ev ok f3 S' b' t) := by
  refine (h (fun S b t => (S = {f3} ∨ (∃ t' S', t = t' + 1 ∧ M3 ev ok S S' ∧ I4 ev ok f3 S' b t') ∨
      (∃ b' S', b = b' + 1 ∧ Q1 ev ok S S' ∧ I4 ev ok f3 S' b' t)) ∧ I4 ev ok f3 S b t)
    ⟨?_, ?_, ?_⟩).1
  · intro b t
    exact ⟨Or.inl rfl, W0 ev ok f3 b t⟩
  · intro S S' b t hs f7
    exact ⟨Or.inr (Or.inl ⟨t, S', rfl, hs, f7.2⟩), z5 ev ok f3 hs f7.2⟩
  · intro S S' b t hs f7
    exact ⟨Or.inr (Or.inr ⟨b, S', rfl, hs, f7.2⟩), g9 ev ok f3 hs f7.2⟩
end f15
def p9 (T : Nat) (L : List B3) (v : Nat) : Bool := L.any (fun g => decide (v ∈ g.2)) || v == T
open PEqualNP.CircuitLowerBounds in
def M5 (g : B3) : Bool :=
 match g.1 with
 | GateOp.not => true
 | _ => false
def E4 : List B3 → Nat
 | [] => 0
 | g :: L => cond (M5 g) 1 0 + E4 L
def J7 : List B3 → Nat
 | [] => 0
 | g :: L => cond (M5 g) 0 1 + J7 L
theorem W4 : ∀ L : List B3, J7 L + E4 L = L.length
  | [] => rfl
  | g :: L => by
      have := W4 L
      simp only [J7, E4, List.length_cons]
      cases M5 g <;> simp only [cond] <;> omega
theorem N7 (T : Nat) (g : B3) (L : List B3) (v : Nat) :
  p9 T (g :: L) v = (decide (v ∈ g.2) || p9 T L v) := by
 simp only [p9, List.any_cons, Bool.or_assoc]
theorem h78 : W2 = l1 := by rw [h8]; rfl
theorem y11 (T : Nat) (L : List B3) (A : List Nat) (x y u : Nat) (o : PEqualNP.CircuitLowerBounds.GateOp)
    (hu : p9 T L u = true) :
    ((A ++ [u]).filter (p9 T L)).toFinset =
      insert u (S8 (p9 T L y) y (S8 (p9 T L x) x (A.filter (p9 T ((o, [x, y]) :: L))).toFinset)) := by
  ext v
  simp only [Finset.mem_insert, i0, List.mem_toFinset, List.mem_filter, List.mem_append,
    List.mem_singleton]
  rw [N7]
  constructor
  · rintro ⟨hv | rfl, h⟩
    · exact Or.inr ⟨⟨⟨hv, by rw [h, Bool.or_true]⟩, fun e => e ▸ h⟩, fun e => e ▸ h⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨⟨⟨hv, h1⟩, h2⟩, V4⟩)
    · exact ⟨Or.inr rfl, hu⟩
    · refine ⟨Or.inl hv, ?_⟩
      by_cases ex : v = x
      · subst ex; exact h2 rfl
      · by_cases V72 : v = y
        · subst V72; exact V4 rfl
        · have e : decide (v ∈ [x, y]) = false := by simp [ex, V72]
          rw [e, Bool.false_or] at h1
          exact h1
theorem F61 (T : Nat) (L : List B3) (A : List Nat) (x u : Nat) (o : PEqualNP.CircuitLowerBounds.GateOp)
    (hu : p9 T L u = true) :
    ((A ++ [u]).filter (p9 T L)).toFinset =
      insert u (S8 (p9 T L x) x (A.filter (p9 T ((o, [x]) :: L))).toFinset) := by
  ext v
  simp only [Finset.mem_insert, i0, List.mem_toFinset, List.mem_filter, List.mem_append,
    List.mem_singleton]
  rw [N7]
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
theorem y2 (T : Nat) (L : List B3) (A : List Nat) (o : PEqualNP.CircuitLowerBounds.GateOp) (l : List Nat)
  (x : Nat) (hx : x ∈ A) (E1 : x ∈ l) : x ∈ (A.filter (p9 T ((o, l) :: L))).toFinset := by
 rw [List.mem_toFinset, List.mem_filter, N7]
 exact ⟨hx, by simp [E1]⟩
theorem last_cons (T : Nat) (g : B3) (L : List B3) (h : (P2 (g :: L)).getLast? = some T) :
  (L = [] ∧ G8 g = T) ∨ (P2 L).getLast? = some T := by
 cases L with
 | nil => left; simpa [P2] using h
 | cons g' L => right; simpa [P2, List.getLast?_cons_cons] using h
theorem S0 (T : Nat) : ∀ (L : List B3) (A : List Nat), n7 A L → (∀ v ∈ A, v < 2 ^ 64) →
    ((L = [] ∧ T ∈ A) ∨ (P2 L).getLast? = some T) →
    I4 Z2 A4 T (A.filter (p9 T L)).toFinset (J7 L) (E4 L)
  | [], A, _, _, J0 => by
      have b6 : T ∈ A := by
        rcases J0 with ⟨_, h⟩ | h
        · exact h
        · simp [P2] at h
      have e : (A.filter (p9 T [])).toFinset = {T} := by
        ext v
        simp only [List.mem_toFinset, List.mem_filter, Finset.mem_singleton, p9, List.any_nil, Bool.false_or,
          beq_iff_eq]
        constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨b6, rfl⟩
      rw [e]
      exact W0 Z2 A4 T _ _
  | g :: L, A, ⟨M40, ⟨d4, hm⟩, N28, m28, p68⟩, K2, J0 => by
      have L43 : (L = [] ∧ G8 g = T) ∨ (P2 L).getLast? = some T := by
        rcases J0 with ⟨h, _⟩ | h
        · exact absurd h (List.cons_ne_nil _ _)
        · exact last_cons T g L h
      have hu : p9 T L (G8 g) = true := by
        rcases m28 with h | ⟨g', hg', hv⟩
        · rcases L43 with ⟨_, e⟩ | h'
          · simp [p9, e]
          · subst h; simp [P2] at h'
        · simp only [p9, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
          exact Or.inl ⟨g', hg', hv⟩
      have hlast : (L = [] ∧ T ∈ A ++ [G8 g]) ∨ (P2 L).getLast? = some T := by
        rcases L43 with ⟨h, e⟩ | h
        · exact Or.inl ⟨h, by rw [e]; simp⟩
        · exact Or.inr h
      obtain ⟨o, l⟩ := g
      have K0 : ∀ (D9 : G8 (o, l) < 2 ^ 64), A4 (G8 (o, l)) := fun D9 =>
        ⟨D9, d4, by rw [h78]; exact hm⟩
      rcases N28 with ⟨x, y, R2, W80, hx, hy, U4, _⟩ | ⟨x, R2, H24, hx⟩
      · simp only at R2 W80
        subst W80
        have D9 : G8 (o, [x, y]) < 2 ^ 64 := a6 _ _ (by
          intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl
          · exact K2 _ hx
          · exact K2 _ hy)
        have v9 : ∀ v ∈ A ++ [G8 (o, [x, y])], v < 2 ^ 64 := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact K2 v hv
          · rw [List.mem_singleton] at hv; rw [hv]; exact D9
        have b9 := S0 T L (A ++ [G8 (o, [x, y])]) p68 v9 hlast
        rw [y11 T L A x y _ o hu] at b9
        have w0 : J7 ((o, [x, y]) :: L) = J7 L + 1 := by
          rcases R2 with rfl | rfl <;> simp only [J7, M5, cond] <;> omega
        have V6 : E4 ((o, [x, y]) :: L) = E4 L := by
          rcases R2 with rfl | rfl <;> simp only [E4, M5, cond] <;> omega
        rw [w0, V6]
        have G9 : G8 (o, [x, y]) ∉ (A.filter (p9 T ((o, [x, y]) :: L))).toFinset := by
          rw [List.mem_toFinset, List.mem_filter]
          exact fun h => M40 h.1
        rcases R2 with rfl | rfl
        · refine g9 Z2 A4 T ⟨x, y, _, false, _, _, y2 T L A _ _ x hx (by simp),
            y2 T L A _ _ y hy (by simp), U4, G9, K0 D9, ?_, rfl⟩ b9
          intro i
          show (x &&& (y &&& l1)).testBit i.val = (x.testBit i.val && y.testBit i.val)
          rw [Nat.testBit_and, Nat.testBit_and, P3, decide_eq_true i.isLt, Bool.and_true]
        · refine g9 Z2 A4 T ⟨x, y, _, true, _, _, y2 T L A _ _ x hx (by simp),
            y2 T L A _ _ y hy (by simp), U4, G9, K0 D9, ?_, rfl⟩ b9
          intro i
          show (x ||| (y ||| 0)).testBit i.val = (x.testBit i.val || y.testBit i.val)
          rw [Nat.or_zero, Nat.testBit_or]
      · simp only at R2 H24
        subst H24
        subst R2
        have D9 : G8 (PEqualNP.CircuitLowerBounds.GateOp.not, [x]) < 2 ^ 64 := r68 x (K2 x hx)
        have v9 : ∀ v ∈ A ++ [G8 (PEqualNP.CircuitLowerBounds.GateOp.not, [x])], v < 2 ^ 64 := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact K2 v hv
          · rw [List.mem_singleton] at hv; rw [hv]; exact D9
        have b9 := S0 T L _ p68 v9 hlast
        rw [F61 T L A x _ _ hu] at b9
        have w0 : J7 ((PEqualNP.CircuitLowerBounds.GateOp.not, [x]) :: L) = J7 L := by
          simp only [J7, M5, cond]; omega
        have V6 : E4 ((PEqualNP.CircuitLowerBounds.GateOp.not, [x]) :: L) = E4 L + 1 := by
          simp only [E4, M5, cond]; omega
        rw [w0, V6]
        have G9 : G8 (PEqualNP.CircuitLowerBounds.GateOp.not, [x]) ∉
            (A.filter (p9 T ((PEqualNP.CircuitLowerBounds.GateOp.not, [x]) :: L))).toFinset := by
          rw [List.mem_toFinset, List.mem_filter]
          exact fun h => M40 h.1
        refine z5 Z2 A4 T ⟨x, _, _, y2 T L A _ _ x hx (by simp), G9, K0 D9, ?_, rfl⟩ b9
        intro i
        show (l1 ^^^ x).testBit i.val = !x.testBit i.val
        rw [Nat.testBit_xor, P3, decide_eq_true i.isLt]
        cases x.testBit i.val <;> rfl
end l0
namespace l0
open X3
def y8 (S : List Nat) (g : Nat) : Bool := S.any (fun v => v == g) || g == 0 || g == W2
def x5 (k : Bool) (w : Nat) (S : List Nat) : List Nat := cond k S (S.filter (fun v => v != w))
def M1 (c : Bool) (a d : Nat) : Nat := cond c (a ||| d) (a &&& d)
def j6 (S : List Nat) (a : Nat) : List (List Nat) :=
 cond (y8 S (a ^^^ W2)) [] [x5 false a S ++ [a ^^^ W2], S ++ [a ^^^ W2]]
def E9 (S : List Nat) : List (List Nat) := S.flatMap (j6 S)
def pairs : List Nat → List (Nat × Nat)
 | [] => []
 | a :: l => l.map (fun d => (a, d)) ++ pairs l
def m4 (S : List Nat) (a d g : Nat) : List (List Nat) :=
 [false, true].flatMap (fun H8 => [false, true].map (fun B6 => x5 H8 d (x5 B6 a S) ++ [g]))
def G6 (S : List Nat) (a d : Nat) (c : Bool) : List (List Nat) :=
 cond (y8 S (M1 c a d)) [] (m4 S a d (M1 c a d))
def J3 (S : List Nat) : List (List Nat) :=
 (pairs S).flatMap (fun p => G6 S p.1 p.2 false ++ G6 S p.1 p.2 true)
def A3 (S : List Nat) (b t : Nat) : List (List Nat × Nat × Nat) :=
  (match t with
    | 0 => []
    | t' + 1 => (E9 S).map (fun c => (c, b, t'))) ++
  (match b with
    | 0 => []
    | b' + 1 => (J3 S).map (fun c => (c, b', t)))
theorem E44 {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : ∀ i : Fin 64, x.testBit i.val = y.testBit i.val) :
  x = y := L8 x y hx hy (fun p hp => h ⟨p, hp⟩)
theorem e11 : W2 < 2 ^ 64 := by rw [h78]; exact b5
theorem V89 {S : List Nat} {g : Nat} (hg : g ∉ S) (d4 : g ≠ 0) (hm : g ≠ W2) : y8 S g = false := by
 cases hb : y8 S g
 ·rfl
 ·exfalso
  simp only [y8, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hb
  rcases hb with (⟨v, hv, rfl⟩ | h) | h
  ·exact hg hv
  ·exact d4 h
  ·exact hm h
theorem d9 (k : Bool) (w : Nat) (S : List Nat) : (x5 k w S).toFinset = S8 k w S.toFinset := by
 cases k
 ·ext v
  simp only [x5, S8, cond, List.mem_toFinset, List.mem_filter, Finset.mem_erase, bne_iff_ne, ne_eq]
  exact and_comm
 ·rfl
theorem g8 (l : List Nat) (z : Nat) : (l ++ [z]).toFinset = insert z l.toFinset := by
 ext v
 simp [or_comm]
theorem A69 (B6 H8 : Bool) (a d : Nat) (X : Finset Nat) : S8 B6 a (S8 H8 d X) = S8 H8 d (S8 B6 a X) := by
 ext v
 simp only [i0]
 constructor <;> rintro ⟨⟨h1, h2⟩, V4⟩ <;> exact ⟨⟨h1, V4⟩, h2⟩
theorem H11 : ∀ (S : List Nat) (a d : Nat), a ∈ S → d ∈ S → a ≠ d → (a, d) ∈ pairs S ∨ (d, a) ∈ pairs S
  | [], _, _, ha, _, _ => by simp at ha
  | x :: l, a, d, ha, hd, i6 => by
      simp only [pairs, List.mem_append, List.mem_map, Prod.mk.injEq]
      rcases List.mem_cons.1 ha with rfl | ha'
      · rcases List.mem_cons.1 hd with rfl | hd'
        · exact absurd rfl i6
        · exact Or.inl (Or.inl ⟨d, hd', rfl, rfl⟩)
      · rcases List.mem_cons.1 hd with rfl | hd'
        · exact Or.inr (Or.inl ⟨a, ha', rfl, rfl⟩)
        · rcases H11 l a d ha' hd' i6 with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h)
theorem B77 (c : Bool) (a d i : Nat) : (M1 c a d).testBit i = F5 c (a.testBit i) (d.testBit i) := by
 cases c
 ·simp only [M1, F5, cond, Nat.testBit_and]
 ·simp only [M1, F5, cond, Nat.testBit_or]
theorem K42 (c : Bool) {a d : Nat} (ha : a < 2 ^ 64) (hd : d < 2 ^ 64) : M1 c a d < 2 ^ 64 := by
 cases c
 ·exact Nat.and_lt_two_pow a hd
 ·exact Nat.or_lt_two_pow ha hd
theorem d58 (c : Bool) (a d : Nat) : M1 c a d = M1 c d a := by
 cases c
 ·exact Nat.and_comm a d
 ·exact Nat.or_comm a d
theorem m74 (S : List Nat) (a d g : Nat) (B6 H8 : Bool) : x5 H8 d (x5 B6 a S) ++ [g] ∈ m4 S a d g := by
 cases B6 <;> cases H8 <;> simp [m4]
theorem p50 {S : List Nat} (N6 : ∀ w ∈ S, w < 2 ^ 64) {S' : Finset Nat}
  (h : M3 Z2 A4 S.toFinset S') : ∃ c ∈ E9 S, c.toFinset = S' := by
 obtain ⟨a, z, k, ha, f5, K0, q9, rfl⟩ := h
 have ha' := List.mem_toFinset.1 ha
 have V39 := N6 a ha'
 have z76 : z = a ^^^ W2 := by
  apply E44 K0.1 (Nat.xor_lt_two_pow V39 e11)
  intro i
  have := q9 i
  simp only [Z2] at this
  rw [this, Nat.testBit_xor, d5, decide_eq_true i.isLt]
  cases a.testBit i.val <;> rfl
 subst z76
 have hb := V89 (S := S) (fun h => f5 (List.mem_toFinset.2 h)) K0.2.1 K0.2.2
 refine ⟨x5 k a S ++ [a ^^^ W2], List.mem_flatMap.2 ⟨a, ha', ?_⟩, ?_⟩
 ·unfold j6
  rw [hb]
  cases k <;> simp [x5]
 ·rw [g8, d9]
theorem I34 {S : List Nat} (N6 : ∀ w ∈ S, w < 2 ^ 64) {S' : Finset Nat}
  (h : Q1 Z2 A4 S.toFinset S') : ∃ c ∈ J3 S, c.toFinset = S' := by
 obtain ⟨a, d, g, c, B6, H8, ha, hd, i6, hg, K0, q9, rfl⟩ := h
 have ha' := List.mem_toFinset.1 ha
 have hd' := List.mem_toFinset.1 hd
 have q72 : g = M1 c a d := by
  apply E44 K0.1 (K42 c (N6 a ha') (N6 d hd'))
  intro i
  have := q9 i
  simp only [Z2] at this
  rw [this, B77]
 subst q72
 have hb := V89 (S := S) (fun h => hg (List.mem_toFinset.2 h)) K0.2.1 K0.2.2
 have hc : ∀ (x y : Nat), M1 c x y = M1 c a d → y8 S (M1 c x y) = false →
   ∀ B6 H8, x5 H8 y (x5 B6 x S) ++ [M1 c a d] ∈ G6 S x y false ++ G6 S x y true := by
  intro x y e q82 B6 H8
  cases c
  ·apply List.mem_append_left
   unfold G6
   rw [q82, ← e]
   exact m74 S x y _ B6 H8
  ·apply List.mem_append_right
   unfold G6
   rw [q82, ← e]
   exact m74 S x y _ B6 H8
 rcases H11 S a d ha' hd' i6 with hp | hp
 ·refine ⟨x5 H8 d (x5 B6 a S) ++ [M1 c a d], List.mem_flatMap.2 ⟨(a, d), hp, hc a d rfl hb B6 H8⟩, ?_⟩
  rw [g8, d9, d9]
 ·have e := d58 c d a
  refine ⟨x5 B6 a (x5 H8 d S) ++ [M1 c a d], List.mem_flatMap.2 ⟨(d, a), hp, hc d a e (by rw [e]; exact hb) H8 B6⟩, ?_⟩
  rw [g8, d9, d9, A69]
def K9 (x : Nat) : List Nat → List Nat
 | [] => [x]
 | y :: l => cond (Nat.ble x y) (x :: y :: l) (y :: K9 x l)
def p5 : List Nat → List Nat
 | [] => []
 | x :: l => K9 x (p5 l)
theorem g23 (x v : Nat) : ∀ l : List Nat, v ∈ K9 x l ↔ v = x ∨ v ∈ l
  | [] => by simp [K9]
  | y :: l => by
      unfold K9
      cases Nat.ble x y
      · simp only [cond, List.mem_cons, g23 x v l]
        tauto
      · simp only [cond, List.mem_cons]
theorem Z13 (v : Nat) : ∀ l : List Nat, v ∈ p5 l ↔ v ∈ l
  | [] => Iff.rfl
  | x :: l => by
      simp only [p5, g23, Z13 v l, List.mem_cons]
theorem Z47 (l : List Nat) : (p5 l).toFinset = l.toFinset := by
 ext v
 simp only [List.mem_toFinset, Z13]
abbrev W8 := List Nat × Nat × Nat
def nth : List W8 → Nat → Option W8
 | [], _ => none
 | e :: _, 0 => some e
 | _ :: l, n + 1 => nth l n
theorem nth_mem : ∀ (l : List W8) (n : Nat) (e : W8), nth l n = some e → e ∈ l
  | [], _, _, h => by simp [nth] at h
  | x :: l, 0, e, h => by
      simp only [nth, Option.some.injEq] at h
      subst h; exact List.mem_cons_self ..
  | x :: l, n + 1, e, h => List.mem_cons_of_mem _ (nth_mem l n e h)
def F8 (D : List W8) (i : Nat) (k : W8) : Bool :=
 match nth D i with
 | some e => decide (e = (p5 k.1, k.2.1, k.2.2))
 | none => false
def U8 : List Nat → List (List Nat)
 | [] => [[]]
 | a :: l => U8 l ++ (U8 l).map (fun s => a :: s)
theorem k1 (p : Nat → Bool) : ∀ l : List Nat, l.filter p ∈ U8 l
  | [] => by simp [U8]
  | a :: l => by
      rw [List.filter_cons]
      cases p a
      · exact List.mem_append_left _ (k1 p l)
      · exact List.mem_append_right _ (List.mem_map.2 ⟨_, k1 p l, rfl⟩)
def w3 (B : Nat) : List W8 := (U8 A6).flatMap (fun R => (List.range (B + 1)).map (fun t => (R, B - t, t)))
end l0
namespace B1
open X3 U3 l0
def I6 (k : Bool) (w : Nat) (L : List m8) : List m8 := cond k L (L.filter (fun e => !(Nat.beq e.1 w)))
theorem N9 (a w : Nat) : (!(Nat.beq a w)) = (a != w) := by
 cases h : Nat.beq a w
 ·have h' := Nat.ne_of_beq_eq_false h
  simp [h']
 ·have h' := Nat.eq_of_beq_eq_true h
  subst h'
  simp
theorem n5 (k : Bool) (w : Nat) (L : List m8) : (I6 k w L).map Prod.fst = x5 k w (L.map Prod.fst) := by
 cases k
 ·show (L.filter _).map Prod.fst = (L.map Prod.fst).filter _
  rw [List.filter_map]
  exact congrArg (List.map Prod.fst) (List.filter_congr (fun e _ => N9 e.1 w))
 ·rfl
def a7 (S : List Nat) (g : Nat) : Bool := S.any (fun v => Nat.beq v g) || Nat.beq g 0 || Nat.beq g W2
theorem F74 (a b : Nat) : Nat.beq a b = (a == b) := by
 cases h : Nat.beq a b
 ·have h' := Nat.ne_of_beq_eq_false h
  simp [h']
 ·have h' := Nat.eq_of_beq_eq_true h
  subst h'
  simp
theorem I2 (S : List Nat) (g : Nat) : a7 S g = y8 S g := by
 simp only [a7, y8, F74]
theorem M7 {k : Bool} {w : Nat} {L : List m8} {e : m8} (h : e ∈ I6 k w L) : e ∈ L := by
 cases k
 ·exact (List.mem_filter.1 h).1
 ·exact h
theorem Z4 {α β γ δ : Type} (F : α → List β) (G : β → γ) (f : α → δ) (F' : δ → List γ)
    (h : ∀ a, (F a).map G = F' (f a)) : ∀ l : List α, (l.flatMap F).map G = (l.map f).flatMap F'
  | [] => rfl
  | a :: l => by
    simp only [List.flatMap_cons, List.map_append, List.map_cons, h, Z4 F G f F' h l]
def P9 (L : List m8) (a : m8) : List (List m8) :=
 cond (a7 (L.map Prod.fst) (a.1 ^^^ W2)) [] [I6 false a.1 L ++ [Z5 a], L ++ [Z5 a]]
def V2 (L : List m8) : List (List m8) := L.flatMap (P9 L)
theorem V93 (L : List m8) (a : m8) : (P9 L a).map (List.map Prod.fst) = j6 (L.map Prod.fst) a.1 := by
 unfold P9 j6
 rw [I2]
 cases y8 (L.map Prod.fst) (a.1 ^^^ W2)
 ·simp only [Bool.cond_false, List.map_cons, List.map_nil, List.map_append, n5]
  rfl
 ·rfl
theorem T48 (L : List m8) : (V2 L).map (List.map Prod.fst) = E9 (L.map Prod.fst) :=
 Z4 _ _ _ _ (V93 L) L
def K6 : List m8 → List (m8 × m8)
 | [] => []
 | a :: l => l.map (fun d => (a, d)) ++ K6 l
theorem E93 : ∀ L : List m8, (K6 L).map (fun p => (p.1.1, p.2.1)) = pairs (L.map Prod.fst)
  | [] => rfl
  | a :: l => by
    simp only [K6, pairs, List.map_append, List.map_map, List.map_cons, E93 l]
    rfl
theorem T0 : ∀ (L : List m8) (p : m8 × m8), p ∈ K6 L → p.1 ∈ L ∧ p.2 ∈ L
  | [], _, h => by simp [K6] at h
  | a :: l, p, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
      exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hd⟩
    · have := T0 l p h
      exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩
def L9 (L : List m8) (a d g : m8) : List (List m8) :=
 [false, true].flatMap (fun H8 => [false, true].map (fun B6 => I6 H8 d.1 (I6 B6 a.1 L) ++ [g]))
def S6 (L : List m8) (a d : m8) (c : Bool) : List (List m8) :=
 cond (a7 (L.map Prod.fst) (M1 c a.1 d.1)) [] (L9 L a d (G4 c a d))
def j2 (L : List m8) : List (List m8) :=
 (K6 L).flatMap (fun p => S6 L p.1 p.2 false ++ S6 L p.1 p.2 true)
theorem U5 (c : Bool) (a d : m8) : (G4 c a d).1 = M1 c a.1 d.1 := by
 cases c <;> rfl
theorem l21 (L : List m8) (a d g : m8) : (L9 L a d g).map (List.map Prod.fst) = m4 (L.map Prod.fst) a.1 d.1 g.1 := by
 simp only [L9, m4, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.map_append,
  List.append_nil, n5]
theorem i25 (L : List m8) (a d : m8) (c : Bool) :
  (S6 L a d c).map (List.map Prod.fst) = G6 (L.map Prod.fst) a.1 d.1 c := by
 unfold S6 G6
 rw [I2]
 cases y8 (L.map Prod.fst) (M1 c a.1 d.1)
 ·simp only [Bool.cond_false]
  rw [l21, U5]
 ·rfl
theorem P76 (L : List m8) : (j2 L).map (List.map Prod.fst) = J3 (L.map Prod.fst) := by
 unfold j2 J3
 rw [← E93]
 exact Z4 (fun p : m8 × m8 => S6 L p.1 p.2 false ++ S6 L p.1 p.2 true) (List.map Prod.fst)
  (fun p : m8 × m8 => (p.1.1, p.2.1))
  (fun p : Nat × Nat => G6 (L.map Prod.fst) p.1 p.2 false ++ G6 (L.map Prod.fst) p.1 p.2 true)
  (fun p => by rw [List.map_append, i25, i25]) _
def y0 (L : List m8) (b t : Nat) : List (List m8 × Nat × Nat) :=
  (match t with
    | 0 => []
    | t' + 1 => (V2 L).map (fun c => (c, b, t'))) ++
  (match b with
    | 0 => []
    | b' + 1 => (j2 L).map (fun c => (c, b', t)))
theorem P95 (L : List m8) (b t : Nat) :
    (y0 L b t).map (fun k => (k.1.map Prod.fst, k.2)) = A3 (L.map Prod.fst) b t := by
  unfold y0 A3
  rw [List.map_append]
  congr 1
  · cases t with
    | zero => rfl
    | succ t' =>
      show List.map _ (List.map (fun c => (c, b, t')) (V2 L)) =
        List.map (fun c => (c, b, t')) (E9 (L.map Prod.fst))
      rw [← T48, List.map_map, List.map_map]
      rfl
  · cases b with
    | zero => rfl
    | succ b' =>
      show List.map _ (List.map (fun c => (c, b', t)) (j2 L)) =
        List.map (fun c => (c, b', t)) (J3 (L.map Prod.fst))
      rw [← P76, List.map_map, List.map_map]
      rfl
theorem l98 {L : List m8} (hL : ∀ e ∈ L, Good e) {c : List m8} (hc : c ∈ V2 L) :
  ∀ e ∈ c, Good e := by
 obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
 unfold P9 at hc
 rw [I2] at hc
 cases hb : y8 (L.map Prod.fst) (a.1 ^^^ W2)
 ·rw [hb] at hc
  simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hc
  intro e he
  rcases hc with rfl | rfl <;> rcases List.mem_append.1 he with he | he
  ·exact hL e (M7 he)
  ·rw [List.mem_singleton.1 he]; exact W21 (hL a ha)
  ·exact hL e he
  ·rw [List.mem_singleton.1 he]; exact W21 (hL a ha)
 ·rw [hb] at hc
  simp at hc
theorem l60 {L : List m8} (hL : ∀ e ∈ L, Good e) {a d g : m8} (hg : Good g) {c : List m8}
  (hc : c ∈ L9 L a d g) : ∀ e ∈ c, Good e := by
 obtain ⟨H8, -, hc⟩ := List.mem_flatMap.1 hc
 obtain ⟨B6, -, rfl⟩ := List.mem_map.1 hc
 intro e he
 rcases List.mem_append.1 he with he | he
 ·exact hL e (M7 (M7 he))
 ·rw [List.mem_singleton.1 he]; exact hg
theorem s74 {L : List m8} (hL : ∀ e ∈ L, Good e) {a d : m8} (ha : a ∈ L) (hd : d ∈ L) (cc : Bool)
  {c : List m8} (hc : c ∈ S6 L a d cc) : ∀ e ∈ c, Good e := by
 unfold S6 at hc
 rw [I2] at hc
 cases hb : y8 (L.map Prod.fst) (M1 cc a.1 d.1)
 ·rw [hb] at hc
  exact l60 hL (p15 cc (hL a ha) (hL d hd)) hc
 ·rw [hb] at hc
  simp at hc
theorem y17 {L : List m8} (hL : ∀ e ∈ L, Good e) {c : List m8} (hc : c ∈ j2 L) :
  ∀ e ∈ c, Good e := by
 obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
 have h2 := T0 L p hp
 rcases List.mem_append.1 hc with hc | hc
 ·exact s74 hL h2.1 h2.2 false hc
 ·exact s74 hL h2.1 h2.2 true hc
theorem x32 {L : List m8} (hL : ∀ e ∈ L, Good e) {b t : Nat} {k : List m8 × Nat × Nat}
    (hk : k ∈ y0 L b t) : ∀ e ∈ k.1, Good e := by
  unfold y0 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      exact l98 hL hc
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      exact y17 hL hc
theorem Y10 {S : List Nat} {g : Nat} (h : y8 S g = false) : g ∉ S := by
 intro hg
 have : S.any (fun v => v == g) = true := List.any_eq_true.2 ⟨g, hg, beq_self_eq_true g⟩
 simp only [y8, this, Bool.true_or] at h
 exact Bool.noConfusion h
theorem d2 : ∀ (l : List Nat) (g : Nat), l.Nodup → g ∉ l → (l ++ [g]).Nodup
  | [], g, _, _ => List.nodup_singleton g
  | x :: l, g, h, hg => by
    rw [List.cons_append]
    have h' := List.nodup_cons.1 h
    refine List.nodup_cons.2 ⟨?_, d2 l g h'.2 (fun hm => hg (List.mem_cons_of_mem _ hm))⟩
    intro hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h'.1 hx
    · exact hg (by rw [← List.mem_singleton.1 hx]; exact List.mem_cons_self ..)
theorem T9 (k : Bool) (w : Nat) (S : List Nat) : (x5 k w S).Sublist S := by
 cases k
 ·exact List.filter_sublist ..
 ·exact List.Sublist.refl _
theorem J27 {L : List m8} (hL : (L.map Prod.fst).Nodup) {b t : Nat} {k : List m8 × Nat × Nat}
    (hk : k ∈ y0 L b t) : (k.1.map Prod.fst).Nodup := by
  unfold y0 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
      unfold P9 at hc
      rw [I2] at hc
      cases hb : y8 (L.map Prod.fst) (a.1 ^^^ W2)
      · rw [hb] at hc
        simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hc
        have hg := Y10 hb
        rcases hc with rfl | rfl
        · show ((I6 false a.1 L ++ [Z5 a]).map Prod.fst).Nodup
          rw [List.map_append, n5]
          exact d2 _ _ (hL.sublist (T9 _ _ _)) (fun h => hg ((T9 _ _ _).subset h))
        · show ((L ++ [Z5 a]).map Prod.fst).Nodup
          rw [List.map_append]
          exact d2 _ _ hL hg
      · rw [hb] at hc
        simp at hc
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      obtain ⟨p, -, hc⟩ := List.mem_flatMap.1 hc
      have key : ∀ cc, c ∈ S6 L p.1 p.2 cc → (c.map Prod.fst).Nodup := by
        intro cc hc
        unfold S6 at hc
        rw [I2] at hc
        cases hb : y8 (L.map Prod.fst) (M1 cc p.1.1 p.2.1)
        · rw [hb] at hc
          have hg := Y10 hb
          obtain ⟨H8, -, hc⟩ := List.mem_flatMap.1 hc
          obtain ⟨B6, -, rfl⟩ := List.mem_map.1 hc
          rw [List.map_append, n5, n5]
          have hs := (T9 H8 p.2.1 _).trans (T9 B6 p.1.1 (L.map Prod.fst))
          refine d2 _ (G4 cc p.1 p.2).1 (hL.sublist hs) ?_
          rw [U5]
          exact fun h => hg (hs.subset h)
        · rw [hb] at hc
          simp at hc
      rcases List.mem_append.1 hc with hc | hc
      · exact key false hc
      · exact key true hc
def G0 : List m8 → Nat
 | [] => 0
 | e :: l => Nat.lor e.2.2.2.2 (G0 l)
theorem z10 (i : Nat) : ∀ (l : List m8) (u : m8), u ∈ l → u.2.2.2.2.testBit i = true → (G0 l).testBit i = true
  | [], _, hu, _ => by simp at hu
  | v :: l, u, hu, h => by
    rw [G0, s7]
    rcases List.mem_cons.1 hu with rfl | hu
    · rw [h, Bool.true_or]
    · rw [z10 i l u hu h, Bool.or_true]
theorem Q6 {T : Nat} {TD : m8} {L : List m8} (ok : Nat → Prop) (b t : Nat) (b6 : TD.1 = T) (b4 : Good TD)
  (hL : ∀ e ∈ L, Good e) (h : i7 TD (G0 L) = true) : ¬ I4 Z2 ok T (L.map Prod.fst).toFinset b t := by
 intro L3
 have d0 := (b0 Z2 (Q5 T) ok T (fun _ => rfl) L3).1
 unfold i7 at h
 rw [Bool.not_eq_true'] at h
 obtain ⟨i, h1, h2⟩ := w6 h
 obtain ⟨E3, C2⟩ := (y7 b4 i).1 h1
 rw [b6] at C2
 obtain ⟨w, hw, t6⟩ := d0 ⟨i / 64, by omega⟩ ⟨i % 64, by omega⟩ C2
 obtain ⟨e, he, rfl⟩ := M0 hw
 have V4 : e.2.2.2.2.testBit i = true := (y7 (hL e he) i).2 ⟨E3, t6⟩
 rw [z10 i L e he V4] at h2
 exact Bool.noConfusion h2
def x36 (TD : m8) (D : List W8) (L : List m8) (b t c x : Nat) : Bool :=
 match c with
 | 0 => i7 TD (G0 L)
 | 1 => X4 L b
 | 2 => y1 TD L t
 | 3 => x2 TD L t
 | 4 => o4 TD L b false x
 | 5 => o4 TD L b true x
 | _ => F8 D x (L.map Prod.fst, b, t)
def x6 (TD : m8) (D : List W8) (L : List m8) (b t H : Nat) : Bool := x36 TD D L b t (H % 8) (H / 8 % 65536)
theorem f61 {T : Nat} {TD : m8} {D : List W8} {L : List m8} {b t H : Nat} (b6 : TD.1 = T)
    (b4 : Good TD) (hL : ∀ e ∈ L, Good e) (R1 : (L.map Prod.fst).Nodup)
    (hD : ∀ e ∈ D, e = (p5 (L.map Prod.fst), b, t) → ¬ V8 T e.1 e.2.1 e.2.2)
    (h : x6 TD D L b t H = true) : ¬ V8 T (L.map Prod.fst) b t := by
  unfold x6 at h
  generalize H % 8 = c at h
  generalize H / 8 % 65536 = x at h
  match c, h with
  | 0, h => exact Q6 A4 b t b6 b4 hL h
  | 1, h => exact o1 A4 b t R1 h
  | 2, h => exact u4 A4 b t b6 b4 hL h
  | 3, h => exact q53 A4 b t b6 b4 hL h
  | 4, h => exact Z7 A4 t b6 b4 hL R1 h
  | 5, h => exact Z7 A4 t b6 b4 hL R1 h
  | n + 6, h =>
    change F8 D x (L.map Prod.fst, b, t) = true at h
    intro L3
    unfold F8 at h
    cases he : nth D x with
    | none => rw [he] at h; cases h
    | some e =>
      rw [he] at h
      have e1 := of_decide_eq_true h
      apply hD e (nth_mem D _ e he) e1
      rw [e1]
      show I4 Z2 A4 T (p5 (L.map Prod.fst)).toFinset b t
      rw [Z47]
      exact L3
def Q59 (H : Nat) : Nat := cond (Nat.blt (H % 8) 4) (H / 8) (H / 524288)
def A2 (TD : m8) (D : List W8) : List (List m8 × Nat × Nat) → Nat → Bool
 | [], _ => true
 | k :: f9, H => x6 TD D k.1 k.2.1 k.2.2 H && A2 TD D f9 (Q59 H)
theorem j7 (TD : m8) (D : List W8) : ∀ (f9 : List (List m8 × Nat × Nat)) (H : Nat), A2 TD D f9 H = true →
    ∀ k ∈ f9, ∃ H', x6 TD D k.1 k.2.1 k.2.2 H' = true
  | [], _, _, k, hk => by simp at hk
  | k0 :: f9, H, h, k, hk => by
    simp only [A2, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hk with rfl | hk
    · exact ⟨_, h.1⟩
    · exact j7 TD D f9 _ h.2 k hk
theorem F7 : ∀ S : List Nat, (S.map mkD).map Prod.fst = S
 | [] => rfl
 | a :: l => congrArg (List.cons a) (F7 l)
def l6 : List m8 → List (List m8)
 | [] => [[]]
 | a :: l => l6 l ++ (l6 l).map (fun s => a :: s)
theorem Y34 : ∀ L : List m8, (l6 L).map (List.map Prod.fst) = U8 (L.map Prod.fst)
  | [] => rfl
  | a :: l => by
    rw [List.map_cons]
    unfold l6 U8
    rw [← Y34 l, List.map_append, List.map_map, List.map_map]
    rfl
theorem Z3 : ∀ (L R : List m8), R ∈ l6 L → ∀ e ∈ R, e ∈ L
  | [], R, h, e, he => by
    simp only [l6, List.mem_singleton] at h
    subst h; simp at he
  | a :: l, R, h, e, he => by
    rcases List.mem_append.1 h with h | h
    · exact List.mem_cons_of_mem _ (Z3 l R h e he)
    · obtain ⟨P4, x3, rfl⟩ := List.mem_map.1 h
      rcases List.mem_cons.1 he with rfl | he
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (Z3 l P4 x3 e he)
def I9 : List m8 := A6.map mkD
def B8 (B : Nat) : List (List m8 × Nat × Nat) :=
 (l6 I9).flatMap (fun R => (List.range (B + 1)).map (fun t => (R, B - t, t)))
theorem k41 (B : Nat) : (B8 B).map (fun k => (k.1.map Prod.fst, k.2)) = w3 B := by
 unfold B8 w3
 rw [Z4 _ _ (List.map Prod.fst) (fun R => (List.range (B + 1)).map (fun t => (R, B - t, t)))
  (fun R => by rw [List.map_map]; rfl), Y34, I9, F7]
theorem s49 {B : Nat} {k : List m8 × Nat × Nat} (hk : k ∈ B8 B) : ∀ e ∈ k.1, Good e := by
 obtain ⟨R, R7, hk⟩ := List.mem_flatMap.1 hk
 obtain ⟨t, -, rfl⟩ := List.mem_map.1 hk
 intro e he
 obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (Z3 _ R R7 e he)
 exact n8 (V1 w hw)
theorem i4 : ∀ (L R : List m8), R ∈ l6 L → R.Sublist L
  | [], R, h => by
    simp only [l6, List.mem_singleton] at h
    subst h; exact List.Sublist.slnil
  | a :: l, R, h => by
    rcases List.mem_append.1 h with h | h
    · exact (i4 l R h).cons a
    · obtain ⟨P4, x3, rfl⟩ := List.mem_map.1 h
      exact (i4 l P4 x3).cons_cons a
theorem f30 : A6.Nodup := by decide +kernel
theorem i32 {B : Nat} {k : List m8 × Nat × Nat} (hk : k ∈ B8 B) : (k.1.map Prod.fst).Nodup := by
 obtain ⟨R, R7, hk⟩ := List.mem_flatMap.1 hk
 obtain ⟨t, -, rfl⟩ := List.mem_map.1 hk
 have := (i4 _ R R7).map Prod.fst
 rw [I9, F7] at this
 exact f30.sublist this
end B1
namespace T2
open X3 U3 l0 B1
def S2 (b7 C7 : Nat) (e : m8) : Nat := Nat.land b7 (Nat.xor e.2.2.2.2 (Nat.land e.2.2.2.2 C7))
def R4 (n b' Z86 E27 L26 : Nat) : Bool := Nat.blt (b' + 1) (n + 1 - Z86) || !(Nat.beq (Nat.land E27 L26) E27)
def X5 (L : List m8) (n b' i3 sd : Nat) (a d g : m8) : List (List m8 × Bool) :=
  [false, true].flatMap (fun H8 => [false, true].map (fun B6 =>
    (I6 H8 d.1 (I6 B6 a.1 L) ++ [g],
      R4 n b' (p6 (!B6) + p6 (!H8)) (Nat.lor (cond B6 0 i3) (cond H8 0 sd)) g.2.2.2.2)))
def g5 (L : List m8) (n b' i3 sd : Nat) (a d : m8) (c : Bool) : List (List m8 × Bool) :=
 cond (a7 (L.map Prod.fst) (M1 c a.1 d.1)) [] (X5 L n b' i3 sd a d (G4 c a d))
def R8 (L : List m8) (n b' i3 sd : Nat) (a d : m8) : List (List m8 × Bool) :=
 g5 L n b' i3 sd a d false ++ g5 L n b' i3 sd a d true
def Y3 (L : List m8) (n b' b7 C7 : Nat) : List (List m8 × Bool) :=
 (K6 L).flatMap (fun p => R8 L n b' (S2 b7 C7 p.1) (S2 b7 C7 p.2) p.1 p.2)
def w9 (t' x4 z6 : Nat) (z : m8) : Bool :=
 Nat.beq t' 0 && !(Nat.beq (Nat.land x4 (Nat.lor z6 (Nat.land z.2.1 z.2.2.2.2))) x4)
def u5 (L : List m8) (n b t' x4 z6 : Nat) (a : m8) : List (List m8 × Bool) :=
  cond (a7 (L.map Prod.fst) (a.1 ^^^ W2)) []
    [(I6 false a.1 L ++ [Z5 a], Nat.blt (b + 1) n || w9 t' x4 z6 (Z5 a)),
     (L ++ [Z5 a], Nat.blt (b + 1) (n + 1) || w9 t' x4 z6 (Z5 a))]
def N3 (L : List m8) (n b t' x4 z6 : Nat) : List (List m8 × Bool) := L.flatMap (u5 L n b t' x4 z6)
def e5 (L : List m8) (n b t b7 C7 x4 z6 : Nat) : List (List m8 × Nat × Nat × Bool) :=
  (match t with
    | 0 => []
    | t' + 1 => (N3 L n b t' x4 z6).map (fun c => (c.1, b, t', c.2))) ++
  (match b with
    | 0 => []
    | b' + 1 => (Y3 L n b' b7 C7).map (fun c => (c.1, b', t, c.2)))
theorem j4 {α β γ : Type} (F : α → List β) (G : β → γ) (F' : α → List γ)
    (h : ∀ a, (F a).map G = F' a) : ∀ l : List α, (l.flatMap F).map G = l.flatMap F'
  | [] => rfl
  | a :: l => by
    simp only [List.flatMap_cons, List.map_append, h, j4 F G F' h l]
theorem J51 (L : List m8) (n b' i3 sd : Nat) (a d g : m8) :
  (X5 L n b' i3 sd a d g).map Prod.fst = L9 L a d g := rfl
theorem n72 (L : List m8) (n b' i3 sd : Nat) (a d : m8) (c : Bool) :
  (g5 L n b' i3 sd a d c).map Prod.fst = S6 L a d c := by
 unfold g5 S6
 cases a7 (L.map Prod.fst) (M1 c a.1 d.1)
 ·exact J51 L n b' i3 sd a d _
 ·rfl
theorem w60 (L : List m8) (n b' b7 C7 : Nat) : (Y3 L n b' b7 C7).map Prod.fst = j2 L := by
 unfold Y3 j2
 exact j4 _ _ _ (fun p => by rw [R8, List.map_append, n72, n72]) _
theorem C64 (L : List m8) (n b t' x4 z6 : Nat) (a : m8) :
  (u5 L n b t' x4 z6 a).map Prod.fst = P9 L a := by
 unfold u5 P9
 cases a7 (L.map Prod.fst) (a.1 ^^^ W2) <;> rfl
theorem h45 (L : List m8) (n b t' x4 z6 : Nat) : (N3 L n b t' x4 z6).map Prod.fst = V2 L :=
 j4 _ _ _ (C64 L n b t' x4 z6) L
theorem E77 (L : List m8) (n b t b7 C7 x4 z6 : Nat) :
    (e5 L n b t b7 C7 x4 z6).map (fun k => (k.1, k.2.1, k.2.2.1)) = y0 L b t := by
  unfold e5 y0
  rw [List.map_append]
  congr 1
  · cases t with
    | zero => rfl
    | succ t' =>
      show List.map _ (List.map (fun c => (c.1, b, t', c.2)) (N3 L n b t' x4 z6)) =
        List.map (fun c => (c, b, t')) (V2 L)
      rw [← h45 L n b t' x4 z6, List.map_map, List.map_map]
      rfl
  · cases b with
    | zero => rfl
    | succ b' =>
      show List.map _ (List.map (fun c => (c.1, b', t, c.2)) (Y3 L n b' b7 C7)) =
        List.map (fun c => (c, b', t)) (j2 L)
      rw [← w60 L n b' b7 C7, List.map_map, List.map_map]
      rfl
theorem F53 (w : Nat) : ∀ L : List m8, (L.map Prod.fst).Nodup →
    L.length ≤ (L.filter (fun e => !(Nat.beq e.1 w))).length + 1
  | [], _ => by simp
  | e :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    have R6 := F53 w l h.2
    rw [List.filter_cons]
    by_cases hw : e.1 = w
    · have h9 : ∀ x ∈ l, (!(Nat.beq x.1 w)) = true := by
        intro x hx
        rw [N9]
        simp only [bne_iff_ne, ne_eq]
        intro I8
        exact h.1 (by rw [hw, ← I8]; exact List.mem_map.2 ⟨x, hx, rfl⟩)
      have hb : ¬ ((!(Nat.beq e.1 w)) = true) := by rw [N9, hw]; simp
      rw [if_neg hb, List.filter_eq_self.2 h9, List.length_cons]
    · have hb : (!(Nat.beq e.1 w)) = true := by rw [N9]; simpa using hw
      rw [if_pos hb, List.length_cons, List.length_cons]
      omega
theorem R5 (k : Bool) (w : Nat) (L : List m8) (h : (L.map Prod.fst).Nodup) :
  L.length ≤ (I6 k w L).length + p6 (!k) := by
 cases k
 ·exact F53 w L h
 ·simp [I6, p6]
theorem o79 (k : Bool) (w : Nat) (L : List m8) (h : (L.map Prod.fst).Nodup) : ((I6 k w L).map Prod.fst).Nodup := by
 rw [n5]
 exact h.sublist (T9 _ _ _)
theorem A31 {w : Nat} {L : List m8} {e : m8} (h : e ∈ I6 false w L) : e ∈ L ∧ e.1 ≠ w := by
 have h' := List.mem_filter.1 h
 refine ⟨h'.1, ?_⟩
 have h2 := h'.2
 rw [N9] at h2
 simpa using h2
theorem M93 (i : Nat) : ∀ l : List m8, (G0 l).testBit i = true → ∃ u ∈ l, u.2.2.2.2.testBit i = true
  | [], h => by simp [G0] at h
  | v :: l, h => by
    rw [G0, s7] at h
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact ⟨v, List.mem_cons_self .., h⟩
    · obtain ⟨u, hu, h2⟩ := M93 i l h
      exact ⟨u, List.mem_cons_of_mem _ hu, h2⟩
theorem C22 {TD : m8} {L o0 : List m8} {a g : m8} {i : Nat} (R1 : (L.map Prod.fst).Nodup) (ha : a ∈ L)
  (hs : (S2 TD.2.2.2.2 (acc L 0 0).2 a).testBit i = true) (hg : g.2.2.2.2.testBit i = false)
  (n0 : ∀ e ∈ o0, e = g ∨ (e ∈ L ∧ e.1 ≠ a.1)) : i7 TD (G0 o0) = true := by
 unfold S2 at hs
 rw [a9, l9, a9] at hs
 have b6 : TD.2.2.2.2.testBit i = true := by
  revert hs; cases TD.2.2.2.2.testBit i <;> simp
 have K2 : a.2.2.2.2.testBit i = true := by
  revert hs; cases a.2.2.2.2.testBit i <;> simp
 have hC : (acc L 0 0).2.testBit i = false := by
  revert hs; rw [K2]; cases (acc L 0 0).2.testBit i <;> simp
 have K7 : (G0 o0).testBit i = false := by
  cases R2 : (G0 o0).testBit i
  ·rfl
  ·obtain ⟨u, hu, k8⟩ := M93 i o0 R2
   rcases n0 u hu with rfl | ⟨f6, t6⟩
   ·rw [hg] at k8; exact absurd k8 Bool.noConfusion
   ·have y79 : u ≠ a := fun h => t6 (by rw [h])
    rw [e8 i L 0 0 u a f6 ha y79 k8 K2] at hC
    exact absurd hC Bool.noConfusion
 unfold i7
 cases hb : Nat.beq (Nat.land TD.2.2.2.2 (G0 o0)) TD.2.2.2.2
 ·rfl
 ·have he := Nat.eq_of_beq_eq_true hb
  have V4 : (Nat.land TD.2.2.2.2 (G0 o0)).testBit i = TD.2.2.2.2.testBit i := by rw [he]
  rw [a9, b6, K7] at V4
  exact absurd V4 (by decide)
theorem N72 {TD : m8} {L : List m8} {a d g : m8} {b' : Nat} (R1 : (L.map Prod.fst).Nodup)
  (ha : a ∈ L) (hd : d ∈ L) {c : List m8 × Bool}
  (hc : c ∈ X5 L L.length b' (S2 TD.2.2.2.2 (acc L 0 0).2 a) (S2 TD.2.2.2.2 (acc L 0 0).2 d) a d g)
  (hf : c.2 = true) : X4 c.1 b' = true ∨ i7 TD (G0 c.1) = true := by
 obtain ⟨H8, -, hc⟩ := List.mem_flatMap.1 hc
 obtain ⟨B6, -, rfl⟩ := List.mem_map.1 hc
 simp only [R4, Bool.or_eq_true] at hf
 rcases hf with hf | hf
 ·left
  show Nat.blt (b' + 1) (I6 H8 d.1 (I6 B6 a.1 L) ++ [g]).length = true
  rw [Nat.blt_eq] at hf ⊢
  have h1 := R5 B6 a.1 L R1
  have h2 := R5 H8 d.1 (I6 B6 a.1 L) (o79 B6 a.1 L R1)
  rw [List.length_append, List.length_singleton]
  omega
 ·right
  rw [Bool.not_eq_true'] at hf
  obtain ⟨i, h1, h2⟩ := w6 hf
  rw [s7] at h1
  rcases Bool.or_eq_true_iff.1 h1 with h1 | h1
  ·cases B6
   ·refine C22 R1 ha h1 h2 ?_
    intro e he
    rcases List.mem_append.1 he with he | he
    ·exact Or.inr (A31 (M7 he))
    ·exact Or.inl (List.mem_singleton.1 he)
   ·simp at h1
  ·cases H8
   ·refine C22 R1 hd h1 h2 ?_
    intro e he
    rcases List.mem_append.1 he with he | he
    ·have := A31 he
     exact Or.inr ⟨M7 this.1, this.2⟩
    ·exact Or.inl (List.mem_singleton.1 he)
   ·simp at h1
theorem S36 {TD : m8} {L : List m8} {b' : Nat} (R1 : (L.map Prod.fst).Nodup) {c : List m8 × Bool}
  (hc : c ∈ Y3 L L.length b' TD.2.2.2.2 (acc L 0 0).2) (hf : c.2 = true) :
  X4 c.1 b' = true ∨ i7 TD (G0 c.1) = true := by
 obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
 have h2 := T0 L p hp
 have key : ∀ cc, c ∈ g5 L L.length b' (S2 TD.2.2.2.2 (acc L 0 0).2 p.1) (S2 TD.2.2.2.2 (acc L 0 0).2 p.2)
   p.1 p.2 cc → X4 c.1 b' = true ∨ i7 TD (G0 c.1) = true := by
  intro cc hc
  unfold g5 at hc
  cases hb : a7 (L.map Prod.fst) (M1 cc p.1.1 p.2.1)
  ·rw [hb] at hc
   exact N72 R1 h2.1 h2.2 hc hf
  ·rw [hb] at hc
   simp at hc
 rcases List.mem_append.1 hc with hc | hc
 ·exact key false hc
 ·exact key true hc
theorem t85 (i : Nat) : ∀ (l : List m8) (a : Nat), (nl l a).testBit i = true →
    a.testBit i = true ∨ ∃ u ∈ l, (Nat.land u.2.1 u.2.2.2.2).testBit i = true
  | [], _, h => Or.inl h
  | v :: l, a, h => by
    rcases t85 i l _ h with h | ⟨u, hu, h⟩
    · rw [s7] at h
      rcases Bool.or_eq_true_iff.1 h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨v, List.mem_cons_self .., h⟩
    · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, h⟩
theorem I88 {TD : m8} {L o0 : List m8} {z : m8} {t' : Nat}
  (n0 : ∀ e ∈ o0, e ∈ L ∨ e = z)
  (h : w9 t' (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0) z = true) : y1 TD o0 t' = true := by
 unfold w9 at h
 rw [Bool.and_eq_true, Bool.not_eq_true'] at h
 obtain ⟨G7, h⟩ := h
 obtain ⟨i, h1, h2⟩ := w6 h
 rw [s7, Bool.or_eq_false_iff] at h2
 have K7 : (nl o0 0).testBit i = false := by
  cases R2 : (nl o0 0).testBit i
  ·rfl
  ·rcases t85 i o0 0 R2 with d4 | ⟨u, hu, k8⟩
   ·simp at d4
   ·rcases n0 u hu with f6 | rfl
    ·rw [O5 i L 0 u f6 k8] at h2
     exact absurd h2.1 Bool.noConfusion
    ·rw [k8] at h2
     exact absurd h2.2 Bool.noConfusion
 unfold y1 O6
 rw [G7, Bool.true_and]
 cases hb : Nat.beq (Nat.land (Nat.land TD.2.1 TD.2.2.2.2) (nl o0 0)) (Nat.land TD.2.1 TD.2.2.2.2)
 ·rfl
 ·have he := Nat.eq_of_beq_eq_true hb
  have V4 : (Nat.land (Nat.land TD.2.1 TD.2.2.2.2) (nl o0 0)).testBit i =
    (Nat.land TD.2.1 TD.2.2.2.2).testBit i := by rw [he]
  rw [a9 (Nat.land TD.2.1 TD.2.2.2.2), h1, K7] at V4
  exact absurd V4 (by decide)
theorem T73 {TD : m8} {L : List m8} {b t' : Nat} (R1 : (L.map Prod.fst).Nodup) {c : List m8 × Bool}
  (hc : c ∈ N3 L L.length b t' (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0)) (hf : c.2 = true) :
  X4 c.1 b = true ∨ y1 TD c.1 t' = true := by
 obtain ⟨a, -, hc⟩ := List.mem_flatMap.1 hc
 unfold u5 at hc
 cases hb : a7 (L.map Prod.fst) (a.1 ^^^ W2)
 ·rw [hb] at hc
  simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl
  ·change (Nat.blt (b + 1) L.length || w9 t' _ (nl L 0) (Z5 a)) = true at hf
   rw [Bool.or_eq_true] at hf
   rcases hf with hf | hf
   ·left
    show Nat.blt (b + 1) (I6 false a.1 L ++ [Z5 a]).length = true
    rw [Nat.blt_eq] at hf ⊢
    have h1 := R5 false a.1 L R1
    simp only [p6, Bool.not_false] at h1
    rw [List.length_append, List.length_singleton]
    omega
   ·right
    refine I88 ?_ hf
    intro e he
    rcases List.mem_append.1 he with he | he
    ·exact Or.inl (M7 he)
    ·exact Or.inr (List.mem_singleton.1 he)
  ·change (Nat.blt (b + 1) (L.length + 1) || w9 t' _ (nl L 0) (Z5 a)) = true at hf
   rw [Bool.or_eq_true] at hf
   rcases hf with hf | hf
   ·left
    show Nat.blt (b + 1) (L ++ [Z5 a]).length = true
    rw [List.length_append, List.length_singleton]
    exact hf
   ·right
    refine I88 ?_ hf
    intro e he
    rcases List.mem_append.1 he with he | he
    ·exact Or.inl he
    ·exact Or.inr (List.mem_singleton.1 he)
 ·rw [hb] at hc
  simp at hc
theorem N29 {TD : m8} {L : List m8} {b t : Nat} (R1 : (L.map Prod.fst).Nodup)
    {k : List m8 × Nat × Nat × Bool}
    (hk : k ∈ e5 L L.length b t TD.2.2.2.2 (acc L 0 0).2 (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0))
    (hf : k.2.2.2 = true) :
    X4 k.1 k.2.1 = true ∨ i7 TD (G0 k.1) = true ∨ y1 TD k.1 k.2.2.1 = true := by
  unfold e5 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      rcases T73 R1 hc hf with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      rcases S36 R1 hc hf with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
def Z6 {α : Type} : List α → Nat → Option α
 | [], _ => none
 | e :: _, 0 => some e
 | _ :: l, n + 1 => Z6 l n
theorem s6 {α : Type} : ∀ (l : List α) (n : Nat) (e : α), Z6 l n = some e → e ∈ l
  | [], _, _, h => by simp [Z6] at h
  | x :: l, 0, e, h => by
      simp only [Z6, Option.some.injEq] at h
      subst h; exact List.mem_cons_self ..
  | x :: l, n + 1, e, h => List.mem_cons_of_mem _ (s6 l n e h)
def y3 (t7 : List (List (List W8))) (x : Nat) : Option W8 :=
  match Z6 t7 (x / 128) with
  | some D2 =>
    match Z6 D2 (x / 8 % 16) with
    | some d6 => Z6 d6 (x % 8)
    | none => none
  | none => none
theorem J97 (t7 : List (List (List W8))) (x : Nat) (e : W8) (h : y3 t7 x = some e) :
  ∃ D2 ∈ t7, ∃ d6 ∈ D2, e ∈ d6 := by
 unfold y3 at h
 split at h
 ·rename_i D2 h2
  split at h
  ·rename_i d6 h1
   exact ⟨D2, s6 _ _ _ h2, d6, s6 _ _ _ h1, s6 _ _ _ h⟩
  ·cases h
 ·cases h
def D6 : List Nat → List Nat → Bool
 | [], [] => true
 | a :: l, b :: m => Nat.beq a b && D6 l m
 | _, _ => false
theorem A44 : ∀ (l m : List Nat), D6 l m = true → l = m
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [D6] at h
  | _ :: _, [], h => by simp [D6] at h
  | a :: l, b :: m, h => by
    simp only [D6, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, A44 l m h.2]
def o6 (e k : W8) : Bool := D6 e.1 k.1 && Nat.beq e.2.1 k.2.1 && Nat.beq e.2.2 k.2.2
theorem H67 {e k : W8} (h : o6 e k = true) : e = k := by
 obtain ⟨S, b, t⟩ := e
 obtain ⟨S', b', t'⟩ := k
 simp only [o6, Bool.and_eq_true] at h
 rw [A44 _ _ h.1.1, Nat.eq_of_beq_eq_true h.1.2, Nat.eq_of_beq_eq_true h.2]
def x9 (t7 : List (List (List W8))) (i : Nat) (k : W8) : Bool :=
 match y3 t7 i with
 | some e => o6 e (p5 k.1, k.2.1, k.2.2)
 | none => false
def u0 (TD : m8) (t7 : List (List (List W8))) (L : List m8) (b t c x : Nat) : Bool :=
 match c with
 | 0 => i7 TD (G0 L)
 | 1 => X4 L b
 | 2 => y1 TD L t
 | 3 => x2 TD L t
 | 4 => o4 TD L b false x
 | 5 => o4 TD L b true x
 | _ => x9 t7 x (L.map Prod.fst, b, t)
def y4 {α : Type} (X : List (List (List α))) : List α := (X.map List.flatten).flatten
def X9 (X : List (List (List (W8 × Nat)))) : List (List (List W8)) := X.map (List.map (List.map Prod.fst))
theorem i88 {α : Type} {X : List (List (List α))} {e : α} : e ∈ y4 X ↔ ∃ C7 ∈ X, ∃ N4 ∈ C7, e ∈ N4 := by
 unfold y4
 rw [List.mem_flatten]
 constructor
 ·rintro ⟨l, J0, he⟩
  obtain ⟨C7, v7, rfl⟩ := List.mem_map.1 J0
  obtain ⟨N4, s5, f99⟩ := List.mem_flatten.1 he
  exact ⟨C7, v7, N4, s5, f99⟩
 ·rintro ⟨C7, v7, N4, s5, he⟩
  exact ⟨C7.flatten, List.mem_map.2 ⟨C7, v7, rfl⟩, List.mem_flatten.2 ⟨N4, s5, he⟩⟩
theorem S29 {X : List (List (List (W8 × Nat)))} {e : W8} (h : ∃ D2 ∈ X9 X, ∃ d6 ∈ D2, e ∈ d6) :
  e ∈ (y4 X).map Prod.fst := by
 obtain ⟨D2, Z33, d6, s89, he⟩ := h
 obtain ⟨C7, v7, rfl⟩ := List.mem_map.1 Z33
 obtain ⟨N4, s5, rfl⟩ := List.mem_map.1 s89
 obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
 exact List.mem_map.2 ⟨p, i88.2 ⟨C7, v7, N4, s5, hp⟩, rfl⟩
theorem a35 {α : Type} (p : α → Bool) (X : List (List (List α)))
  (h : X.all (fun C7 => C7.all (fun N4 => N4.all p)) = true) : (y4 X).all p = true := by
 rw [List.all_eq_true] at h ⊢
 intro e he
 obtain ⟨C7, v7, N4, s5, he⟩ := i88.1 he
 have h2 := List.all_eq_true.1 (h C7 v7) N4 s5
 exact List.all_eq_true.1 h2 e he
def t34 (W : List (List (List Nat))) (i : Nat) : Nat :=
  match Z6 W (i / 64) with
  | some a =>
    match Z6 a (i / 8 % 8) with
    | some b => (Z6 b (i % 8)).getD 0
    | none => 0
  | none => 0
def A1 (W : List (List (List Nat))) (w : Nat) : Nat → Nat → List Nat
 | 0, _ => []
 | n + 1, v => t34 W (v % 2 ^ w) :: A1 W w n (v / 2 ^ w)
def C39 (W : List (List (List Nat))) (w : Nat) (l : List Nat) : List (W8 × Nat) :=
 l.map (fun e => ((A1 W w (e % 16) (e / 4096), e / 16 % 16, e / 256 % 16), e / 2 ^ (12 + w * (e % 16))))
theorem z51 {T : Nat} {TD : m8} {t7 : List (List (List W8))} {L : List m8} {b t c x : Nat} (b6 : TD.1 = T)
    (b4 : Good TD) (hL : ∀ e ∈ L, Good e) (R1 : (L.map Prod.fst).Nodup)
    (hD : ∀ e, (∃ D2 ∈ t7, ∃ d6 ∈ D2, e ∈ d6) → e = (p5 (L.map Prod.fst), b, t) → ¬ V8 T e.1 e.2.1 e.2.2)
    (h : u0 TD t7 L b t c x = true) : ¬ V8 T (L.map Prod.fst) b t := by
  match c, h with
  | 0, h => exact Q6 A4 b t b6 b4 hL h
  | 1, h => exact o1 A4 b t R1 h
  | 2, h => exact u4 A4 b t b6 b4 hL h
  | 3, h => exact q53 A4 b t b6 b4 hL h
  | 4, h => exact Z7 A4 t b6 b4 hL R1 h
  | 5, h => exact Z7 A4 t b6 b4 hL R1 h
  | n + 6, h =>
    change x9 t7 x (L.map Prod.fst, b, t) = true at h
    intro L3
    unfold x9 at h
    cases he : y3 t7 x with
    | none => rw [he] at h; cases h
    | some e =>
      rw [he] at h
      have e1 := H67 h
      apply hD e (J97 t7 _ e he) e1
      rw [e1]
      show I4 Z2 A4 T (p5 (L.map Prod.fst)).toFinset b t
      rw [Z47]
      exact L3
def e57 (o2 n H : Nat) : Nat :=
 cond (Nat.blt (H % 8) 4) (H / 8) (cond (Nat.blt (H % 8) 6) (H / 2 ^ (3 + n)) (H / 2 ^ (3 + o2)))
end T2
namespace x8
open X3 U3 l0 B1 T2
def v3 (W : List (List (List Nat))) (w : Nat) : Nat → Nat → List (W8 × Nat)
  | 0, _ => []
  | k + 1, v =>
    (fun e : Nat => ((A1 W w (e % 16) (e / 4096), e / 16 % 16, e / 256 % 16), e / 2 ^ (12 + w * (e % 16))))
      (v / 2 ^ 16 % 2 ^ (v % 2 ^ 16)) :: v3 W w k (v / 2 ^ (16 + v % 2 ^ 16))
def g2 (o : Option Nat) (f : Nat → Option Nat) : Option Nat :=
 match o with
 | none => none
 | some h => f h
theorem I7 {o : Option Nat} {f : Nat → Option Nat} {r : Nat} (h : g2 o f = some r) :
  ∃ x, o = some x ∧ f x = some r := by
 cases o with
 | none => cases h
 | some x => exact ⟨x, rfl, h⟩
def s8 (TD : m8) (t7 : List (List (List W8))) (o2 m : Nat) (L : List m8) (b t H : Nat) : Bool :=
 u0 TD t7 L b t (H % 8) (cond (Nat.blt (H % 8) 6) (H / 8 % 2 ^ m) (H / 8 % 2 ^ o2))
def u7 (TD : m8) (t7 : List (List (List W8))) (o2 : Nat) (S : List Nat) (g : Nat) (L : List m8) (m b t : Nat)
    (f : Bool) (H : Nat) : Option Nat :=
  cond f (some H) (cond (a7 S g) (some H) (cond (s8 TD t7 o2 m L b t H) (some (e57 o2 m H)) none))
theorem P89 {TD : m8} {t7 : List (List (List W8))} {o2 : Nat} {S : List Nat} {g : Nat} {L : List m8}
  {m b t : Nat} {f : Bool} {H r : Nat} (h : u7 TD t7 o2 S g L m b t f H = some r) :
  f = true ∨ a7 S g = true ∨ ∃ c x, u0 TD t7 L b t c x = true := by
 cases f
 ·cases hb : a7 S g
  ·cases hk : s8 TD t7 o2 m L b t H
   ·unfold u7 at h
    rw [hb, hk] at h
    cases h
   ·exact Or.inr (Or.inr ⟨_, _, hk⟩)
  ·exact Or.inr (Or.inl rfl)
 ·exact Or.inl rfl
theorem f18 {f b : Bool} {P : Prop} (hb : b = false) (e : f = true ∨ b = true ∨ P) : f = true ∨ P := by
 rcases e with e | e | e
 ·exact Or.inl e
 ·rw [hb] at e; cases e
 ·exact Or.inr e
def U7 (L : List m8) (a d g : m8) (B6 H8 : Bool) : List m8 := I6 H8 d.1 (I6 B6 a.1 L) ++ [g]
def B0 (n b' i3 sd : Nat) (g : m8) (B6 H8 : Bool) : Bool :=
 R4 n b' (p6 (!B6) + p6 (!H8)) (Nat.lor (cond B6 0 i3) (cond H8 0 sd)) g.2.2.2.2
def O3 (TD : m8) (t7 : List (List (List W8))) (o2 : Nat) (L : List m8) (n b t' x4 z6 : Nat) :
    List m8 → Nat → Option Nat
  | [], H => some H
  | a :: l, H =>
    g2 (u7 TD t7 o2 (L.map Prod.fst) (a.1 ^^^ W2) (I6 false a.1 L ++ [Z5 a]) n b t'
        (Nat.blt (b + 1) n || w9 t' x4 z6 (Z5 a)) H) fun H1 =>
    g2 (u7 TD t7 o2 (L.map Prod.fst) (a.1 ^^^ W2) (L ++ [Z5 a]) (n + 1) b t'
        (Nat.blt (b + 1) (n + 1) || w9 t' x4 z6 (Z5 a)) H1) fun H2 =>
    O3 TD t7 o2 L n b t' x4 z6 l H2
theorem M97 {TD : m8} {t7 : List (List (List W8))} {o2 : Nat} {L : List m8} {n b t' x4 z6 : Nat} :
    ∀ (l : List m8) (H r : Nat), O3 TD t7 o2 L n b t' x4 z6 l H = some r →
    ∀ a ∈ l, ∀ k ∈ u5 L n b t' x4 z6 a, k.2 = true ∨ ∃ cc x, u0 TD t7 k.1 b t' cc x = true
  | [], _, _, _, a, ha, _, _ => by simp at ha
  | a0 :: l, H, r, h, a, ha, k, hk => by
    unfold O3 at h
    obtain ⟨H1, h1, h⟩ := I7 h
    obtain ⟨H2, h2, V4⟩ := I7 h
    rcases List.mem_cons.1 ha with rfl | ha
    · unfold u5 at hk
      cases hb : a7 (L.map Prod.fst) (a.1 ^^^ W2)
      · rw [hb] at hk
        simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hk
        rcases hk with rfl | rfl
        · exact f18 hb (P89 h1)
        · exact f18 hb (P89 h2)
      · rw [hb] at hk
        simp at hk
    · exact M97 l H2 r V4 a ha k hk
theorem W43 {o : Option Nat} (h : o.isSome = true) : ∃ r, o = some r := by
 cases o with
 | none => cases h
 | some r => exact ⟨r, rfl⟩
def m9 (x k m : Nat) : Nat := Nat.lor (Nat.land x m) (Nat.shiftLeft (Nat.xor x (Nat.land x m)) k)
theorem D86 (x k m p : Nat) : (m9 x k m).testBit p = true ↔
  (x.testBit p = true ∧ m.testBit p = true) ∨ (k ≤ p ∧ x.testBit (p - k) = true ∧ m.testBit (p - k) = false) := by
 unfold m9
 rw [s7, a9, F9, l9, a9]
 cases x.testBit p <;> cases m.testBit p <;> cases x.testBit (p - k) <;> cases m.testBit (p - k) <;> simp
def Y0 (g w x : Nat) : Prop :=
 ∀ p, x.testBit p = true ↔ (p < 4096 ∧ p % (64 * g) < g ∧ w.testBit (g * (p / (64 * g)) + p % (64 * g)) = true)
theorem P8 {g h w x m : Nat} (hx : Y0 g w x) (hm : ∀ p, m.testBit p = true ↔ (p < 4096 ∧ p % (64 * g) < h))
    (q44 : h < g)
    (S81 : ∀ p, p < 4096 → p % (64 * g) < h →
      p % (64 * h) < h ∧ h * (p / (64 * h)) + p % (64 * h) = g * (p / (64 * g)) + p % (64 * g))
    (v19 : ∀ p, p < 4096 → p % (64 * h) < h → ¬ p % (64 * g) < h →
      63 * h ≤ p ∧ (p - 63 * h) % (64 * g) < g ∧ h ≤ (p - 63 * h) % (64 * g) ∧
      g * ((p - 63 * h) / (64 * g)) + (p - 63 * h) % (64 * g) = h * (p / (64 * h)) + p % (64 * h))
    (B53 : ∀ p, 63 * h ≤ p → p - 63 * h < 4096 → (p - 63 * h) % (64 * g) < g → ¬ (p - 63 * h) % (64 * g) < h →
      p < 4096 ∧ p % (64 * h) < h ∧
      g * ((p - 63 * h) / (64 * g)) + (p - 63 * h) % (64 * g) = h * (p / (64 * h)) + p % (64 * h)) :
    Y0 h w (m9 x (63 * h) m) := by
  intro p
  have t41 : m.testBit (p - 63 * h) = false ↔ ¬ (p - 63 * h < 4096 ∧ (p - 63 * h) % (64 * g) < h) := by
    rw [← hm]; simp
  rw [D86, hx p, hx (p - 63 * h), hm p, t41]
  constructor
  · rintro (⟨⟨h1, -, V4⟩, -, h5⟩ | ⟨d4, ⟨h1, h2, V4⟩, s0⟩)
    · obtain ⟨e1, e2⟩ := S81 p h1 h5
      exact ⟨h1, e1, by rw [e2]; exact V4⟩
    · have i8 : ¬ (p - 63 * h) % (64 * g) < h := fun C4 => s0 ⟨h1, C4⟩
      obtain ⟨e1, e2, r6⟩ := B53 p d4 h1 h2 i8
      exact ⟨e1, e2, by rw [← r6]; exact V4⟩
  · rintro ⟨h1, h2, V4⟩
    by_cases c : p % (64 * g) < h
    · obtain ⟨-, e2⟩ := S81 p h1 c
      exact Or.inl ⟨⟨h1, by omega, by rw [← e2]; exact V4⟩, h1, c⟩
    · obtain ⟨e1, e2, r6, j9⟩ := v19 p h1 h2 c
      exact Or.inr ⟨e1, ⟨by omega, e2, by rw [j9]; exact V4⟩, fun C4 => absurd C4.2 (by omega)⟩
def Q3 (G h : Nat) : Nat → Nat
 | 0 => 0
 | n + 1 => Nat.lor (2 ^ h - 1) (Nat.shiftLeft (Q3 G h n) G)
theorem a8 (G h : Nat) (C4 : h ≤ G) : ∀ n p, (Q3 G h n).testBit p = true ↔ (p < G * n ∧ p % G < h)
  | 0, p => by simp [Q3]
  | n + 1, p => by
    rw [Q3, s7, F9, Nat.testBit_two_pow_sub_one, Nat.mul_succ]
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
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, a8 G h C4 n (p - G)]
      constructor
      · rintro (h1 | ⟨-, h2, V4⟩)
        · omega
        · exact ⟨by omega, V4⟩
      · rintro ⟨h1, h2⟩; exact Or.inr ⟨by omega, by omega, h2⟩
theorem x79 : ∀ p, (Q3 4096 32 1).testBit p = true ↔ (p < 4096 ∧ p % (64 * 64) < 32) :=
 a8 4096 32 (by decide) 1
theorem L84 : ∀ p, (Q3 2048 16 2).testBit p = true ↔ (p < 4096 ∧ p % (64 * 32) < 16) :=
 a8 2048 16 (by decide) 2
theorem W77 : ∀ p, (Q3 1024 8 4).testBit p = true ↔ (p < 4096 ∧ p % (64 * 16) < 8) :=
 a8 1024 8 (by decide) 4
theorem g61 : ∀ p, (Q3 512 4 8).testBit p = true ↔ (p < 4096 ∧ p % (64 * 8) < 4) :=
 a8 512 4 (by decide) 8
theorem m27 : ∀ p, (Q3 256 2 16).testBit p = true ↔ (p < 4096 ∧ p % (64 * 4) < 2) :=
 a8 256 2 (by decide) 16
theorem L30 : ∀ p, (Q3 128 1 32).testBit p = true ↔ (p < 4096 ∧ p % (64 * 2) < 1) :=
 a8 128 1 (by decide) 32
def L7 (w : Nat) : Nat :=
 m9 (m9 (m9 (m9 (m9 (m9 w (63 * 32) (Q3 4096 32 1)) (63 * 16) (Q3 2048 16 2)) (63 * 8) (Q3 1024 8 4))
  (63 * 4) (Q3 512 4 8)) (63 * 2) (Q3 256 2 16)) (63 * 1) (Q3 128 1 32)
theorem g78 {w : Nat} (hw : w < 2 ^ 64) : L7 w = o8 w := by
 have d4 : Y0 64 w w := by
  intro p
  by_cases hp : p < 64
  ·rw [show 64 * (p / (64 * 64)) + p % (64 * 64) = p by omega]
   exact ⟨fun h => ⟨by omega, by omega, h⟩, fun h => h.2.2⟩
  ·rw [J55 hw (by omega)]
   simp only [Bool.false_eq_true, false_iff]
   rintro ⟨h1, h2, -⟩
   omega
 have h1 := P8 d4 x79 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have h2 := P8 h1 L84 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have V4 := P8 h2 W77 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have s0 := P8 V4 g61 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have h5 := P8 s0 m27 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have i8 := P8 h5 L30 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 apply Nat.eq_of_testBit_eq
 intro p
 apply Bool.eq_iff_iff.2
 unfold L7
 rw [i8 p, Q0]
 simp only [Bool.and_eq_true, decide_eq_true_eq]
 constructor
 ·rintro ⟨Y5, Q8, U6⟩
  exact ⟨⟨Y5, by omega⟩, by rw [show p / 64 = 1 * (p / (64 * 1)) + p % (64 * 1) by omega]; exact U6⟩
 ·rintro ⟨⟨Y5, Q8⟩, U6⟩
  exact ⟨Y5, by omega, by rw [show 1 * (p / (64 * 1)) + p % (64 * 1) = p / 64 by omega]; exact U6⟩
def e14 (w : Nat) : m8 := m6 w (L7 w)
theorem S45 : ∀ (S : List Nat), (∀ w ∈ S, w < 2 ^ 64) → S.map e14 = S.map mkD
  | [], _ => rfl
  | w :: S, h => by
    rw [List.map_cons, List.map_cons, S45 S (fun v hv => h v (List.mem_cons_of_mem _ hv))]
    show m6 w (L7 w) :: _ = m6 w (o8 w) :: _
    rw [g78 (h w (List.mem_cons_self ..))]
end x8
namespace x8
open X3 U3 l0 B1 T2
def Sub (x y : Nat) : Prop := ∀ i, x.testBit i = true → y.testBit i = true
section Y82
variable {T : Nat} {TD : m8} {L : List m8}
theorem p8 (b6 : TD.1 = T) (b4 : Good TD) (hL : ∀ e ∈ L, Good e) {C7 : Nat} (v7 : Sub (acc L 0 0).2 C7)
  {e : m8} (he : e ∈ L) {p : Nat} (h : (o3 TD e C7).testBit p = true) :
  p < 4096 ∧ p % 64 = 0 ∧ ∀ hp : p / 64 < 64, E0 Z2 (Q5 T) (L.map Prod.fst).toFinset e.1 ⟨p / 64, hp⟩ := by
 unfold o3 v5 at h
 simp only [a9, z4, Bool.and_eq_true, decide_eq_true_eq] at h
 obtain ⟨h1, hp1, hp2⟩ := h
 refine ⟨hp1, hp2, fun hp => ?_⟩
 obtain ⟨j, hj, k9⟩ := (f1 _ _).1 h1
 simp only [l9, a9] at k9
 have e1 : (p + j) / 64 = p / 64 := by omega
 have e2 : (p + j) % 64 = j := by omega
 have hu : TD.2.2.2.2.testBit (p + j) = true ∧ e.2.2.2.2.testBit (p + j) = true ∧
   C7.testBit (p + j) = false := by
  revert k9
  cases TD.2.2.2.2.testBit (p + j) <;> cases e.2.2.2.2.testBit (p + j) <;>
   cases C7.testBit (p + j) <;> simp
 obtain ⟨D5, q7, X8⟩ := hu
 rw [y7 b4, e1, e2, b6] at D5
 have Y9 := (y7 (hL e he) _).1 q7
 rw [e1, e2] at Y9
 refine ⟨⟨j, hj⟩, D5.2, Y9.2, fun v hv H5 => ?_⟩
 obtain ⟨e', t3, rfl⟩ := M0 hv
 show e'.1.testBit (p / 64) = e'.1.testBit j
 by_contra t6
 have V4 : e'.2.2.2.2.testBit (p + j) = true := by
  rw [y7 (hL e' t3), e1, e2]; exact ⟨D5.1, t6⟩
 have G3 : e' ≠ e := fun d4 => H5 (by rw [d4])
 have s0 := v7 _ (e8 (p + j) L 0 0 e' e t3 he G3 V4 q7)
 rw [X8] at s0
 exact Bool.noConfusion s0
theorem K46 (b6 : TD.1 = T) (b4 : Good TD) (hL : ∀ e ∈ L, Good e) {C7 : Nat} (v7 : Sub (acc L 0 0).2 C7)
    {e e' : m8} (he : e ∈ L) (t3 : e' ∈ L)
    (t6 : e.1 ≠ e'.1) (h : pr (e, o3 TD e C7) (e', o3 TD e' C7) = true) :
    U0 Z2 (Q5 T) (L.map Prod.fst).toFinset e.1 e'.1 := by
  have key : ∀ f : m8, Good f → A5 (Nat.land (o3 TD e C7) (o3 TD e' C7)) f.2.2.2.1 = true →
      ∃ x y : Fin 64, E0 Z2 (Q5 T) (L.map Prod.fst).toFinset e.1 x ∧
        E0 Z2 (Q5 T) (L.map Prod.fst).toFinset e'.1 x ∧
        E0 Z2 (Q5 T) (L.map Prod.fst).toFinset e.1 y ∧
        E0 Z2 (Q5 T) (L.map Prod.fst).toFinset e'.1 y ∧ f.1.testBit x.val ≠ f.1.testBit y.val := by
    intro f hf hv
    obtain ⟨p, k5, h1, h2, V4, s0⟩ := w5 hv
    rw [a9, Bool.and_eq_true] at h1 h2
    obtain ⟨Y5, Q8, U6⟩ := p8 b6 b4 hL v7 he h1.1
    obtain ⟨-, -, J6⟩ := p8 b6 b4 hL v7 t3 h1.2
    obtain ⟨u6, N2, O1⟩ := p8 b6 b4 hL v7 he h2.1
    obtain ⟨-, -, p3⟩ := p8 b6 b4 hL v7 t3 h2.2
    have r1 : p / 64 < 64 := by omega
    have i5 : k5 / 64 < 64 := by omega
    rw [(hf p).2.2.1] at V4
    rw [(hf k5).2.2.1] at s0
    simp only [Y5, Q8, u6, N2, decide_true, Bool.true_and] at V4 s0
    refine ⟨⟨p / 64, r1⟩, ⟨k5 / 64, i5⟩, U6 r1, J6 r1, O1 i5, p3 i5, ?_⟩
    show f.1.testBit (p / 64) ≠ f.1.testBit (k5 / 64)
    rw [V4, s0]; exact Bool.noConfusion
  unfold pr k6 at h
  dsimp only at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨x, y, s1, s2, j8, M6, hd⟩ := key e (hL e he) h
    exact ⟨t6, x, y, s1, s2, j8, M6, Or.inl hd⟩
  · obtain ⟨x, y, s1, s2, j8, M6, hd⟩ := key e' (hL e' t3) h
    exact ⟨t6, x, y, s1, s2, j8, M6, Or.inr hd⟩
theorem O76 (b6 : TD.1 = T) (b4 : Good TD) (hL : ∀ e ∈ L, Good e) {C7 : Nat} (v7 : Sub (acc L 0 0).2 C7)
  {e : m8} (he : e ∈ L)
  (h : q5 TD (e, o3 TD e C7) = true) : w8 Z2 (Q5 T) (L.map Prod.fst).toFinset e.1 := by
 unfold q5 at h
 dsimp only at h
 rw [Bool.or_eq_true] at h
 rcases h with h | h
 ·obtain ⟨p, k5, h1, h2, V4, s0⟩ := w5 h
  rw [a9, Bool.and_eq_true] at h1 h2
  obtain ⟨Y5, Q8, U6⟩ := p8 b6 b4 hL v7 he h1.1
  obtain ⟨u6, N2, O1⟩ := p8 b6 b4 hL v7 he h2.1
  have r1 : p / 64 < 64 := by omega
  have i5 : k5 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [(b4 p).2.2.1] at t1
  rw [(b4 k5).2.2.1] at t2
  rw [(hL e he p).2.2.1] at V4
  rw [(hL e he k5).2.2.1] at s0
  simp only [Y5, Q8, u6, N2, decide_true, Bool.true_and, b6] at V4 s0 t1 t2
  refine ⟨⟨p / 64, r1⟩, ⟨k5 / 64, i5⟩, U6 r1, O1 i5, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (k5 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (k5 / 64)
   rw [V4, s0]; exact Bool.noConfusion
 ·obtain ⟨p, k5, h1, h2, V4, s0⟩ := w5 h
  rw [a9, Bool.and_eq_true] at h1 h2
  obtain ⟨Y5, Q8, U6⟩ := p8 b6 b4 hL v7 he h1.1
  obtain ⟨u6, N2, O1⟩ := p8 b6 b4 hL v7 he h2.1
  have r1 : p / 64 < 64 := by omega
  have i5 : k5 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [l9, (b4 p).2.2.1, z4] at t1
  rw [l9, (b4 k5).2.2.1, z4] at t2
  rw [(hL e he p).2.2.1] at V4
  rw [(hL e he k5).2.2.1] at s0
  simp only [Y5, Q8, u6, N2, decide_true, Bool.true_and, b6, Bool.xor_true, Bool.not_eq_true'] at V4 s0 t1 t2
  refine ⟨⟨p / 64, r1⟩, ⟨k5 / 64, i5⟩, U6 r1, O1 i5, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (k5 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (k5 / 64)
   rw [V4, s0]; exact Bool.noConfusion
def U2 (TD : m8) (C : List m8) (C7 len b : Nat) (β : Bool) : Bool :=
 Nat.blt (b + 2) (len + C.length + p6 β) && V7 pr (C.map (fun e => (e, o3 TD e C7))) &&
  (!β || (C.map (fun e => (e, o3 TD e C7))).all (q5 TD))
theorem h49 (ok : Nat → Prop) (t : Nat) (b6 : TD.1 = T) (b4 : Good TD) (hL : ∀ e ∈ L, Good e)
  (R1 : (L.map Prod.fst).Nodup) {C : List m8} (o5 : ∀ e ∈ C, e ∈ L) (T6 : (C.map Prod.fst).Nodup)
  {C7 len b : Nat} (v7 : Sub (acc L 0 0).2 C7) (hlen : len ≤ L.length) {β : Bool}
  (h : U2 TD C C7 len b β = true) : ¬ I4 Z2 ok T (L.map Prod.fst).toFinset b t := by
 intro L3
 have W7 := b0 Z2 (Q5 T) ok T (fun _ => rfl) L3
 unfold U2 at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨⟨D9, o7⟩, k4⟩ := h
 have d8 : ∀ i ∈ (C.map Prod.fst).toFinset, ∃ e ∈ C, e.1 = i := by
  intro i hi; rw [List.mem_toFinset, List.mem_map] at hi; exact hi
 have Y8 : U9 Z2 (Q5 T) (L.map Prod.fst).toFinset (C.map Prod.fst).toFinset β := by
  refine ⟨fun w hw => ?_, ?_, ?_⟩
  ·obtain ⟨e, he, rfl⟩ := d8 w hw
   exact List.mem_toFinset.2 (List.mem_map_of_mem (o5 e he))
  ·intro i hi j hj hij
   obtain ⟨K5, Y2, rfl⟩ := d8 i hi
   obtain ⟨W3, R3, rfl⟩ := d8 j hj
   have t6 : (K5, o3 TD K5 C7) ≠ (W3, o3 TD W3 C7) :=
    fun d4 => hij (by rw [(Prod.mk.inj d4).1])
   rcases q0 pr _ o7 _ (List.mem_map_of_mem (f := fun e => (e, o3 TD e C7)) Y2)
    _ (List.mem_map_of_mem (f := fun e => (e, o3 TD e C7)) R3) t6 with h1 | h1
   ·exact K46 b6 b4 hL v7 (o5 _ Y2) (o5 _ R3) hij h1
   ·exact f84 Z2 (Q5 T) (K46 b6 b4 hL v7 (o5 _ R3) (o5 _ Y2) (Ne.symm hij) h1)
  ·intro hb i hi
   obtain ⟨K5, Y2, rfl⟩ := d8 i hi
   rw [hb] at k4
   simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at k4
   exact O76 b6 b4 hL v7 (o5 _ Y2)
    (k4 _ (List.mem_map_of_mem (f := fun e => (e, o3 TD e C7)) Y2))
 have h1 := W7.2 _ β Y8
 rw [List.toFinset_card_of_nodup R1, List.toFinset_card_of_nodup T6] at h1
 simp only [List.length_map] at h1
 have h2 : b + 2 < len + C.length + p6 β := by rw [← Nat.blt_eq]; exact D9
 omega
end Y82
theorem v99 (i : Nat) {l₁ l₂ : List m8} (hs : l₁.Sublist l₂) : ∀ (N4 C7 j5 m5 : Nat),
    (N4.testBit i = true → j5.testBit i = true) → (C7.testBit i = true → m5.testBit i = true) →
    ((acc l₁ N4 C7).1.testBit i = true → (acc l₂ j5 m5).1.testBit i = true) ∧
    ((acc l₁ N4 C7).2.testBit i = true → (acc l₂ j5 m5).2.testBit i = true) := by
  induction hs with
  | slnil => intro N4 C7 j5 m5 h1 h2; exact ⟨h1, h2⟩
  | cons a _ R6 =>
    intro N4 C7 j5 m5 h1 h2
    simp only [acc]
    apply R6
    · intro h; rw [s7, h1 h]; rfl
    · intro h; rw [s7, h2 h]; rfl
  | cons_cons a _ R6 =>
    intro N4 C7 j5 m5 h1 h2
    simp only [acc]
    apply R6
    · intro h
      rw [s7] at h ⊢
      rcases Bool.or_eq_true_iff.1 h with h | h
      · rw [h1 h]; rfl
      · rw [h, Bool.or_true]
    · intro h
      rw [s7, a9] at h ⊢
      rcases Bool.or_eq_true_iff.1 h with h | h
      · rw [h2 h]; rfl
      · rw [Bool.and_eq_true] at h
        rw [h1 h.1, h.2]; simp
theorem O84 (g : m8) : ∀ (l : List m8) (N4 C7 : Nat), acc (l ++ [g]) N4 C7 =
    (Nat.lor (acc l N4 C7).1 g.2.2.2.2, Nat.lor (acc l N4 C7).2 (Nat.land (acc l N4 C7).1 g.2.2.2.2))
  | [], _, _ => rfl
  | e :: l, N4, C7 => by
    rw [List.cons_append]
    simp only [acc]
    exact O84 g l _ _
theorem I51 (k : Bool) (w : Nat) (L : List m8) : (I6 k w L).Sublist L := by
 cases k
 ·exact List.filter_sublist
 ·exact List.Sublist.refl _
theorem x16 {k : Bool} {w : Nat} {L : List m8} {e : m8} (he : e ∈ L) (h : (k || !(Nat.beq e.1 w)) = true) :
  e ∈ I6 k w L := by
 cases k
 ·rw [Bool.false_or] at h
  exact List.mem_filter.2 ⟨he, h⟩
 ·exact he
theorem u74 {S : List Nat} {x : Nat} (h : a7 S x = false) : x ∉ S := by
 intro hx
 have h1 : S.any (fun v => Nat.beq v x) = true := List.any_eq_true.2 ⟨x, hx, Nat.beq_refl x⟩
 unfold a7 at h
 rw [h1] at h
 simp at h
def w4 (TD : m8) (L : List m8) (n N4 C7 b' x : Nat) (a d g : m8) (B6 H8 : Bool) : Bool :=
  (fun C : List m8 => C.all (fun e => (B6 || !(Nat.beq e.1 a.1)) && (H8 || !(Nat.beq e.1 d.1))) &&
    U2 TD C (Nat.lor C7 (Nat.land N4 g.2.2.2.2)) (n + 1 - (p6 (!B6) + p6 (!H8))) b' (Nat.beq (x % 2) 1))
  (t4 (g :: L) (x / 2))
theorem D12 {T : Nat} {TD : m8} {L : List m8} {a d g : m8} {B6 H8 : Bool} {b' t x : Nat}
  (b6 : TD.1 = T) (b4 : Good TD) (R1 : (L.map Prod.fst).Nodup) (N8 : g.1 ∉ L.map Prod.fst)
  (B5 : ∀ e ∈ U7 L a d g B6 H8, Good e) (d49 : ((U7 L a d g B6 H8).map Prod.fst).Nodup)
  (h : w4 TD L L.length (acc L 0 0).1 (acc L 0 0).2 b' x a d g B6 H8 = true) :
  ¬ I4 Z2 A4 T ((U7 L a d g B6 H8).map Prod.fst).toFinset b' t := by
 unfold w4 at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨hm, hf⟩ := h
 refine h49 A4 t b6 b4 B5 d49 (C := t4 (g :: L) (x / 2)) ?_ ?_ ?_ ?_ hf
 ·intro e he
  have t3 := (z2 (g :: L) (x / 2)).subset he
  rcases List.mem_cons.1 t3 with rfl | heL
  ·exact List.mem_append_right _ (List.mem_singleton_self _)
  ·have hc := List.all_eq_true.1 hm e he
   rw [Bool.and_eq_true] at hc
   exact List.mem_append_left _ (x16 (x16 heL hc.1) hc.2)
 ·exact (List.nodup_cons.2 ⟨N8, R1⟩).sublist ((z2 (g :: L) (x / 2)).map Prod.fst)
 ·intro i hi
  have hs : (U7 L a d g B6 H8).Sublist (L ++ [g]) :=
   ((I51 H8 d.1 _).trans (I51 B6 a.1 L)).append_right [g]
  have h2 := (v99 i hs 0 0 0 0 id id).2 hi
  rw [O84] at h2
  exact h2
 ·have h1 := R5 B6 a.1 L R1
  have h2 := R5 H8 d.1 (I6 B6 a.1 L) (o79 B6 a.1 L R1)
  show L.length + 1 - (p6 (!B6) + p6 (!H8)) ≤ (I6 H8 d.1 (I6 B6 a.1 L) ++ [g]).length
  rw [List.length_append, List.length_singleton]
  omega
def r7 (TD : m8) (t7 : List (List (List W8))) (o2 : Nat) (L : List m8) (n N4 C7 : Nat) (a d g : m8) (G : Nat)
    (B6 H8 : Bool) (m b' t : Nat) (f : Bool) (H : Nat) : Option Nat :=
  cond f (some H) (cond (a7 (L.map Prod.fst) G) (some H)
    (cond (Nat.beq (H % 8) 7)
      (cond (w4 TD L n N4 C7 b' (H / 8 % 2 ^ (n + 2)) a d g B6 H8) (some (H / 2 ^ (n + 5))) none)
      (cond (s8 TD t7 o2 m (U7 L a d g B6 H8) b' t H) (some (e57 o2 m H)) none)))
theorem w2 {TD : m8} {t7 : List (List (List W8))} {o2 : Nat} {L : List m8} {n N4 C7 : Nat} {a d g : m8}
    {G : Nat} {B6 H8 : Bool} {m b' t : Nat} {f : Bool} {H r : Nat}
    (h : r7 TD t7 o2 L n N4 C7 a d g G B6 H8 m b' t f H = some r) (hb : a7 (L.map Prod.fst) G = false) :
    f = true ∨ (∃ c x, u0 TD t7 (U7 L a d g B6 H8) b' t c x = true) ∨
      ∃ x, w4 TD L n N4 C7 b' x a d g B6 H8 = true := by
  cases f
  · cases h7 : Nat.beq (H % 8) 7
    · cases hk : s8 TD t7 o2 m (U7 L a d g B6 H8) b' t H
      · unfold r7 at h
        rw [hb, h7, hk] at h
        cases h
      · exact Or.inr (Or.inl ⟨_, _, hk⟩)
    · cases hc : w4 TD L n N4 C7 b' (H / 8 % 2 ^ (n + 2)) a d g B6 H8
      · unfold r7 at h
        rw [hb, h7, hc] at h
        cases h
      · exact Or.inr (Or.inr ⟨_, hc⟩)
  · exact Or.inl rfl
def N1 (TD : m8) (t7 : List (List (List W8))) (o2 : Nat) (L : List m8) (n N4 C7 b' t i3 sd : Nat) (a d : m8)
    (c : Bool) (H : Nat) : Option Nat :=
  g2 (r7 TD t7 o2 L n N4 C7 a d (G4 c a d) (M1 c a.1 d.1) false false (n - 1) b' t
      (B0 n b' i3 sd (G4 c a d) false false) H) fun H1 =>
  g2 (r7 TD t7 o2 L n N4 C7 a d (G4 c a d) (M1 c a.1 d.1) true false n b' t
      (B0 n b' i3 sd (G4 c a d) true false) H1) fun H2 =>
  g2 (r7 TD t7 o2 L n N4 C7 a d (G4 c a d) (M1 c a.1 d.1) false true n b' t
      (B0 n b' i3 sd (G4 c a d) false true) H2) fun b74 =>
  r7 TD t7 o2 L n N4 C7 a d (G4 c a d) (M1 c a.1 d.1) true true (n + 1) b' t
      (B0 n b' i3 sd (G4 c a d) true true) b74
def J9 (T : Nat) (TD : m8) (t7 : List (List (List W8))) (k : List m8 × Bool) (b t : Nat) : Prop :=
  k.2 = true ∨ (∃ cc x, u0 TD t7 k.1 b t cc x = true) ∨
    ((∀ e ∈ k.1, Good e) → (k.1.map Prod.fst).Nodup → ¬ I4 Z2 A4 T (k.1.map Prod.fst).toFinset b t)
theorem H4 {T : Nat} {TD : m8} {t7 : List (List (List W8))} {L : List m8} {a d g : m8} {B6 H8 : Bool}
    {b' t : Nat} {f : Bool} (b6 : TD.1 = T) (b4 : Good TD) (R1 : (L.map Prod.fst).Nodup)
    (N8 : g.1 ∉ L.map Prod.fst)
    (e : f = true ∨ (∃ c x, u0 TD t7 (U7 L a d g B6 H8) b' t c x = true) ∨
      ∃ x, w4 TD L L.length (acc L 0 0).1 (acc L 0 0).2 b' x a d g B6 H8 = true) :
    J9 T TD t7 (U7 L a d g B6 H8, f) b' t := by
  rcases e with e | e | ⟨x, e⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (fun hg m2 => D12 b6 b4 R1 N8 hg m2 e))
theorem s91 {T : Nat} {TD : m8} {t7 : List (List (List W8))} {o2 : Nat} {L : List m8} {b' t i3 sd : Nat}
  {a d : m8} {c : Bool} {H r : Nat} (b6 : TD.1 = T) (b4 : Good TD) (R1 : (L.map Prod.fst).Nodup)
  (h : N1 TD t7 o2 L L.length (acc L 0 0).1 (acc L 0 0).2 b' t i3 sd a d c H = some r) :
  ∀ k ∈ g5 L L.length b' i3 sd a d c, J9 T TD t7 k b' t := by
 intro k hk
 unfold g5 at hk
 cases hb : a7 (L.map Prod.fst) (M1 c a.1 d.1)
 ·rw [hb] at hk
  have N8 : (G4 c a d).1 ∉ L.map Prod.fst := by rw [U5]; exact u74 hb
  unfold N1 at h
  obtain ⟨H1, h1, h⟩ := I7 h
  obtain ⟨H2, h2, h⟩ := I7 h
  obtain ⟨b74, V4, s0⟩ := I7 h
  have e1 := H4 b6 b4 R1 N8 (w2 h1 hb)
  have e2 := H4 b6 b4 R1 N8 (w2 h2 hb)
  have r6 := H4 b6 b4 R1 N8 (w2 V4 hb)
  have j9 := H4 b6 b4 R1 N8 (w2 s0 hb)
  obtain ⟨H8, -, hk⟩ := List.mem_flatMap.1 hk
  obtain ⟨B6, -, rfl⟩ := List.mem_map.1 hk
  cases H8 <;> cases B6
  ·exact e1
  ·exact e2
  ·exact r6
  ·exact j9
 ·rw [hb] at hk
  simp at hk
def r3 (TD : m8) (t7 : List (List (List W8))) (o2 : Nat) (L : List m8) (n N4 C7 b' t b7 : Nat) :
    List (m8 × m8) → Nat → Option Nat
  | [], H => some H
  | p :: Y4, H =>
    g2 (N1 TD t7 o2 L n N4 C7 b' t (S2 b7 C7 p.1) (S2 b7 C7 p.2) p.1 p.2 false H) fun H1 =>
    g2 (N1 TD t7 o2 L n N4 C7 b' t (S2 b7 C7 p.1) (S2 b7 C7 p.2) p.1 p.2 true H1) fun H2 =>
    r3 TD t7 o2 L n N4 C7 b' t b7 Y4 H2
theorem p25 {T : Nat} {TD : m8} {t7 : List (List (List W8))} {o2 : Nat} {L : List m8} {b' t b7 : Nat}
    (b6 : TD.1 = T) (b4 : Good TD) (R1 : (L.map Prod.fst).Nodup) :
    ∀ (Y4 : List (m8 × m8)) (H r : Nat),
    r3 TD t7 o2 L L.length (acc L 0 0).1 (acc L 0 0).2 b' t b7 Y4 H = some r →
    ∀ p ∈ Y4, ∀ k ∈ R8 L L.length b' (S2 b7 (acc L 0 0).2 p.1) (S2 b7 (acc L 0 0).2 p.2) p.1 p.2,
      J9 T TD t7 k b' t
  | [], _, _, _, p, hp, _, _ => by simp at hp
  | p0 :: Y4, H, r, h, p, hp, k, hk => by
    unfold r3 at h
    obtain ⟨H1, h1, h⟩ := I7 h
    obtain ⟨H2, h2, V4⟩ := I7 h
    rcases List.mem_cons.1 hp with rfl | hp
    · unfold R8 at hk
      rcases List.mem_append.1 hk with hk | hk
      · exact s91 b6 b4 R1 h1 k hk
      · exact s91 b6 b4 R1 h2 k hk
    · exact p25 b6 b4 R1 Y4 H2 r V4 p hp k hk
def F3 (TD : m8) (t7 : List (List (List W8))) (o2 : Nat) (L : List m8) (n b t b7 N4 C7 x4 z6 H : Nat) :
    Option Nat :=
  g2 (match t with
      | 0 => some H
      | t' + 1 => O3 TD t7 o2 L n b t' x4 z6 L H) fun H1 =>
  match b with
  | 0 => some H1
  | b' + 1 => r3 TD t7 o2 L n N4 C7 b' t b7 (K6 L) H1
theorem Q48 {T : Nat} {TD : m8} {t7 : List (List (List W8))} {o2 : Nat} {L : List m8} {b t b7 x4 z6 H r : Nat}
    (b6 : TD.1 = T) (b4 : Good TD) (R1 : (L.map Prod.fst).Nodup)
    (h : F3 TD t7 o2 L L.length b t b7 (acc L 0 0).1 (acc L 0 0).2 x4 z6 H = some r) :
    ∀ k ∈ e5 L L.length b t b7 (acc L 0 0).2 x4 z6, J9 T TD t7 (k.1, k.2.2.2) k.2.1 k.2.2.1 := by
  intro k hk
  unfold F3 at h
  obtain ⟨H1, h1, h2⟩ := I7 h
  unfold e5 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      unfold N3 at hc
      obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
      rcases M97 L H H1 h1 a ha c hc with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      unfold Y3 at hc
      obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
      exact p25 b6 b4 R1 (K6 L) H1 r h2 p hp c hc
def d7 (T : Nat) (t7 : List (List (List W8))) (o2 : Nat) (e : W8 × Nat) : Bool :=
  e.1.1.all (fun w => Nat.ble w W2) && e.1.1.any (fun w => w != T) && W6 e.1.1 &&
    (fun L : List m8 => (F3 (mkD T) t7 o2 L L.length e.1.2.1 e.1.2.2 (mkD T).2.2.2.2 (acc L 0 0).1 (acc L 0 0).2
      (Nat.land (mkD T).2.1 (mkD T).2.2.2.2) (nl L 0) e.2).isSome) (e.1.1.map e14)
theorem E74 (T : Nat) (b6 : T < 2 ^ 64) (X : List (List (List (W8 × Nat)))) (o2 : Nat)
    (h9 : (y4 X).all (d7 T (X9 X) o2) = true) :
    ∀ e ∈ (y4 X).map Prod.fst, ¬ V8 T e.1 e.2.1 e.2.2 := by
  have b4 : Good (mkD T) := n8 b6
  suffices H : ∀ n, ∀ e ∈ (y4 X).map Prod.fst, e.2.1 + e.2.2 < n → ¬ V8 T e.1 e.2.1 e.2.2 from
    fun e he => H _ e he (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro e _ h; omega
  | succ n R6 =>
    intro e he D9 L3
    obtain ⟨⟨⟨S, b, t⟩, hs⟩, l7, rfl⟩ := List.mem_map.1 he
    have m2 := List.all_eq_true.1 h9 _ l7
    simp only [d7, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, bne_iff_ne, ne_eq] at m2
    obtain ⟨⟨⟨hb, ⟨w, hw, X84⟩⟩, R1⟩, hk⟩ := m2
    have A9 : ((S.map mkD).map Prod.fst).Nodup := by rw [F7]; exact D41 S R1
    have N6 : ∀ w ∈ S, w < 2 ^ 64 := by
      intro w hw
      have := Nat.le_of_ble_eq_true (hb w hw)
      rw [h8] at this
      exact Nat.lt_of_le_of_lt this (Nat.sub_lt (Nat.two_pow_pos 64) Nat.one_pos)
    rw [S45 S N6] at hk
    obtain ⟨C15, hk⟩ := W43 hk
    have hL : ∀ e ∈ S.map mkD, Good e := by
      intro e he
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 he
      exact n8 (N6 w hw)
    have A19 : ∀ c b' t', (c, b', t') ∈ A3 S b t → b' + t' < b + t → V8 T c b' t' → False := by
      intro c b' t' hc D30 l8
      have v7 : (c, b', t') ∈ (y0 (S.map mkD) b t).map (fun k => (k.1.map Prod.fst, k.2)) := by
        rw [P95, F7]; exact hc
      obtain ⟨⟨o0, C9, t''⟩, v8, T3⟩ := List.mem_map.1 v7
      simp only [Prod.mk.injEq] at T3
      obtain ⟨rfl, rfl, rfl⟩ := T3
      have B5 := x32 hL v8
      have f0 := J27 A9 v8
      rw [← E77 (S.map mkD) (S.map mkD).length b t (mkD T).2.2.2.2 (acc (S.map mkD) 0 0).2
        (Nat.land (mkD T).2.1 (mkD T).2.2.2.2) (nl (S.map mkD) 0)] at v8
      obtain ⟨⟨L2, y49, t2, f⟩, Y11, P58⟩ := List.mem_map.1 v8
      simp only [Prod.mk.injEq] at P58
      obtain ⟨rfl, rfl, rfl⟩ := P58
      rcases Q48 rfl b4 A9 hk _ Y11 with hf | ⟨Q73, x0, K0⟩ | hfast
      · rcases N29 (TD := mkD T) A9 Y11 hf with hc | hc | hc
        · exact o1 A4 _ _ f0 hc l8
        · exact Q6 A4 _ _ rfl b4 B5 hc l8
        · exact u4 A4 _ _ rfl b4 B5 hc l8
      · refine z51 (T := T) rfl b4 B5 f0 (fun e2 M44 O33 => R6 e2 (S29 M44) ?_) K0 l8
        rw [O33]
        simp only at D9 ⊢
        omega
      · exact hfast B5 f0 l8
    rcases C13 Z2 A4 T L3 with h1 | ⟨t', S', rfl, K8, W1⟩ | ⟨b', S', rfl, K8, W1⟩
    · have : w ∈ S.toFinset := List.mem_toFinset.2 hw
      rw [h1, Finset.mem_singleton] at this
      exact X84 this
    · obtain ⟨c, hc, D8⟩ := p50 N6 K8
      refine A19 c b t' ?_ (by omega) (by show I4 Z2 A4 T c.toFinset b t'; rw [D8]; exact W1)
      unfold A3
      exact List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩)
    · obtain ⟨c, hc, D8⟩ := I34 N6 K8
      refine A19 c b' t ?_ (by omega) (by show I4 Z2 A4 T c.toFinset b' t; rw [D8]; exact W1)
      unfold A3
      exact List.mem_append_right _ (List.mem_map.2 ⟨c, hc, rfl⟩)
theorem d24 (T B : Nat) (b6 : T < 2 ^ 64) (C8 : T ≠ 0 ∧ T ≠ 2 ^ 64 - 1) (P1 : T ∉ A6)
    (X : List (List (List (W8 × Nat)))) (t7 : List (List (List W8))) (V3 : t7 = X9 X) (o2 : Nat)
    (h9 : X.all (fun C7 => C7.all (fun N4 => N4.all (d7 T t7 o2))) = true) (D0 : Nat)
    (J4 : A2 (mkD T) ((y4 X).map Prod.fst) (B8 B) D0 = true) :
    ∀ s, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x => T.testBit (PEqualNP.MetaComplexity.tableIndex x)) s →
      B + 1 ≤ s := by
  subst V3
  have u8 := a35 _ X h9
  intro s hs
  by_contra D9
  obtain ⟨t5, o, hg, p11, n9, D30⟩ := o38 T s b6 hs
  obtain ⟨L, X2, S96, a5, w1⟩ := m41 T C8.1 t5 o hg n9
  obtain ⟨o0, m2, hle, hlast⟩ := normalize T C8 L X2 a5 w1
  rcases hlast with ⟨_, r52⟩ | hlast
  · exact P1 r52
  have L3 := S0 T o0 A6 m2 V1 (Or.inr hlast)
  have hsum := W4 o0
  have F2 := d45 Z2 A4 T L3 (B - E4 o0) (by omega)
  have l7 : ((A6.filter (p9 T o0)), B - E4 o0, E4 o0) ∈ w3 B :=
    List.mem_flatMap.2 ⟨_, k1 _ A6, List.mem_map.2 ⟨E4 o0, List.mem_range.2 (by omega), rfl⟩⟩
  rw [← k41] at l7
  obtain ⟨⟨R, b', t'⟩, hk, T3⟩ := List.mem_map.1 l7
  simp only [Prod.mk.injEq] at T3
  obtain ⟨e1, rfl, rfl⟩ := T3
  obtain ⟨H, K0⟩ := j7 _ _ _ _ J4 _ hk
  have H6 := f61 (T := T) rfl (n8 b6) (s49 hk) (i32 hk)
    (fun e he _ => E74 T b6 X o2 u8 e he) K0
  rw [e1] at H6
  exact H6 F2
end x8
namespace Y58
open X3 U3 l0 B1 T2 x8
open PEqualNP.CircuitLowerBounds in
theorem j76 (g : B3) : (S5 g).1 = g.1 := by
 obtain ⟨o, l⟩ := g
 cases o <;> rfl
theorem F46 (g : B3) : M5 (S5 g) = M5 g := by
 unfold M5
 rw [j76]
theorem Z1 (T : Nat) : ∀ (L : List B3) (C : List Nat), E4 (n6 T C L) ≤ E4 L
  | [], _ => Nat.le_refl _
  | g :: L, C => by
      rw [B9]
      have h1 := Z1 T L C
      have h2 := Z1 T L (C ++ [G8 g])
      split
      · show _ ≤ cond (M5 g) 1 0 + E4 L
        cases M5 g <;> simp only [cond] <;> omega
      · split
        · show cond (M5 (S5 g)) 1 0 + E4 _ ≤ cond (M5 g) 1 0 + E4 L
          rw [F46]
          omega
        · show _ ≤ cond (M5 g) 1 0 + E4 L
          cases M5 g <;> simp only [cond] <;> omega
open PEqualNP.CircuitLowerBounds in
theorem C58 : ∀ (t5 : List Gate) (w : List Nat) (o : Nat),
    E4 (H7 w t5) = PEqualNP.NotBracket.notCount ⟨t5, o⟩
  | [], _, _ => rfl
  | g :: t5, w, o => by
      have R6 := C58 t5 (O4 w g) o
      simp only [PEqualNP.NotBracket.notCount, List.filter_cons] at R6 ⊢
      show cond (M5 (g.op, g.inputs.map fun i => w.getD i 0)) 1 0 + E4 (H7 (O4 w g) t5) = _
      rw [R6]
      obtain ⟨op, K9⟩ := g
      cases op <;> simp [M5] <;> omega
open PEqualNP.CircuitLowerBounds in
theorem i60 (T : Nat) (b6 : T < 2 ^ 64) (C : Circuit) (Z9 : PEqualNP.MetaComplexity.FanInTwo C)
    (q9 : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = T.testBit (PEqualNP.MetaComplexity.tableIndex x)) :
    (∀ g ∈ C.gates, x7 g.op ∧ g.inputs.length ≤ 2) ∧ (F0 C.gates).getD C.output 0 = T ∧
      ∀ v ∈ F0 C.gates, v < 2 ^ 64 := by
  have L5 : ∀ g ∈ C.gates, x7 g.op := by
    intro g hg
    have := (Z9 g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact this
  have D9 := (z9 0 (by decide) C.gates A6 _ L5 rfl V1).2
  refine ⟨fun g hg => ⟨L5 g hg, (Z9 g hg).2⟩, ?_, D9⟩
  apply L8 _ _ (B2 _ D9 _) b6
  intro p hp
  have hw := (z9 p hp C.gates A6 (L0 p) L5 (D79 p hp) V1).1
  have he : C.eval (L0 p) = T.testBit (PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => p.testBit i)) :=
    q9 (fun i : Fin 6 => p.testBit i)
  rw [Y72 p hp] at he
  rw [← he, K4]
  show _ = (C.wires (L0 p)).getD C.output false
  unfold Circuit.wires
  rw [← hw]
open PEqualNP.CircuitLowerBounds in
theorem X23 (T B M2 : Nat) (b6 : T < 2 ^ 64) (C8 : T ≠ 0 ∧ T ≠ 2 ^ 64 - 1) (P1 : T ∉ A6)
  (X : List (List (List (W8 × Nat)))) (t7 : List (List (List W8))) (V3 : t7 = X9 X) (o2 : Nat)
  (h9 : X.all (fun C7 => C7.all (fun N4 => N4.all (d7 T t7 o2))) = true) (D0 : Nat)
  (J4 : A2 (mkD T) ((y4 X).map Prod.fst) ((B8 B).filter (fun k => Nat.ble k.2.2 M2)) D0 = true)
  (C : Circuit) (Z9 : PEqualNP.MetaComplexity.FanInTwo C) (Q7 : C.size ≤ B)
  (hnot : PEqualNP.NotBracket.notCount C ≤ M2)
  (q9 : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = T.testBit (PEqualNP.MetaComplexity.tableIndex x)) : False := by
 subst V3
 have u8 := a35 _ X h9
 obtain ⟨hg, n9, _⟩ := i60 T b6 C Z9 q9
 obtain ⟨h1, h2, V4, s0⟩ := l4 C.gates A6
 have a5 : ∀ g ∈ H7 A6 C.gates, x7 g.1 ∧ g.2.length ≤ 2 := by
  intro g hg'
  obtain ⟨C5, G5, e1, e2⟩ := s0 g hg'
  rw [e1, e2]; exact hg C5 G5
 have w1 : T ∈ A6 ++ P2 (H7 A6 C.gates) := by
  rw [h2]
  rw [F0, List.getD_eq_getElem?_getD] at n9
  cases h : (C.gates.foldl O4 A6)[C.output]? with
  | none => rw [h] at n9; exact absurd n9.symm C8.1
  | some v => rw [h] at n9; subst n9; exact List.mem_of_getElem? h
 have K2 : ∀ x ∈ A6, f2 A6 x := fun x hx => Or.inl hx
 have m2 := o9 T (H7 A6 C.gates) A6 A6 A6 h1 K2 a5 V1 (fun x hx => hx) (fun x hx _ => hx)
 have hle := m7 T (H7 A6 C.gates) A6
 have V6 := Z1 T (H7 A6 C.gates) A6
 rw [C58 C.gates A6 C.output] at V6
 have hlast : (P2 (n6 T A6 (H7 A6 C.gates))).getLast? = some T := by
  by_cases he : n6 T A6 (H7 A6 C.gates) = []
  ·exact absurd (q6 T C8.1 C8.2 _ A6 A6 h1 K2 w1 he) P1
  ·exact Z8 T _ A6 he
 have O63 : C.size = C.gates.length := rfl
 have S98 : PEqualNP.NotBracket.notCount ⟨C.gates, C.output⟩ ≤ M2 := hnot
 generalize n6 T A6 (H7 A6 C.gates) = o0 at m2 hle V6 hlast
 have L3 := S0 T o0 A6 m2 V1 (Or.inr hlast)
 have hsum := W4 o0
 have F2 := d45 Z2 A4 T L3 (B - E4 o0) (by omega)
 have l7 : ((A6.filter (p9 T o0)), B - E4 o0, E4 o0) ∈ w3 B :=
  List.mem_flatMap.2 ⟨_, k1 _ A6, List.mem_map.2 ⟨E4 o0, List.mem_range.2 (by omega), rfl⟩⟩
 rw [← k41] at l7
 obtain ⟨⟨R, b', t'⟩, hk, T3⟩ := List.mem_map.1 l7
 simp only [Prod.mk.injEq] at T3
 obtain ⟨e1, rfl, rfl⟩ := T3
 have f88 : (R, B - E4 o0, E4 o0) ∈ (B8 B).filter (fun k => Nat.ble k.2.2 M2) :=
  List.mem_filter.2 ⟨hk, by show Nat.ble (E4 o0) M2 = true; rw [Nat.ble_eq]; omega⟩
 obtain ⟨H, K0⟩ := j7 _ _ _ _ J4 _ f88
 have H6 := f61 (T := T) rfl (n8 b6) (s49 hk) (i32 hk)
  (fun e he _ => E74 T b6 X o2 u8 e he) K0
 rw [e1] at H6
 exact H6 F2
end Y58
namespace U
open X3 U3 l0 B1 T2 x8 Y58
def T : Nat := 3753014865026525
def B : Nat := 11
def M2 : Nat := 2
def o2 : Nat := 9
def W : List (List (List Nat)) := [[[0x5000555555555, 0x50005ffffffff, 0x8888888888888888, 0xaaa0aaa0aaa0aaa0, 0xaaaa0000aaaa0000, 0xaaaaaaaa00000000, 0xaaaaaaaaaaaaaaaa, 0xccc8ccc8ccc8ccc8], [0xcccc8888cccc8888, 0xccccccc8ccccccc8, 0xcccccccccccccccc, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f000000000, 0xf0f0f0f0f0f0f0f0, 0xfafafafafafafafa, 0xff00ff0000000000], [0xff00ff00ff00ff00, 0xffaaffaaffaaffaa, 0xfff00000fff00000, 0xfff08880fff08880, 0xfff0aaa000000000, 0xfff0aaa0aaa0aaa0, 0xfff0aaa0f0f0a0a0, 0xfff0aaa0ff00aa00], [0xfff0aaa0fff00000, 0xfff0aaa0fff0aaa0, 0xfff0fff000000000, 0xfff0fff0f0f0f0f0, 0xfff0fff0ff00ff00, 0xfff0fff0fff0fff0, 0xfff8fff888888888, 0xfff8fff8fff8fff8], [0xfffaaaaafffaaaaa, 0xfffafff0fffafff0, 0xfffafffa00000000, 0xfffafffaaaaaaaaa, 0xfffafffafafafafa, 0xfffafffaffaaffaa, 0xfffafffafff0fff0, 0xfffafffafffafffa], [0xffff000000000000, 0xffff0000ffff0000, 0xffff8888ffff8888, 0xffffaaa0ffffaaa0, 0xffffaaaa00000000, 0xffffaaaaaaaaaaaa, 0xffffaaaaffff0000, 0xffffaaaaffffaaaa], [0xffffccccffffcccc, 0xfffff0f0fffff0f0, 0xfffffafafffffafa, 0xffffff00ffffff00, 0xffffffaaffffffaa, 0xfffffff000000000, 0xfffffff0fff0fff0, 0xfffffff0ffff0000], [0xfffffff0fffff0f0, 0xfffffff0ffffff00, 0xfffffff0fffffff0, 0xfffffff8fffffff8, 0xfffffffa00000000, 0xfffffffafff0fff0, 0xfffffffafffafffa, 0xfffffffaffffaaaa]],
 [[0xfffffffafffffafa, 0xfffffffaffffffaa, 0xfffffffafffffff0, 0xfffffffafffffffa, 0xffffffff00000000]]]
def g7 : Nat := 7
def D17 := v3 W g7 8 0x171a36db71149d2618112b002b6805c1b6db88e951d0c0895801776db88e89860448a007b8e31e6831c63ac718e31c6394768e51ca3a47aa550078638c750f21f48a1d438c760e51c638c718e31ca38c76db6db6db88a880d0c089d806ef1cc7b431d47b401600e31d87a1f9187c1d8731cc751cc76db6db6e22a3a1811328083e6db6e23b5474302256004bcdb6dc45474986044ac0097b6dc4764c302245003d
def G50 := v3 W g7 8 0x28711f2550ea1f43c8750ea1d83f07a0ec1f03f13880eca1d43a8750ea1d83a8750ea1d43a8760ea1db6db6db6e22f2034302276019ec391f4ac3a1f4a0dc0ccc3b0f83b0ec3b0f83b0edb6db6dc45e7430226500ecbcdb6dc486bce86044ac009f79b6db88bce990c08958013f6db890cc860448a007b8e18e18e18e18e18e18e18e18e28e28e28e28e28f0a42809d10f10f10f10e18e18e1b6db6db6db88a94901a18113b80bb638c718e31e2808c07c06d21e43c8790f21c638c70db6db6db7115293a18113300806db6e23b52743022560047
def q95 := v3 W g7 8 0x10541e83c2794883f0981f038c26076db6db6db88a539d0c08998033e2891d2382329123e1303e07c0e91e2891d2386db6db6db88a4f9d0c0899803c23c23c23e21e21e21e21e21e21e41e41e41e41e21f04c1029a21e21c443c43b6db6db6db7117a92034302277015e8f11e23e43c1427825823a43c8790e243c876db6db6db88bd49d0c0899803ab6db7121a93a18112b0023c33236db71149d3218112b002c640860db6dc474bce86044ac00bdb6dc47464302245003d
def g70 := v3 W g7 8 0x1a06db6e2375268302256005193c624e93c2a1e87b6db6db71149e3418954023b40e60de0d662063009e320470230d00d9b6db6db6e23a527430226600ded0d036db711aa93a18112b002cedb6e23a50743022560047db6dc474a4d06044ac008f41e0b840c6043e83d07a0f41e83d07a0edb6db6db71149d24181133006f6db6e23a3a483022560047
def f45 := v3 W g7 8 0x31c6388a06f48713690f21e43c8790e31c638c718edb6db6db7114a83a181133007fe81b6db88d949d0c0895801471d47b4126a1cc761e87a561d0f61cc731cc7b431d4731db6db6db88a0e86044ca020bb6db88d941d0c08958011e478a24748e03584a22ca448f0541e83d07a0f48f1448e91d23a4710e48edb6db6db71149d3418113300a3e81b6db88dd49d0c0895801462749d278543d0f6db6db6e2293c74312a8043e3b8e63da07f11e63b8ec391f4ac3a1ec398ee398e63da18ea387b18edb6db6dc45268302265012f
def d61 := v3 W g7 8 0x51ca3d50a3a47aa0bb50728ed1ca3b4728e2dc51da394760f41f88c1f03b0760fc1ca3b4728e51ca3d50a3a4728e51da394768edb6db6db71149d2018113b00fa6db6dc474a4e900c0899c01471c638c78a0a748790f21e43c8718e31c63b6db6db6dc466a4e86044cc01cb4728f5428e91ea82bd41ca3b4728ed1ca38ab14768e51d83d07e2307c0ec1d83f0728ed1ca394728f5428e91ca394768e51da3b6db6db6dc45274686044ec03e9b6db711d293a343022670051c718e31e2829d21e43c8790f21c638c718edb6db6db7118a93a1811330072edb6e23a52743022560047e389f09738e23c20c1dc19ce3f0e14c0edc385f70ee3b8e09c03ce385b38edb6db6dc452743022750140
def F79 := v3 W g7 8 0xc718f3418e31d638c718e51ca3a47aa5506d8638c750f41f88a1d438c760e51c638c718f3418e31c6394768e31db6db6db6e229203030227601c4c731ed0c751ed06ba8731d87a1f9187c1d8731cc731ed0c751cc76db6db6e229381811328090edb6e23952703022560047a38a38a3c2832d20e28e28e28e061a141569079079071471471476db6db6db6e2315240686044ee02770a223a238cb24888e88e31c88e88e88e30c88e88e88e74c1301f01f01d11f01d11e144474474474474474476db6db6db6e2293a40686044ee03894e6db6dc474a480d0c0899c016ea014e1a36db6e2335274686044ce00e3500a70d1b6db7118a93a403022670071
def A95 := v3 W g7 8 0x6db711d93141891400f6c71ee1e658eb1c77871963ac768e37c34cd1c6785f859851963ac7d0e15c0fda1f43ac7e0ed1d63ac705602658eb1d63b4758edb6db6db7114901a18114300f9e386380c70c70c70c70c71471471471471478521413e8878878878870c70c70c70c76db6db6db6e2295040686044ee02ed8e31d638c718e31ca3b4728e51d23d52a825c31c63a8790f2550ea1c63b0728e31c638c79a0c718e31ca38c76db6db6db88a080d0c089d806ef1c63cd0638c718e51da394728e91ea9541d618e31d43c87d228750e31d8394718e31c63cd0638c758e31ca38c76db6db6db88a478d0c089d807131cc7b431d47b41cea1cc761e87e461f0761cc731cc7b431d4731db6db6db88a4d86044ca0243b6db88e149b0c08958011f1c31c31c31c31c31c42832d10f0a0c70b7443c43c43863863863b6db6db6db7119a92034302277013a
def w55 := v3 W g7 8 0xd0680581c2266db6dc474a4e8a0c0899c020a9c29c29c29c29c29c29c29c29c49c49c49c49c49e0c8308b829c29c29cb814e14e14e221e21e21e21e21c29db6db6db6db88a94901a28313b80e3d38a714e29e182c0e11348714e29c539e0a714e29c48790f21e43c8714edb6db6db7115293a28313300a2707036db711d2a3a28312b002c538a7960a714ea9c538a714e49d9392724e89e994c21614e29c538a714ea9c538a724e29c53a8790fa450ea1c53b0724ea1f438a754edb6db6db7115101a28313b01045394f5853a4f5841c40c5394e5394ed3a4e5394ec3d0fc8c3e0ec3b0fc394ed3b6db6db71151d14189940537fc38db6dc476a8e8a0c4ac00b3fe6db6e22a3a4c5062560051
def Z58 := v3 W g7 8 0x12724f49c9382f86c2724e49e93927e0e49e93927a4e49e93c27e0e49c9392724e49e1392760fc1e83e93884dc49f03b0760fc1f8386db6db6db88a4e8b14189d8080e8711f2550ea1f43c8750ea1d83f07a0ec1f03f13884dca1d43a8750ea1f43a8750ea1d43a8750ea1d43e8750ea1d43a876db6db6db88bc80d16289d807830e47d2b0e87d293312f30ec3b0ec3f0ec3b0ec3b0ec3b0fc3b0ec3b6db6db71179d162899404a256342c6db6e2435e7458a2560062959b6db88bce991628958014b6db890cc8b1448a007b4714795051c51d51c51c51c51c91d91c91c91d11e94a5091851c51d51c51d51c51f41c51d51c51d51c51d51c91d91c51d51c51d41e41f44507507147607247507d07d07028ea8e28ea8e28e46d2a10f0a3aa38a3aa38a3aa3923b238a3aa3b6db6db6db7114901a28302287035da3947aa14748f5423ea0e51da394768e51f8394768e91f8394768e51d83d07e2307c0ec1d83f07e0e0a3b4728ed1ca3917550858a3b4748ecc28ed1db6db6db6e2293a283022760238
def l30 := v3 W g7 8 0x307a0f4584e83e8b09e13c2761ec1f83c2756427e0f09ca3a13f0760ec1e13c2784f09e13f0784fc1f83be30760f41f88c1e13b07e0ec1d83f076db6db6db88a4e9114189d808a303d03d0b04f04f42c13c13c13b07b03f03c13957413f03c13953413f03c13b03f03c13c13c1394f70852d04ec0ec0f04f04f04f04f04fc0f04fc0fc0edc827827e07607607a07e1181e09e09d81f81f81c303b03f03b6db6db6db7114901c345062870316a70a70a70a70a70a7907827827827c605385385397241e41db6db6db6db88c94901a28313b8094c0b04e81f04f04f04f04f04f04e51d04f04f04e5c827827c1209e09f01db6db6db6db88a53901a28313b80a840a81f04f04f04f04f04f80f04f04f04f04f04ecc82782728e82782736413c13c13c13c13c139b304c07c07104f04f80edb6db6db6dc4527480e14189dc07a707a0f4584e83e8b09e13c2761ec1f83c2756427e0f09ca3a13f0760ec1e13c2784f09e13f0784fc1f83be30760f41f88c1e13b07e0ec1d83f076db6db6db88a4e8e14189d808a20b09d07c2784e83e13c2784e7909f0981f038c0edb6db6db7114a73a283133007dc9c49e49c49c49e49c49c49c49c89e89c89c49e09f0cc309f849c49e49c49f41c49e49c49e49c49e49c49e49c49e49c89e89c49c49c49c49c49c49c49c89c49d41f41e41f24d109d849d41c49d81c89d41f41f41c36db6db6db7114901a2c506287030b
def z95 := v3 W g7 8 0xbd9b6db88bce991018958014b6db890cc880c48a007b8e18f28e18e18f28e18e18e18e18f48e18e18e18f8a6285cc18e28e28e28e18e28e18e28e18e28ea0f20f92688141c31d81c31c51d41f41c31c53c31e51c31e51c31e51c31e91c31e51c51e51c31e51db6db6db6db88a480d141821438173638c7a8e31c63c54638c728e51ca38c728e31ca3b07a0fa4e20c0e31ca3b07e0e31ca78c7a8e31cb7863d4728f51c63d476db6db6db88a4e8a0c109d8078738670ce19c338670cf09c33867c24270ce19f03b6db6db6dc45284e8a0c4cc01f321e21e2582748f487c878272ce827c87827487c87827827827827a1609e09e09ca9a09f21e09f842c62be827487487827827827c87827c87c876e413c13e43c13c13a43a43c43e4890e90f90f90e209e09d21d21f21db6db6db6db88a48901a283143818b49c49c49e21e09c49c49c49e09e09f1824e24e24e5c8878876db6db6db6e234524068a0c4ee025502a07c13e03c13c13c13c13c13b3209e09e09e09e09e09ca3a09e09cd904f04f04f04e6c827827c1301f01c413c13e03b6db6db6db71149d223450627701e9
def b53 := v3 W g7 8 0x6db712194141891400f60a83d0799729107993607c0f81f03ba60741f81f038c0f81db6db6db6e22f4e74506266011ec78d1b6db890d79d1418958016b1e0db6dc45e9cc8a0c4ac00abb6dc48664506245003da1c47c9543a87d0f21d43a8760fc1e83b07c0fc4e218728750ea1d43a8760ea1d43a8750ea1d83a8750fa1d43e876db6db6db88bc80d10189d8072b0e47d2b0e87d298317f30ec3e0ec3b0ec3e0ec3b0fc3b0fc3b6db6db71179d10189940452f66db6e2435e744062560052
def r72 := v3 W g7 8 0x6ecc8c948db6dc45e68c8a0c4ac00d5b6dc47e64506245003dbd9b6db890d7991418958014b6db71219d3228312b0023eac67c69c4ac0bcdb6db6dc486645062550087db6e23c32283122801eedb712199121891400f73e34546db6e22f3a505062560062
def X77 := v3 W g7 8 0x190ed8eb8e98db8d98d78c873c647430626606e6db6db6db890d79d141899803ce9290d59b6db88f179d141895801933e346db6e2435874506256005acf8d1b6db890d79a1418958016b4e6db6e2435e744862560052e38df8db8d98d78c868c5fc6432193290c84bc0ccdb6db6db71179d32283133007ef0c58c8db6dc45874c8a0c4ac00c5b6dc47a64506245003d
def z22 := v3 W g7 8 0x322a21e6983a1f83e0f83b6db10fd9b6e22f4674512a8057cc43da1ede0ef0771179d140055401b70ec791f4a7cc7bcc3b0ec3b0ec7b0ec7b0ec3b1ec3a1e79cc3b0ec7b0ec7b6db6db71179a1418994050321eb1a36db711faf3428312b0031fac69482adb6dc45e68a0a0c4ac00d5b6dc47e50506245003d87c2a1e2a6887a1e87a1e87b6d914f19b6e22f4668512a805cc3e15a1e87b43db43c343dc45e685001550087
def y31 := v3 W g7 8 0x23c47811f053ae38e43634611e23c479a88f11e23c4788f11e23db6db6db6e22f5874506266012ac870cdb6dc47abce8a0c4ac00b78763d0fa542641e61d8761d8761d8761d8f61c8fa561d0f61d8763d8763db6db6db88b0e8a0c4ca0279620b36db711eac3a28312b002d41634156db6e22c3a505062560063db6e23d28283122801ec1f0541e83c1d31bf2031a320f41e83d07a0f7441e83d07a0f41e83cff907a0f41edb6db6db71179d3428313300b264376346db6e23f5e745062560063
def s13 := v3 W g7 8 0x63cdb6dc46874c8a0c4ac00a58390fa2b0741f4546e46660ec3d83f07a0e8acc1f83b0760ec1d83f0760ec1d83f0760fc1d83b07c0ec1d83f0760fc1d83f0760fc1db6db6db6e22f3a3450627602058bc646db6dc486bce8d141899c019a2f227310c8db6db88bce991a283133803dedb6e243323450625600478f11e23e0a65cc444e90f21e43ba48790f21db6db6db6e2325e7450626600ecc79b6db88c8e991418958014b1e87c85cc7a071f71df1cb70fc3f0fc398770fc3b1fc399b70fc393770e0ecdb6db6dc45e745062750146
def M87 := v3 W g7 8 0x18f36db711a191a28312b002962257197190c8db6db88c979d20283133804263cdb6dc4646480a0c4ac00a58390fa2b0741f4549e49660ec3d83f07a0e90cc1f83b0760ec1d83f0760ec1d83f0760fc1d83b07c0ec1d83f0760fc1d83f0760fc1db6db6db6e22f3a40506276020591c646db6dc486bce90141899c019a4723f310c8db6db88bce9920283133803dedb6e243324050625600478f11e23e0a65cc447e90f21e43ba48790f21db6db6db6e2345e7450626600ec
def c44 := v3 W g7 8 0x27b36db71179c2e28312b0029edb712097141891400f61e21e21f02a6f14920f20f20e12db044569079079076a483c83c83b6db6db6db71192f2034506277014281503d03d37935903f01d31b01d03f01d2db01f01f01dc980f80f80f80f80f80f80f80f80f80f80f80f80f80f80edb6db6db6dc45e7480d14189dc075b2e2a36db6e2435e4068a0c4ce00cb2f98895cc44ce6db6dc45e6480d141899c021f1e6db6e22f3a645062560052c44be32e32191b6db711a2f3a345062670084
def i35 := v3 W g7 8 0x61c8fa561d0fa553652e61d8761d87e1d8761d8761f0761d87e1d87e1db6db6db88bcd8a0c4ca0265498d1b6db890179b1418958016e9336db71179b2c28312b0029edb712016141891400f63c23c23e21e21e21c40a9bc6260898c90d10f10f10ed48878878876db6db6db6e2345e4068a0c4ee02834388f92a8750ea3c47a87a0ec1f03d1788a1ca1d43a8750ea1f83a8750ea1f83a8750ea1d43a8760fc1d43a87e0ea1f83b6db6db6dc45e4060a0c4ec03c18723e958743e954193f98761d8761f8761d8761d87c1d8761f8761f876db6db6e22f3828313280994f6346db6e2415e70506256005b
def A17 := v3 W g7 8 0xdb6e23a32203122801ed38a7960a714ea9c538a714e49d9392724e89e994c56e14e29c538a7960a714e29c938a714ea1e43e9143a8714ec1c93a87d0e29d53b6db6db6dc452406880c4ec040d4e53d614e93d62b350e5394e53d614e9394e53b0f43f230f83b0ec3f0e53b4edb6db6dc452744062650149db6dc474a4e880c4ac008f47aab2a728fd0ea8ca3da1d47f075164eee0e9cc94c8ec88da1f43e87d0fa1cc5b43e87d0fa1d47e87d0fa1f83e87d0e4eda1c1f9b6db6db6e22f203450628601fd8f08f011e11e11e11e11e11e11e21e21e21e21e21f02c0a87c11e11e11e5508f08f08f08f08f08f08f6db6db6db6e22f584068a0c4ee035f43a8f50ea3c47a8750ea3d83b0f21ec1d07d168a85ca1d43a8750ea1d43a8750ea1d43a8f50e23e4aa1d43a8760ea1d43a8f50ea3db6db6db6e22c20345062760201a1c47c9643a8750ec1d8790f60f81f894553e50ea1d43a8750fa1d43e8750ea1d43a8750ea1f43a8760ea1d43e8750fa1db6db6db6e22f1e3450627601e0
def f60 := v3 W g7 8 0x21f054610fa0f41e83d07a0f41e83d076db6db6db88bce9214189980362c521972916b9889401b6db7117a94e74506267009ac79b6db88a53991418958014a3c23c23e21e21e21e21e21e21e41e41e41e41e21f04c1167a21e21e21e21c443c43b6db6db6db7117a9203440627701768f11e23e43c1565963961a43c8790f21e43890f21db6db6db6e22f52744062660100db6dc486a4e880c4ac008f5f991b6db88a4e991018958016f22bf06db6e23a5e74406256005e
def b87 := v3 W g7 8 0x338670ce19d718338670ce19f3033a270ce99cb5ca40ce12cdb6db6db71149d32283133008dd81c0e05662606db6dc474bd49d141899c021722f32ef1970714998bacb9c1c5c632191618cb858640a408e6db6db6db88e979d1418998048394838db6dc46abce8a0c4ac00bbc1c6db6e23a58745062560055e0e06db6e23a5e685062560058c795f9b6db88e97991418958017b38ce63c10cdb6db6dc474645062550076
def O52 := v3 W g7 8 0x23c47b608f11e23d94478b038c6c23c4788f11e7823c4788f11e23c47862e11e23db6db6db6e22f52685062660162c838381b6db88dd79a1418958018a2c600db6266e22f528cd0a25600668a187117a9342800ab0024e064a2cb06db6dc486bd49d141899c01d69c538a78642714e29c539e19704f36db6db6dc486a4e8a0c4cc019b81973948a458e0db6db88bd49d3228313380456db6e24352645062560047
def Y50 := v3 W g7 8 0x479b047b3b08f32c8766e11ecbcc7cc3cc2cc1cbfcbecbdd21d6fa43c8790eac90eb3c6c56e90ee490ee490f21c47c8790ed47205b690f21da921c299b6db6db6e22f5274506276023b8f11e04788f11fc823c47b608f828b038bbc23c4788f11e23c4788f11e23c4788f11edb6db6db7116293a28313300b6c788f828b038ccd21e43c8790e7921e43c8790f21e43b6db6db6dc45ea0e8a0c4cc0215c1c6db6e2365e745062560055e2140b038bac2516071959484c4a064e6db6dc45ea4e9a141899c034b8c8381b6db88dd79d141895801823006db2337117a94674512b002fee22f5274500156003b
def B75 := v3 W g7 8 0x71481c6863206db6dc462bce90141899c02061e21e21f20f028980e357483887c83c83c83ab241e41cd920f20ed4d20f20ee490790790736483c83c83c83c83c8389079079079076db6db6db6e22f527480a0c4ee0423c0e06db6dc474bce90141899c018e3e4388f90f21e43b6415a1a4387243c8790f21e43c87121e43b6db6db6dc466bce8a0c4cc024b0f10f10f9078144c071a5a41c43e41e41e41d5920f20e6c90790768e90790772483c83c839b241e41e41e41e41e41c483c83c83c83b6db6db6db7117a93a345062770211e07036db6e23a5e7468a0c4ce00c71f21c47c8790f21db20ad0d21c3921e43c8790f21e43890f21db6db6db6e2315e745062660125e0e06db6e23a5e745062560058
def Q13 := v3 W g7 8 0x47c43847c43c43c43ab221e21e21c40ad9d10f82363353443c43c43c43c43c4388878876db6db6db6e2335e4068a0c4ee03051e11e11f20e11e11e11e11f20f20f20f20f20f02e08ddd20f20f20e5c907907907907907120f20f20edb6db6db6dc45ea480c14189dc06be3c4788f90f0516071b9a43c8790f21cf243c8790f21c48790edb6db6db7117a9382831330091f07036db711caf3828312b002c43e41c43e41e41e41d9902b67483c83c83c8386bec11a3a41e41e41e41e41e41c483c83b6db6db6db7118af20345062770183b01c6ce4904c071b19441301c6be5112423036db6dc45ea4e901a28313c0076f1a1836db6e23a5e4068a0c4ce00cdc52071a18c81b6db7119af3a345062670081
def T40 := v3 W g7 8 0x39b36db71171d3028312b0029edb712118141891400f63cac08f72608f29621dc7823e21dc5a21cb3a21cac8876fe88769023e41dbda41caba41ccc9076de887711b59ad9a799fa21e21e21e21d2c8875a62b15da21da488769221e21e21e21c23e21e21d94690443c43c83c43c43b2910e15cdb6db6db6dc45ea480d1418a1c0d323c23c047847847e9023c23d5811e11e11e11e11e11e11e21e21e21e21e11f02c0acec11e11e11e11e11e11e11e11e11e11e11edb6db6db6dc458a480d14189dc08023c23e21e21e21e21e21e41e41e41e41e21f04c119ba21e21e21cb910f10f10f10f10f10edb6db6db6dc45ea080d14189dc06223c23c23e21e21e21e21e21c43c43c43c43e21f04815c3a21e21e21cb910f10f10f10f10e221e21e21db6db6db6db88bd48f1a28313b80d7c788f11f21e0a2c0e38348790f21e439e48790f21e43890f21db6db6db6e22f526c5062660123e0e06db6e2385e6c5062560058
def S56 := v3 W g7 8 0xb038ebcdb6db88e949d141829338036c2784e83e13c2741f09e13c27c2427c0f81f03b6db6db6dc45298e8a0c4cc01e51e11e11e11f10f10f10f10f10f20f20f20f20f20f82608ecd10f10f10f10f10f10f10f10f10f10edb6db6db6dc45ca480d14189dc068e3c4788f11f0516071d7847c8790f21e43c8790f21e43c8790edb6db6db7117293a2831330091f071b6db88e971d141895801568711f2550ea1f43c8750ea1d83f07a0ec1f03f1388e9ca1d43a8750ea1d43a8750ea1d43a8790fa450ea1d43b0750ea1f43a87d0edb6db6db7117101a28313b00ffe1c8fa561d0fa574673e61d8761d8761d8761d87a1f9187c1d8761f8761f876db6db6e22e3a28313280a27366db6e2425c745062560053
def g59 := v3 W g7 8 0x10584e83e13c2741f09f0981f038c0edb6db6db7114a73a1c31330069638c78a8c718e93c638c718e91e238c748e31c63b07a0fc418f81dc8d40c1d83f0718e93c63e4718ef5d947a618f91d23e4718f91db6db6db6e2293a2830327601ffce19c338670ce19c338670cf09c33c270cf21c33c870cf21db6db6db6e22b5274506266011cce33c68ce33a5e338ce33a4f138ce938ce33b0f43f20cf838cec3b0fc3b6db6db71159d141899404da9e29c29c2bc29c29e29c29c29e29c29e29c29e29c29c29c29c49e49c29e29c49e49c49c29e09f0cc31e5829c29c29c29e29e29c053853853853853943853c53943d43c43e4814f04e14f04e24e14e14f50edb6db6db6dc460a480d1418a1c0bd29e538a715e29c53ca714f09e1a29e53c276642714e29c538a794f29c0a714e29cc38a794e61ec3c87d20a784f09c538a7b0edb6db6db7118293a28313b00f5d0710f91541d41f41e41d41d41d81f81e81d81f01f84e11e1941d41d41d41d41d41d41d41d41d41d43d43c483e88a0ea0ea0ec0ea0ea0fa0ea0fa0f20eedda23ab283e83a83e83a83e83b03f03a83e83a83e83a83e83b6db6db6db7114901a283052870317c1c87d1583a0fa2bbf10f60ec1d83b0760ec1d83b0f61e283f1183e0760ec1f83b07e0f41dd9b88e9cc1f83e0777660fc1d83f0760fc1db6db6db6e2293a283052760210
def n69 := v3 W g7 8 0x2c0e0b0381c7f60db6db88a54273a2831338045c600db6dc45aa539d144ac00ad07a0f1607107a0f41e83cf107bf3415f7907a0f083db6db6db6e2284e7450626601058c01b6db88b54273a28958015a1ea8879a21f83e0f83b6db6db7116a73a2895402620f828b03883d07a0f41e83eb107a0f41e83e0a83d07a0f41edb642be736db7114a23a2831330097f05683db82b41ed86da0f0db6e2293a28301166009b83e0a83d07841e2c0e20f41e83cf107a0f41f0541e83db6db6db6e2294e68506266010c
def W65 := v3 W g7 8 0x670ce19c33867109c338b033c1b06f36db6db6dc474a0e8a0c4cc01a5c1c0db6dc474b4e8a0c4ac00b19c3380ce19c338670ce21386784e19c5819d758359b6db6db6e23a52685062660101ce19e938670cf0d0cf8c81e019c97867a4e19c939270ce49c33927a4e19e9386721f41d6f833c270cf41e05833d2724f41c339b6db6db6e2293a4850627601f0ce19c3386784e19e038319b6db6db6e23a3a4850626600b090e23c47c8790fc921e0b01c8c0e48790f21cf047c8790e1c90f21db6db6db6e22940745062660134e06db6e23a4074506256005083dff9fba139b107beb42761684eac84e83df1a13c27c0f81e13c2784eac84ef7c6c7c84f09dc883f03adb19b607c0ed4660c0f81c2f9b6db6db6e2294e74506276020c
def C27 := v3 W g7 8 0x10541e83c581c41e83d07a0fac41e83d079e20f41ec9d053fe41e83c20f6db2161d9b6db88a519d1418998054e0a83da0f646829fb20f6107b6db41e1b41edb41e22293a2830016600dad3b5e57d6c3315ed3b4e57b4ed3b5ed3b4ed7b1ec7c7dc57c2f25e57b4e20cdb6db6dc452685062750144ce19db0338670ce19c33884e19e13867160676360fe6db6db6db88dd49a1418998041a0f82a0f41ed883c581c41e83d079e20f41e83d07b17414f3907a0f083db6c858566db6e2294668506266015283e0a83da0f41ec4d053c641ec20f6d07b6da0f0d07b6d07888a4d0a0c0059803eb39b033c230670cf07c19c33c170676640f00ce0be13ab0339b21386784e19c33bbf4276160cee45f65ee0cf09c33c2723e0ee6db6db6db88e949d14189d807c338670ce19c33b60670ce19c33867ac0ce19c4270ce19c5819d798399b6db6db6e2355274506266013a
def q32 := v3 W g7 8 0x8f11f05160722da43c8790f21cf243c8711f21e4387e690f21db6db6db6e22d50745062660124e0e06db6e2365a745062560058c391f4ac3a1f4b14d13cc3b0ec3b0ec7b0ec3b0ec3b1e87bef30ec3b1ec3b1edb6db6dc45a745062650148896346db6e23e5a74506256005c896a4546db6e22d3a545062560064db6e23e2a283122801ee745e19e1a19d17a2f019e0b8338b433c430675606744f09c33a2745e19d17a2745e8bdf033a2f0ce8bd07b2f20706741ef8c19d17a0f87e0ce8bc17a2711e6db6db6db88a4e9a14189d8094738670ce19c338670ced819c33884e19c5819d958459b6db6db6e23752745062660106
def d44 := v3 W g7 8 0x670ce19c338670ce21386784e19da18539b6db6db6e23a527450626600df81609d03e09e09d03e09e09e09e09e09e09e09cd904f04f04f82603e038827827c076db6db6db6e2294e7468a0c4ee02efaf8e68ce6be23a1ba13a09ba76bde5ba7e9fa76bde199f9118b9a019ed89f8918519b6db6db88a4e8a0c50a02b99c578af019c33c3433c1f06794e19e37833ca70ce29c53ca70cf29c53ca70cf29c538670ce23e43b3706794f21e35833ca77fe0ce29c5389f36db6db6dc452a0e8a0c4ec04419c338670ce19c33b60670ce19c4270cf09c33b3309b36db6db6dc46ca4e8a0c4cc02111e23c47c8790f21f9243c876c828b03906d21e43c8790e7921e4388f90f21e4387f690f21db6db6db6e22d52745062660181d3a5f5b18d53b4ed3d4ed3b4ed3b4ec7c5f45754efdc97d4ed389736db6db71141d14189d4049b38670ce19c33884e19c5819e2d8499b6db6db6e236507450626600d2
def y98 := v3 W g7 8 0xce0ce0ce0ce0ce0ce0ceac06706700ce0ce0ce0cf1fc0ce0ce6c0670678270678270678270676be8270671866db6db6db6e231527480a0c4ee038f93d27a6b2745f4d92ea4ec9d97b27e4f49e49993f2764ec9e93b2764ec9d93f2764fc9d93f076b64a6a4f23d89f8395f327e4f49d938bf36db6db6dc4527480a0c50c04299c19c19c19c19c19c033833833833c13833c13833c13833b574138338bb36db6db6db711d293a405062770155ce2bc33ca70ce19e538670cf0d0cf1fc19e538670cf29c338a714f29c33ca714e19c538670cf21e13ab033ca790ed4c19e1386714e29c5b9b6db6db6e2335274506276021881609d03e09e09d03e09e09e09e09e09e09e09cd904f04f04f82603e038827827c076db6db6db6e2294e7480a0c4ee02ef93d27a6b2745f4d90ea4ec9d97b27e4f49e41993f2764ec9e93b2764ec9d93f2764fc9d93f0769e476a4f1ed89f8394b327e4f49d938b336db6db6dc4527468a0c50c04299c19c19c19c19c19c033833833833c13833c13833c13833b4b4138338af36db6db6db711d293a345062770155ce2bc33ca70ce19e538670cf0d0cf1fc19e538670cf29c338a714f29c33ca714e19c538670cf21e13ab033ca790ed1c19e1386714e29c559b6db6db6e23152745062760218
def r15 := v3 W g7 8 0xa9e93cb553aa755e2bd53d2764f89e9bcc97654ea9d53d2754ea9d53aa7e4ea9d53f076f6516a4ea3d53f0764f49d538df36db6db6dc4524060a0c50c03c7a7a9eb5a74beb65baa769da7a9da769da769f876ee50ea9e59b27a9da71b66db6db6e2293828313a80a1670ce19c338670ce21386784e19db986b9b6db6db6e239527050626600df82c2741f09e13a0f84f09e139e427c2607c0e303b6db6db6dc45294e0a0c4cc01f79c4bc19e49c19c19e49c19c19e0d06794e06792706706706706792706792792700cf27d86483033833893893c93833c93893833893833893833833c83c13957033c93c83b6f033c13833c138338938938d336db6db6db7118a9203450628702f5ce0cf06833a17833a17833ca7033a580ce85e0cf84e0cf28c0cf84e0ce85e0cf84e0cf27c0cf84e0cf84f84eec067427827067427c27067c27427c27067c27427c27067c27067c076d64e60678272a6067c278272c6067c2782729e067c2782742719e6db6db6db6e2293a4068a0c50e06ff9c19c19c19c19c19c19c19c19e3fa09c19e09c19db38659b6db6db6db88e94901a28313b8091670670670670670670675603383380670670670678fe06706736033833c13833c13833c13833b634138338c736db6db6db7119a93a3450627701c7
def x49 := v3 W g7 8 0x153aa755f29d53aa764ecbe93ca745f4da6c672a754ea9e53aa754ea9d53aa754ea3e6da6ba53a8f54ec3d93ca754e3ccdb6db6db7114101a28314300ed47847c43c43c43c43c43c83c83c83c83c43e098245f443c43c4397221e21c23e21e21c443c83c43c43b6db6db6db7116a8203450627701afa1c47c9543a8751f21d43a8760ec3e83b0741f45a2c5728750ea1d43a8751ea1d43a8750ea1d43a8f50ea3d43b0761ea1d43a8f50ea3db6db6db6e22d2034506276020ca9e53cb653aa754ec9d9792f94f89f994d99e54ea9d53ca754ea9f53aa754ea9d53e8771654694fa1d53b0f64f29d538ef36db6db6dc4523c68a0c50c03c7a7a9eb5a74beb665aa769da7a9da769da769f8770e53ea9e63b27a9da71d66db6db6e2293628313a80a1670ce19c338670ce21386784e19dc18739b6db6db6e238526c50626600df82c2741f09e13a0f84f09e139e427c2607c0e303b6db6db6dc45290d8a0c4cc01f79c2bc19e29c19c19e29c19c19e29c19e29e29c033833c1a0cf29c0cf14e0ce0ce0cf864a3493033833853853c53833c53853833853833853833833c43c13967033c53c43b7f033c13833c138338538538e336db6db6db7119a9203450628702f5
def P99 := v3 W g7 3 0x157ce74df2afd4f34d30da9d57f2797e95ee4f2ad26d22d1dda9f53aaf79ed4fa9f53ea7d4eabde39cb9578bb8b5b5395b72728624e1f66db6db6db88a480d1418a58083f385785780670678a70678a70678a70678a70678a70670679270679270678a70679270678a7067c330c8e60670670a70a78a70678a70a78a70678a70a70670a706706708f88771e0678a78879c60678a78870679070670a70a71ee6db6db6db6e229504068a0c50e067b1e11e11f10f10f10fa488788756443c43c43c43c43c83c83c83c83c43e098246b443c43c4397221e21c23e21e21e21c443c83c43c43b6db6db6db7116a920345062770215
def X : List (List (List (W8 × Nat))) := [[D17, G50, q95, g70, f45, d61, F79, A95, w55, Z58, l30, z95, b53, r72, X77, z22],
 [y31, s13, M87, c44, i35, A17, f60, b87, O52, Y50, B75, Q13, T40, S56, g59, n69],
 [W65, C27, q32, d44, y98, r15, x49, P99]]
def t7 : List (List (List W8)) := X9 X
def P : W8 × Nat → Bool := d7 T t7 o2
set_option maxHeartbeats 0 in
theorem Q73 : D17.all P ∧ G50.all P ∧ q95.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem N4 : g70.all P ∧ f45.all P ∧ d61.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem C7 : F79.all P ∧ A95.all P ∧ w55.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem R9 : Z58.all P ∧ l30.all P ∧ z95.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem E37 : b53.all P ∧ r72.all P ∧ X77.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem D95 : z22.all P ∧ y31.all P ∧ s13.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem E10 : M87.all P ∧ c44.all P ∧ i35.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem y86 : A17.all P ∧ f60.all P ∧ b87.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem U21 : O52.all P ∧ Y50.all P ∧ B75.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem F54 : Q13.all P ∧ T40.all P ∧ S56.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem p26 : g59.all P ∧ n69.all P ∧ W65.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem v86 : C27.all P ∧ q32.all P ∧ d44.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem t76 : y98.all P ∧ r15.all P ∧ x49.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem u80 : P99.all P := by decide +kernel
theorem h9 : X.all (fun C7 => C7.all (fun N4 => N4.all P)) = true := by
 simp only [X, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Q73, N4, C7, R9, E37, D95, E10, y86, U21, F54, p26, v86, t76, u80]
def D0 : Nat := 0x13acd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem J4 : A2 (mkD T) ((y4 X).map Prod.fst) ((B8 B).filter (fun k => Nat.ble k.2.2 M2)) D0 = true := by decide +kernel
theorem h24 (C : PEqualNP.CircuitLowerBounds.Circuit) (Z9 : PEqualNP.MetaComplexity.FanInTwo C)
  (hs : C.size ≤ 11) (m2 : PEqualNP.NotBracket.notCount C ≤ 2)
  (q9 : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (3753014865026525 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) : False :=
 X23 T B M2 (by decide +kernel) (by decide +kernel) (by decide +kernel) X t7 rfl o2 h9 D0 J4
  C Z9 hs m2 q9
end U
end PEqualNP.Outside.L_meta_139318_aux
theorem PEqualNP.Outside.L_meta_139318 :
  ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
    C.size = 11 ∧ PEqualNP.NotBracket.notCount C ≤ 2 ∧
    ∀ x : Fin 6 → Bool,
      C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (3753014865026525 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x) := by
  rintro ⟨C, Z9, _, Q7, hnot, q9⟩
  exact PEqualNP.Outside.L_meta_139318_aux.U.h24 C Z9 (Nat.le_of_eq Q7) hnot q9
