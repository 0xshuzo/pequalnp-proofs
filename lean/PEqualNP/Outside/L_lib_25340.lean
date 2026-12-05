import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25340_aux

def gcol (A B D : ZMod 3) (r : ℕ) : ZMod 3 :=
  if r = 0 then A + (1 - (B - D) ^ 2)
  else if r = 1 then B + 2 * (1 - (B - D) ^ 2)
  else if r = 2 then D + (1 - (B - D) ^ 2)
  else D + 2 * (1 - (B - D) ^ 2)

theorem gad : ∀ A B D : ZMod 3, A + B + D = 0 →
    gcol A B D 0 ≠ B ∧ gcol A B D 0 ≠ D ∧ gcol A B D 1 ≠ A ∧ gcol A B D 1 ≠ D ∧
    gcol A B D 2 ≠ A ∧ gcol A B D 2 ≠ B ∧ gcol A B D 3 ≠ A ∧ gcol A B D 3 ≠ B ∧
    gcol A B D 0 ≠ gcol A B D 1 ∧ gcol A B D 0 ≠ gcol A B D 3 ∧ gcol A B D 1 ≠ gcol A B D 2 := by
  unfold gcol
  decide

def col (nv : ℕ) (cl : List (ℕ × ℕ × ℕ)) (x : ℕ → ZMod 3) (w : ℕ) : ZMod 3 :=
  if w < 3 + nv then x w
  else match cl[(w - (3 + nv)) / 4]? with
    | some t => gcol (x t.1) (x t.2.1) (x t.2.2) ((w - (3 + nv)) % 4)
    | none => 0

theorem col_b (nv : ℕ) (cl : List (ℕ × ℕ × ℕ)) (x : ℕ → ZMod 3) (w : ℕ) (h : w < 3 + nv) :
    col nv cl x w = x w := by
  unfold col
  rw [if_pos h]

theorem col_g (nv : ℕ) (cl : List (ℕ × ℕ × ℕ)) (x : ℕ → ZMod 3) (w j k : ℕ) (t : ℕ × ℕ × ℕ)
    (hw : 3 + nv ≤ w) (hq : (w - (3 + nv)) / 4 = j) (hr : (w - (3 + nv)) % 4 = k)
    (ht : cl[j]? = some t) :
    col nv cl x w = gcol (x t.1) (x t.2.1) (x t.2.2) k := by
  unfold col
  rw [if_neg (by omega), hq, hr, ht]

theorem edge_ok (nv : ℕ) (cl : List (ℕ × ℕ × ℕ)) (x : ℕ → ZMod 3)
    (hcl : ∀ t ∈ cl, t.1 < 3 + nv ∧ t.2.1 < 3 + nv ∧ t.2.2 < 3 + nv ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
    (h0 : x 0 = 0) (h1 : x 1 = 1) (h2 : x 2 = 2) (hsum : ∀ t ∈ cl, x t.1 + x t.2.1 + x t.2.2 = 0)
    (u v : ℕ)
    (H : (u < v ∧ v < 3) ∨
    (∃ j : ℕ, ∃ t : ℕ × ℕ × ℕ, cl[j]? = some t ∧
      ((u = t.2.1 ∧ v = 3 + nv + 4 * j) ∨ (u = t.2.2 ∧ v = 3 + nv + 4 * j) ∨ (u = t.1 ∧ v = 4 + nv + 4 * j) ∨ (u = t.2.2 ∧ v = 4 + nv + 4 * j) ∨ (u = t.1 ∧ v = 5 + nv + 4 * j) ∨ (u = t.2.1 ∧ v = 5 + nv + 4 * j) ∨ (u = t.1 ∧ v = 6 + nv + 4 * j) ∨ (u = t.2.1 ∧ v = 6 + nv + 4 * j) ∨ (u = 3 + nv + 4 * j ∧ v = 4 + nv + 4 * j) ∨ (u = 3 + nv + 4 * j ∧ v = 6 + nv + 4 * j) ∨ (u = 4 + nv + 4 * j ∧ v = 5 + nv + 4 * j)))) :
    col nv cl x u ≠ col nv cl x v := by
  rcases H with ⟨huv, hv3⟩ | ⟨j, t, ht, H⟩
  · rw [col_b nv cl x u (by omega), col_b nv cl x v (by omega)]
    have hc : (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) := by omega
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [h0, h1]; decide
    · rw [h0, h2]; decide
    · rw [h1, h2]; decide
  · have hmem : t ∈ cl := List.mem_iff_getElem?.mpr ⟨j, ht⟩
    obtain ⟨ha, hb, hd, -, -, -⟩ := hcl t hmem
    obtain ⟨G0, G1, G2, G3, G4, G5, G6, G7, G8, G9, G10⟩ := gad _ _ _ (hsum t hmem)
    have c0 := col_g nv cl x (3 + nv + 4 * j) j 0 t (by omega) (by omega) (by omega) ht
    have c1 := col_g nv cl x (4 + nv + 4 * j) j 1 t (by omega) (by omega) (by omega) ht
    have c2 := col_g nv cl x (5 + nv + 4 * j) j 2 t (by omega) (by omega) (by omega) ht
    have c3 := col_g nv cl x (6 + nv + 4 * j) j 3 t (by omega) (by omega) (by omega) ht
    have ca := col_b nv cl x t.1 ha
    have cb := col_b nv cl x t.2.1 hb
    have cd := col_b nv cl x t.2.2 hd
    rcases H with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [c0, cb]; exact Ne.symm G0
    · rw [c0, cd]; exact Ne.symm G1
    · rw [c1, ca]; exact Ne.symm G2
    · rw [c1, cd]; exact Ne.symm G3
    · rw [c2, ca]; exact Ne.symm G4
    · rw [c2, cb]; exact Ne.symm G5
    · rw [c3, ca]; exact Ne.symm G6
    · rw [c3, cb]; exact Ne.symm G7
    · rw [c0, c1]; exact G8
    · rw [c0, c3]; exact G9
    · rw [c1, c2]; exact G10

end PEqualNP.Outside.L_lib_25340_aux

theorem PEqualNP.Outside.L_lib_25340 :
∀ (nv : ℕ) (cl : List (ℕ × ℕ × ℕ)) (m : ℕ),
  (∀ t ∈ cl, t.1 < 3 + nv ∧ t.2.1 < 3 + nv ∧ t.2.2 < 3 + nv ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) →
  let n : ℕ := 3 + nv + 4 * cl.length;
  let e : ℕ → ℕ → Prop := fun u v =>
    (u < v ∧ v < 3) ∨
    (∃ j : ℕ, ∃ t : ℕ × ℕ × ℕ, cl[j]? = some t ∧
      ((u = t.2.1 ∧ v = 3 + nv + 4 * j) ∨ (u = t.2.2 ∧ v = 3 + nv + 4 * j) ∨ (u = t.1 ∧ v = 4 + nv + 4 * j) ∨ (u = t.2.2 ∧ v = 4 + nv + 4 * j) ∨ (u = t.1 ∧ v = 5 + nv + 4 * j) ∨ (u = t.2.1 ∧ v = 5 + nv + 4 * j) ∨ (u = t.1 ∧ v = 6 + nv + 4 * j) ∨ (u = t.2.1 ∧ v = 6 + nv + 4 * j) ∨ (u = 3 + nv + 4 * j ∧ v = 4 + nv + 4 * j) ∨ (u = 3 + nv + 4 * j ∧ v = 6 + nv + 4 * j) ∨ (u = 4 + nv + 4 * j ∧ v = 5 + nv + 4 * j)));
  (∀ u v : ℕ, u < n → v < n → (PEqualNP.UniformTemplate.adj m u v = true ↔ (e u v ∨ e v u))) →
  ∀ x : ℕ → ZMod 3, x 0 = 0 → x 1 = 1 → x 2 = 2 → (∀ t ∈ cl, x t.1 + x t.2.1 + x t.2.2 = 0) →
  ∀ j : ℕ, j ≤ cl.length →
    ∃ c : ℕ → ZMod 3, (∀ u : ℕ, u < 3 + nv → c u = x u) ∧
      ∀ u v : ℕ, u < 3 + nv + 4 * j → v < 3 + nv + 4 * j → PEqualNP.UniformTemplate.adj m u v = true → c u ≠ c v := by
  intro nv cl m hcl n e hadj x h0 h1 h2 hsum j hj
  refine ⟨PEqualNP.Outside.L_lib_25340_aux.col nv cl x,
    fun u hu => PEqualNP.Outside.L_lib_25340_aux.col_b nv cl x u hu, ?_⟩
  intro u v hu hv ha
  have hu' : u < n := by show u < 3 + nv + 4 * cl.length; omega
  have hv' : v < n := by show v < 3 + nv + 4 * cl.length; omega
  rcases (hadj u v hu' hv').mp ha with H | H
  · exact PEqualNP.Outside.L_lib_25340_aux.edge_ok nv cl x hcl h0 h1 h2 hsum u v H
  · exact Ne.symm (PEqualNP.Outside.L_lib_25340_aux.edge_ok nv cl x hcl h0 h1 h2 hsum v u H)
