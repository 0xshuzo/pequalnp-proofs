import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24811
open PEqualNP.UniformTemplate

theorem adj_symm (m u v : Nat) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [Nat.min_comm u v, Nat.max_comm u v, bne_comm]

def fA (cx cy : ZMod 3) : ZMod 3 := if cx = cy then cx + 1 else cx
def fB (cx cy : ZMod 3) : ZMod 3 := if cx = cy then cx + 2 else cy
def fD (cx cy cz : ZMod 3) : ZMod 3 := if cx = cy then cx + 1 else cz
def fE (cx cy cz : ZMod 3) : ZMod 3 := if cx = cy then cx + 2 else cz

theorem gadget_ok : ∀ cx cy cz : ZMod 3, cx + cy + cz = 0 →
    fA cx cy ≠ cy ∧ fA cx cy ≠ cz ∧ fA cx cy ≠ fB cx cy ∧ fA cx cy ≠ fE cx cy cz ∧
    fB cx cy ≠ cx ∧ fB cx cy ≠ cz ∧ fB cx cy ≠ fD cx cy cz ∧
    fD cx cy cz ≠ cx ∧ fD cx cy cz ≠ cy ∧ fE cx cy cz ≠ cx ∧ fE cx cy cz ≠ cy := by
  unfold fA fB fD fE
  decide

end PEqualNP.Outside.L_lib_24811

theorem PEqualNP.Outside.L_lib_24811 : (
  ∀ (n m : ℕ) (c : ℕ → ZMod 3) (x y z a b d e : ℕ), x < n → y < n → z < n → a < n → b < n → d < n → e < n →
    a ≠ b → a ≠ d → a ≠ e → b ≠ d → b ≠ e → d ≠ e →
    a ≠ x → a ≠ y → a ≠ z → b ≠ x → b ≠ y → b ≠ z → d ≠ x → d ≠ y → d ≠ z → e ≠ x → e ≠ y → e ≠ z →
    (∀ u : ℕ, u < n → (PEqualNP.UniformTemplate.adj m a u = true ↔ (u = y ∨ u = z ∨ u = b ∨ u = e))) →
    (∀ u : ℕ, u < n → (PEqualNP.UniformTemplate.adj m b u = true ↔ (u = x ∨ u = z ∨ u = a ∨ u = d))) →
    (∀ u : ℕ, u < n → (PEqualNP.UniformTemplate.adj m d u = true ↔ (u = x ∨ u = y ∨ u = b))) →
    (∀ u : ℕ, u < n → (PEqualNP.UniformTemplate.adj m e u = true ↔ (u = x ∨ u = y ∨ u = a))) →
    (∀ u v : ℕ, u < n → v < n → u ≠ a → u ≠ b → u ≠ d → u ≠ e → v ≠ a → v ≠ b → v ≠ d → v ≠ e → PEqualNP.UniformTemplate.adj m u v = true → c u ≠ c v) →
    c x + c y + c z = 0 →
    ∃ c2 : ℕ → ZMod 3, (∀ u : ℕ, u ≠ a → u ≠ b → u ≠ d → u ≠ e → c2 u = c u) ∧
      (∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true → c2 u ≠ c2 v)
  ) := by
  intro n m c x y z a b d e hx hy hz ha hb hd he hab had hae hbd hbe hde hax hay haz hbx hby hbz
    hdx hdy hdz hex hey hez nA nB nD nE hc hsum
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11⟩ :=
    PEqualNP.Outside.L_lib_24811.gadget_ok (c x) (c y) (c z) hsum
  set A := PEqualNP.Outside.L_lib_24811.fA (c x) (c y)
  set B := PEqualNP.Outside.L_lib_24811.fB (c x) (c y)
  set D := PEqualNP.Outside.L_lib_24811.fD (c x) (c y) (c z)
  set E := PEqualNP.Outside.L_lib_24811.fE (c x) (c y) (c z)
  set c2 : ℕ → ZMod 3 := fun u => if u = a then A else if u = b then B else if u = d then D
    else if u = e then E else c u with hc2
  have ea : c2 a = A := by simp [hc2]
  have eb : c2 b = B := by simp [hc2, Ne.symm hab]
  have ed : c2 d = D := by simp [hc2, Ne.symm had, Ne.symm hbd]
  have ee : c2 e = E := by simp [hc2, Ne.symm hae, Ne.symm hbe, Ne.symm hde]
  have ex : c2 x = c x := by simp [hc2, Ne.symm hax, Ne.symm hbx, Ne.symm hdx, Ne.symm hex]
  have ey : c2 y = c y := by simp [hc2, Ne.symm hay, Ne.symm hby, Ne.symm hdy, Ne.symm hey]
  have ez : c2 z = c z := by simp [hc2, Ne.symm haz, Ne.symm hbz, Ne.symm hdz, Ne.symm hez]

  have gad : ∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true →
      (u = a ∨ u = b ∨ u = d ∨ u = e) → c2 u ≠ c2 v := by
    intro u v hu hv huv hG
    rcases hG with rfl | rfl | rfl | rfl
    · rcases (nA v hv).mp huv with rfl | rfl | rfl | rfl
      · rw [ea, ey]; exact k1
      · rw [ea, ez]; exact k2
      · rw [ea, eb]; exact k3
      · rw [ea, ee]; exact k4
    · rcases (nB v hv).mp huv with rfl | rfl | rfl | rfl
      · rw [eb, ex]; exact k5
      · rw [eb, ez]; exact k6
      · rw [eb, ea]; exact Ne.symm k3
      · rw [eb, ed]; exact k7
    · rcases (nD v hv).mp huv with rfl | rfl | rfl
      · rw [ed, ex]; exact k8
      · rw [ed, ey]; exact k9
      · rw [ed, eb]; exact Ne.symm k7
    · rcases (nE v hv).mp huv with rfl | rfl | rfl
      · rw [ee, ex]; exact k10
      · rw [ee, ey]; exact k11
      · rw [ee, ea]; exact Ne.symm k4
  refine ⟨c2, fun u hua hub hud hue => by simp [hc2, hua, hub, hud, hue], ?_⟩
  intro u v hu hv huv
  by_cases hG : u = a ∨ u = b ∨ u = d ∨ u = e
  · exact gad u v hu hv huv hG
  · by_cases hG' : v = a ∨ v = b ∨ v = d ∨ v = e
    · have := gad v u hv hu (by rw [PEqualNP.Outside.L_lib_24811.adj_symm]; exact huv) hG'
      exact Ne.symm this
    · push_neg at hG hG'
      obtain ⟨h1, h2, h3, h4⟩ := hG
      obtain ⟨h5, h6, h7, h8⟩ := hG'
      have eu : c2 u = c u := by simp [hc2, h1, h2, h3, h4]
      have ev : c2 v = c v := by simp [hc2, h5, h6, h7, h8]
      rw [eu, ev]
      exact hc u v hu hv h1 h2 h3 h4 h5 h6 h7 h8 huv

