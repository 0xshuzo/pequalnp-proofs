import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28753_aux

def succs (N : List (List ℕ)) (asg : List (ℕ × ℕ)) (v : ℕ) : List ℕ :=
  N.getD v [] ++ (asg.filter (fun x => x.1 == v)).map (fun x => x.2)

def closed (N : List (List ℕ)) (n : ℕ) (asg : List (ℕ × ℕ)) (A : ℕ) : Bool :=
  (List.range n).all (fun v => !A.testBit v || (succs N asg v).any (fun w => A.testBit w))

def good (N : List (List ℕ)) (n a b : ℕ) (asg : List (ℕ × ℕ)) (c : ℕ) : Bool :=
  (c % 2 ^ n).testBit a && (c / 2 ^ n).testBit b && ((c % 2 ^ n) &&& (c / 2 ^ n) == 0) &&
    closed N n asg (c % 2 ^ n) && closed N n asg (c / 2 ^ n)

def run (N : List (List ℕ)) (n a b : ℕ) : ℕ → List (ℕ × ℕ) → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | f + 1, asg, c :: s =>
    if c < n then
      (List.range n).foldl (fun acc w => acc.bind fun s' =>
        if w = c ∨ w ∈ N.getD c [] then some s' else run N n a b f ((c, w) :: asg) s') (some s)
    else if good N n a b asg (c - n) then some s else none

lemma fold_some {α : Type} (g : ℕ → α → Option α) :
    ∀ (l : List ℕ) (init : Option α) (r : α),
      l.foldl (fun acc w => acc.bind (g w)) init = some r →
      ∀ w ∈ l, ∃ s' r', g w s' = some r' := by
  intro l
  induction l with
  | nil => intro _ _ _ w hw; simp at hw
  | cons x l ih =>
    intro init r h w hw
    rw [List.foldl_cons] at h
    rcases List.mem_cons.mp hw with rfl | hw'
    · have hne : init.bind (g w) ≠ none := by
        intro h0
        rw [h0] at h
        have : ∀ l' : List ℕ, l'.foldl (fun acc w => acc.bind (g w)) none = none := by
          intro l'
          induction l' with
          | nil => rfl
          | cons y l' ih' => simpa [List.foldl_cons] using ih'
        rw [this] at h
        simp at h
      obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.mp hne
      obtain ⟨s', _, hs'⟩ := Option.bind_eq_some_iff.mp hr'
      exact ⟨s', r', hs'⟩
    · exact ih _ r h w hw'

def Sep (N : List (List ℕ)) (n a b : ℕ) (ext : ℕ → ℕ) : Prop :=
  ∃ A B : ℕ, A.testBit a = true ∧ B.testBit b = true ∧ A &&& B = 0 ∧
    (∀ v, v < n → A.testBit v = true → ∃ w, (w ∈ N.getD v [] ∨ w = ext v) ∧ A.testBit w = true) ∧
    (∀ v, v < n → B.testBit v = true → ∃ w, (w ∈ N.getD v [] ∨ w = ext v) ∧ B.testBit w = true)

lemma closed_sound (N : List (List ℕ)) (n : ℕ) (ext : ℕ → ℕ) (asg : List (ℕ × ℕ))
    (ha : ∀ x ∈ asg, ext x.1 = x.2) (A : ℕ) (h : closed N n asg A = true) :
    ∀ v, v < n → A.testBit v = true → ∃ w, (w ∈ N.getD v [] ∨ w = ext v) ∧ A.testBit w = true := by
  intro v hv hA
  simp only [closed, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    List.any_eq_true] at h
  rcases h v hv with h1 | ⟨w, hw, hw2⟩
  · rw [hA] at h1; exact Bool.noConfusion h1
  · refine ⟨w, ?_, hw2⟩
    simp only [succs, List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq] at hw
    rcases hw with hw | ⟨x, ⟨hx, hx1⟩, hx2⟩
    · exact Or.inl hw
    · right
      rw [← hx2, ← hx1]
      exact (ha x hx).symm

lemma sound (N : List (List ℕ)) (n a b : ℕ) (ext : ℕ → ℕ)
    (he : ∀ v, v < n → ext v < n ∧ ext v ≠ v ∧ ext v ∉ N.getD v []) :
    ∀ (f : ℕ) (asg : List (ℕ × ℕ)) (s r : List ℕ), (∀ x ∈ asg, ext x.1 = x.2) →
      run N n a b f asg s = some r → Sep N n a b ext := by
  intro f
  induction f with
  | zero => intro asg s r _ h; simp [run] at h
  | succ f ih =>
    intro asg s r ha h
    cases s with
    | nil => simp [run] at h
    | cons c s =>
      simp only [run] at h
      split at h
      · rename_i hc
        obtain ⟨s', r', h1⟩ := fold_some _ _ _ _ h (ext c) (List.mem_range.mpr (he c hc).1)
        rw [if_neg (by
          intro h2
          rcases h2 with h2 | h2
          · exact (he c hc).2.1 h2
          · exact (he c hc).2.2 h2)] at h1
        exact ih _ _ _ (by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | h5
          · rfl
          · exact ha x h5) h1
      · split at h
        · rename_i hg
          simp only [good, Bool.and_eq_true, beq_iff_eq] at hg
          obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hg
          exact ⟨_, _, h1, h2, h3, closed_sound N n ext asg ha _ h4, closed_sound N n ext asg ha _ h5⟩
        · simp at h

lemma walk (M : List (List ℕ)) (S : ℕ → Prop) (a : ℕ) (ha : S a)
    (hS : ∀ v, S v → ∃ w, w ∈ M.getD v [] ∧ S w) :
    ∃ p : ℕ → ℕ, p 0 = a ∧ (∀ i, p (i + 1) ∈ M.getD (p i) []) ∧ ∀ i, S (p i) := by
  classical
  let g : ℕ → ℕ := fun v => if h : S v then Classical.choose (hS v h) else v
  have hg : ∀ v, S v → g v ∈ M.getD v [] ∧ S (g v) := by
    intro v hv
    simp only [g, dif_pos hv]
    exact Classical.choose_spec (hS v hv)
  have hall : ∀ i, S (g^[i] a) := by
    intro i
    induction i with
    | zero => exact ha
    | succ i ih => rw [Function.iterate_succ_apply']; exact (hg _ ih).2
  refine ⟨fun i => g^[i] a, rfl, ?_, hall⟩
  intro i
  show g^[i + 1] a ∈ M.getD (g^[i] a) []
  rw [Function.iterate_succ_apply']
  exact (hg _ (hall i)).1

end PEqualNP.Outside.L_lib_28753_aux

theorem PEqualNP.Outside.L_lib_28753 : (let N : List (List ℕ) := [[1, 5], [2, 7], [3, 8], [4, 9], [0, 10], [1, 6], [1, 2], [2, 3], [3, 4], [0, 4], [0, 1]]
∀ M : List (List ℕ), M.length = 11 →
  (∀ v : ℕ, v < 11 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  intro N M hlen hM
  classical
  have hN2 : ∀ v, v < 11 → (N.getD v []).toFinset.card ≤ 2 := by decide
  have hex : ∀ v, v < 11 → ∃ w, w ∈ M.getD v [] ∧ w ∉ N.getD v [] := by
    intro v hv
    by_contra hcon
    push Not at hcon
    have hsub : (M.getD v []).toFinset ⊆ (N.getD v []).toFinset := by
      intro w hw
      rw [List.mem_toFinset] at hw ⊢
      exact hcon w hw
    have h1 := Finset.card_le_card hsub
    have h2 := (hM v hv).2.2
    have h3 := hN2 v hv
    omega
  let ext : ℕ → ℕ := fun v => if h : v < 11 then Classical.choose (hex v h) else 0
  have hext : ∀ v, v < 11 → ext v ∈ M.getD v [] ∧ ext v ∉ N.getD v [] := by
    intro v hv
    simp only [ext, dif_pos hv]
    exact Classical.choose_spec (hex v hv)
  have key : (PEqualNP.Outside.L_lib_28753_aux.run N 11 1 8 13 [] [8, 1780901, 10, 2859670, 7, 3924110, 3926157, 1797277, 3858605, 3727565, 1, 4186126, 2, 3981330, 3981329, 6, 2051105, 2051105, 9, 3123733, 3115545, 3948578, 0, 3058229, 1854497, 3058229, 3058229, 3058229, 3058229, 1854497, 3058229, 5, 2992725, 2992725, 1920033, 2992725, 2992725, 2992725, 1920033, 2992725, 3948578, 3948578, 3948578, 2051105, 2051105, 2051105, 2051105, 9, 3123733, 3115545, 4145186, 4145186, 4145186, 4145186, 4145186, 4145186, 3981361, 3981393, 3719313, 2933266, 4, 6, 2083857, 2083857, 2083857, 2083857, 2083857, 2083857, 2083857, 5, 1952785, 9, 3123733, 3115545, 3123733, 0, 3058229, 1887249, 3058229, 3058229, 3058229, 3058229, 1887249, 3058229, 2992725, 2861717, 1852433, 1027605, 1952785, 1952785, 1952785, 1952785, 1952785, 9, 3123733, 3115545, 3123733, 0, 3058229, 1887249, 3058229, 3058229, 3058229, 3058229, 1887249, 3058229, 2992725, 2861717, 1852433, 1027605, 1024534, 1885201, 1024534, 1024534, 1024534, 1024534, 1885201, 2059293, 4120621, 3989581, 2, 3981330, 3981329, 6, 2051105, 2051105, 9, 3115545, 3115545, 3948578, 0, 2796213, 1854497, 3050041, 3050041, 3050041, 3050041, 1854497, 3050041, 5, 2984537, 2730709, 1920033, 2984537, 2984537, 2984537, 1920033, 2984537, 3948578, 3948578, 3948578, 2051105, 2051105, 2051105, 2051105, 9, 3115545, 3115545, 4145186, 4145186, 4145186, 4145186, 4145186, 4145186, 3981361, 3981393, 3719313, 2933266, 4, 6, 2083857, 2083857, 2083857, 2083857, 2083857, 2083857, 2083857, 5, 1952785, 9, 3115545, 3115545, 3115545, 0, 2796213, 1887249, 3050041, 3050041, 3050041, 3050041, 1887249, 3050041, 2730709, 2861717, 1852433, 765589, 1952785, 1952785, 1952785, 1952785, 1952785, 9, 3115545, 3115545, 3115545, 0, 2796213, 1887249, 3050041, 3050041, 3050041, 3050041, 1887249, 3050041, 2984537, 2861717, 1852433, 765589, 762518, 1885201, 762518, 762518, 819738, 819738, 1885201, 3138062, 2092045, 2876046, 1830029, 2654746, 2859670, 2859670, 1, 4186126, 3121686, 2059293, 4120621, 3989581, 2, 3981330, 3981329, 6, 2051105, 2051105, 7, 9, 3115545, 1794190, 3948578, 1794190, 1794190, 3948578, 3948578, 3948578, 3926157, 3113498, 3113498, 3113498, 3113498, 3, 4161562, 4163609, 4163609, 4096057, 3965017, 2900002, 2900002, 2900002, 3113498, 2051105, 2051105, 2051105, 2051105, 9, 2853401, 2853401, 4145186, 4145186, 4145186, 4145186, 4145186, 4145186, 3981361, 3981393, 6, 3917969, 3917969, 3917969, 3917969, 4, 5, 3786897, 7, 9, 3115545, 1794190, 1794190, 1794190, 1794190, 2861717, 1794190, 1019417, 3926157, 3893405, 3113498, 3795149, 3113498, 3, 4161562, 4163609, 4163609, 4096057, 3965017, 3909781, 540817, 2845341, 3113498, 3786897, 3786897, 7, 9, 3115545, 1794190, 1794190, 1794190, 1794190, 2861717, 1794190, 1019417, 3926157, 3893405, 3113498, 3113498, 3113498, 3, 4161562, 4163609, 4163609, 4096057, 4032601, 3909781, 540817, 2845341, 3113498, 3786897, 3786897, 3786897, 762518, 1622161, 762518, 762518, 5, 3786897, 7, 9, 3115545, 1794190, 1794190, 1794190, 1794190, 2861717, 1794190, 1019417, 3926157, 3893405, 3113498, 3795149, 3113498, 3, 4161562, 4163609, 4163609, 4096057, 3965017, 3909781, 540817, 2845341, 3113498, 3786897, 3786897, 7, 9, 3115545, 1794190, 1794190, 1794190, 1794190, 2861717, 1794190, 1019417, 3926157, 3893405, 3113498, 3113498, 3113498, 3, 4161562, 4163609, 4163609, 4096057, 4032601, 3909781, 540817, 2845341, 3113498, 3786897, 3786897, 3786897, 1622161, 1622161, 3917969, 3917969, 3917969, 2933266, 4, 6, 2083857, 2083857, 2083857, 2083857, 2083857, 2083857, 2083857, 5, 1952785, 9, 2853401, 2853401, 2853401, 0, 2796213, 1887249, 2787897, 2787897, 1887249, 2787897, 1887249, 2787897, 2730709, 2861717, 1852433, 765589, 1952785, 1952785, 1952785, 1952785, 1952785, 9, 2853401, 2853401, 2853401, 0, 2796213, 1887249, 2787897, 2787897, 1887249, 2787897, 1887249, 2787897, 2722393, 2861717, 1852433, 765589, 762518, 1885201, 762518, 762518, 1885201, 557594, 1885201, 3138062, 2092045, 2654746, 3, 3702810, 3702809, 3702809, 3702841, 3702873, 3909781, 2, 3981330, 3981329, 802850, 3981361, 3981393, 3719313, 803346, 803857, 1813653, 729254, 729254, 729254, 1, 991246, 991270, 991262, 925741, 794701, 10, 2859670, 7, 3924110, 3926157, 1797277, 3858605, 3727565, 786474, 2876046, 1830029, 2654746, 2859670, 2859670, 2, 3981330, 3981329, 6, 2051105, 2051105, 7, 9, 3115545, 1794190, 3948578, 1794190, 1794190, 3948578, 3948578, 3948578, 3926157, 3113498, 3113498, 3113498, 2883618, 3, 4161562, 4163609, 4163609, 4096057, 3965017, 2900002, 2900002, 2900002, 2883618, 2051105, 2051105, 2051105, 2051105, 9, 2853401, 2853401, 4145186, 4145186, 4145186, 4145186, 4145186, 4145186, 3981361, 3981393, 6, 3917969, 3917969, 3917969, 3917969, 7, 2034729, 3926157, 3113498, 3080234, 3080234, 3080234, 2034729, 3080234, 3917969, 3917969, 3917969, 2933266, 4, 6, 2083857, 2083857, 2083857, 2083857, 2083857, 2083857, 2083857, 7, 4130857, 3926157, 3893405, 4130857, 4130857, 4130857, 4130857, 4130857, 762518, 1885201, 762518, 762518, 1885201, 557594, 1885201, 2654746, 3, 3702810, 3702809, 3702809, 3702841, 3702873, 3909781, 2, 3981330, 3981329, 802850, 3981361, 3981393, 3719313, 803346, 803857, 1813653, 991758, 2092045, 1780901, 4, 3877029, 762518, 3877029, 762518, 762518, 3877029, 557594, 2828965]).isSome = true := by
    decide +kernel
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp key
  obtain ⟨A, B, hA, hB, hAB, hcA, hcB⟩ := PEqualNP.Outside.L_lib_28753_aux.sound N 11 1 8 ext (by
    intro v hv
    exact ⟨((hM v hv).2.1 _ (hext v hv).1).1, ((hM v hv).2.1 _ (hext v hv).1).2, (hext v hv).2⟩)
    _ [] _ r (by simp) hr
  have step : ∀ S : ℕ, (∀ v, v < 11 → S.testBit v = true →
      ∃ w, (w ∈ N.getD v [] ∨ w = ext v) ∧ S.testBit w = true) →
      ∀ v, (v < 11 ∧ S.testBit v = true) → ∃ w, w ∈ M.getD v [] ∧ (w < 11 ∧ S.testBit w = true) := by
    intro S hS v hv
    obtain ⟨w, hw, hw2⟩ := hS v hv.1 hv.2
    have hwM : w ∈ M.getD v [] := by
      rcases hw with hw | hw
      · exact (hM v hv.1).1 w hw
      · rw [hw]; exact (hext v hv.1).1
    exact ⟨w, hwM, ((hM v hv.1).2.1 w hwM).1, hw2⟩
  obtain ⟨p, hp0, hp1, hp2⟩ := PEqualNP.Outside.L_lib_28753_aux.walk M (fun v => v < 11 ∧ A.testBit v = true) 1
    ⟨by norm_num, hA⟩ (step A hcA)
  obtain ⟨q, hq0, hq1, hq2⟩ := PEqualNP.Outside.L_lib_28753_aux.walk M (fun v => v < 11 ∧ B.testBit v = true) 8
    ⟨by norm_num, hB⟩ (step B hcB)
  refine ⟨p, q, hp0, hq0, fun i => ⟨hp1 i, hq1 i⟩, ?_⟩
  intro i j hij
  have h1 := (hp2 i).2
  have h2 := (hq2 j).2
  rw [← hij] at h2
  have h3 : (A &&& B).testBit (p i) = true := by
    rw [Nat.testBit_and, h1, h2]; rfl
  rw [hAB] at h3
  simp at h3
