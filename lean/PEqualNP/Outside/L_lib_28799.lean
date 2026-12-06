import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28799_aux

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

end PEqualNP.Outside.L_lib_28799_aux

theorem PEqualNP.Outside.L_lib_28799 : (let N : List (List ℕ) := [[3, 5], [2, 3], [0, 3], [4, 7], [1, 2], [4, 6], [3, 4], [4, 8], [2, 9], [2, 4]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  intro N M hlen hM
  classical
  have hN2 : ∀ v, v < 10 → (N.getD v []).toFinset.card ≤ 2 := by decide
  have hex : ∀ v, v < 10 → ∃ w, w ∈ M.getD v [] ∧ w ∉ N.getD v [] := by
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
  let ext : ℕ → ℕ := fun v => if h : v < 10 then Classical.choose (hex v h) else 0
  have hext : ∀ v, v < 10 → ext v ∈ M.getD v [] ∧ ext v ∉ N.getD v [] := by
    intro v hv
    simp only [ext, dif_pos hv]
    exact Classical.choose_spec (hex v hv)
  have key : (PEqualNP.Outside.L_lib_28799_aux.run N 10 0 1 12 [] [6, 948331, 5, 1013803, 9, 0, 1, 2, 121747, 121747, 121747, 121747, 3, 1038355, 75839, 4, 1021987, 1021987, 997435, 956515, 866491, 80699, 498211, 940147, 75839, 252691, 514579, 4, 1021987, 1021987, 997435, 956515, 891043, 7, 907411, 206911, 211771, 206911, 809203, 206911, 383635, 498211, 4, 1021987, 1021987, 997435, 956515, 891043, 8, 629027, 469055, 469055, 629027, 596283, 469055, 469055, 473659, 641431, 100391, 100391, 3, 1034259, 75839, 1034263, 936051, 75839, 772375, 248339, 7, 903315, 206911, 903319, 206911, 805107, 206911, 8, 2, 645523, 645523, 645523, 645523, 3, 1038355, 75839, 1034263, 940147, 75839, 776467, 514579, 383635, 645523, 493607, 469055, 379539, 493607, 493607, 493607, 641431, 1042447, 8, 2, 645523, 645523, 645523, 645523, 3, 1038355, 108575, 4, 1030171, 1021987, 997435, 964699, 899227, 637211, 506395, 108575, 108575, 776467, 514579, 4, 1030171, 1021987, 997435, 964699, 891035, 7, 907411, 239647, 768283, 239647, 239647, 239647, 768283, 506395, 645523, 501791, 501791, 1, 2, 121747, 121747, 121747, 121747, 3, 1038355, 108575, 4, 1030171, 1021987, 997435, 964699, 899227, 637211, 506395, 108575, 108575, 252691, 514579, 4, 1030171, 1021987, 997435, 964699, 891035, 7, 907411, 239647, 768283, 239647, 239647, 239647, 768283, 506395, 4, 1030171, 1021987, 997435, 964699, 891035, 629019, 506395, 641431, 100383, 100383, 3, 1034259, 108575, 1034263, 108575, 108575, 772375, 510483, 7, 903315, 239647, 903319, 239647, 239647, 239647, 379539, 641431, 501791, 501791, 501791, 8, 2, 645523, 645523, 645523, 645523, 3, 1038355, 75839, 4, 1021987, 1021987, 997435, 964699, 866491, 604475, 498211, 43103, 75839, 776467, 514579, 4, 1021987, 1021987, 997435, 964699, 891043, 7, 907411, 206911, 735547, 206911, 174175, 206911, 735547, 498211, 645523, 469055, 469055, 1, 2, 121747, 121747, 121747, 121747, 3, 1038355, 75839, 4, 1021987, 1021987, 997435, 964699, 866491, 604475, 498211, 43103, 75839, 252691, 514579, 4, 1021987, 1021987, 997435, 964699, 891043, 7, 907411, 206911, 735547, 206911, 174175, 206911, 735547, 498211, 4, 1021987, 1021987, 997435, 964699, 891043, 629027, 473659, 641431, 100391, 100391, 3, 1034259, 75839, 1034263, 43103, 75839, 772375, 510483, 7, 903315, 206911, 903319, 206911, 174175, 206911, 379539, 641431, 436319, 469055, 469055, 649615, 780559, 522763, 993343, 993343, 0, 1, 4, 997435, 2, 1021987, 23539, 1021987, 1021987, 1021987, 1021987, 1021987, 997435, 931963, 2, 891043, 23539, 891043, 891043, 3, 1038355, 75839, 866491, 940147, 75839, 866491, 866491, 891043, 891043, 2, 105251, 23539, 105251, 105251, 3, 1038355, 75839, 80699, 940147, 75839, 154483, 416371, 7, 907411, 206911, 211771, 206911, 809203, 206911, 285427, 8, 629027, 469055, 469055, 629027, 596283, 469055, 469055, 473659, 641431, 1017895, 1017895, 1017895, 1017895, 1017895, 1042447, 1026079, 960607, 649615, 780559, 256527, 993343, 993343, 993343, 1009711, 9, 0, 1, 2, 121747, 121747, 121747, 121747, 3, 1038355, 75839, 4, 1021987, 1021987, 997435, 923747, 866491, 80699, 498211, 1005619, 75839, 252691, 514579, 4, 1021987, 1021987, 997435, 923747, 891043, 7, 907411, 206911, 211771, 206911, 874675, 206911, 383635, 498211, 4, 1021987, 1021987, 997435, 923747, 891043, 8, 629027, 469055, 469055, 629027, 596283, 469055, 469055, 473659, 641431, 100391, 100391, 3, 1034259, 75839, 1034263, 1001523, 75839, 772375, 248339, 7, 903315, 206911, 903319, 206911, 870579, 206911, 8, 2, 645523, 645523, 645523, 645523, 3, 1038355, 75839, 1034263, 1005619, 75839, 776467, 514579, 383635, 645523, 493607, 469055, 379539, 493607, 493607, 493607, 641431, 1042447, 8, 2, 645523, 645523, 645523, 645523, 3, 1038355, 108575, 4, 1030171, 1021987, 997435, 964699, 899227, 637211, 506395, 108575, 108575, 776467, 514579, 4, 1030171, 1021987, 997435, 964699, 891035, 7, 907411, 239647, 768283, 239647, 239647, 239647, 768283, 506395, 645523, 501791, 501791, 1, 2, 121747, 121747, 121747, 121747, 3, 1038355, 108575, 4, 1030171, 1021987, 997435, 964699, 899227, 637211, 506395, 108575, 108575, 252691, 514579, 4, 1030171, 1021987, 997435, 964699, 891035, 7, 907411, 239647, 768283, 239647, 239647, 239647, 768283, 506395, 4, 1030171, 1021987, 997435, 964699, 891035, 629019, 506395, 641431, 100383, 100383, 3, 1034259, 108575, 1034263, 108575, 108575, 772375, 510483, 7, 903315, 239647, 903319, 239647, 239647, 239647, 379539, 641431, 501791, 501791, 501791, 8, 2, 645523, 645523, 645523, 645523, 3, 1038355, 75839, 4, 1021987, 1021987, 997435, 964699, 866491, 604475, 498211, 1005619, 75839, 776467, 514579, 4, 1021987, 1021987, 997435, 964699, 891043, 7, 907411, 206911, 735547, 206911, 174175, 206911, 735547, 498211, 645523, 469055, 469055, 1, 2, 121747, 121747, 121747, 121747, 3, 1038355, 75839, 4, 1021987, 1021987, 997435, 964699, 866491, 604475, 498211, 1005619, 75839, 252691, 514579, 4, 1021987, 1021987, 997435, 964699, 891043, 7, 907411, 206911, 735547, 206911, 174175, 206911, 735547, 498211, 4, 1021987, 1021987, 997435, 964699, 891043, 629027, 473659, 641431, 100391, 100391, 3, 1034259, 75839, 1034263, 1001523, 75839, 772375, 510483, 7, 903315, 206911, 903319, 206911, 174175, 206911, 379539, 641431, 436319, 469055, 469055, 649615, 780559, 522763, 993343, 993343, 0, 1, 4, 997435, 2, 1021987, 89011, 1021987, 1021987, 1021987, 1021987, 1021987, 997435, 931963, 2, 891043, 89011, 891043, 891043, 3, 1038355, 75839, 866491, 1005619, 75839, 866491, 866491, 891043, 891043, 2, 105251, 89011, 105251, 105251, 3, 1038355, 75839, 80699, 1005619, 75839, 219955, 481843, 7, 907411, 206911, 211771, 206911, 874675, 206911, 350899, 8, 629027, 469055, 469055, 629027, 596283, 469055, 469055, 473659, 641431, 1017895, 1017895, 1017895, 1017895, 1017895, 1042447, 1026079, 960607, 649615, 780559, 256527, 993343, 993343, 993343, 616879, 747823, 223791, 944239, 948331, 551407, 682351, 158319]).isSome = true := by
    decide +kernel
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp key
  obtain ⟨A, B, hA, hB, hAB, hcA, hcB⟩ := PEqualNP.Outside.L_lib_28799_aux.sound N 10 0 1 ext (by
    intro v hv
    exact ⟨((hM v hv).2.1 _ (hext v hv).1).1, ((hM v hv).2.1 _ (hext v hv).1).2, (hext v hv).2⟩)
    _ [] _ r (by simp) hr
  have step : ∀ S : ℕ, (∀ v, v < 10 → S.testBit v = true →
      ∃ w, (w ∈ N.getD v [] ∨ w = ext v) ∧ S.testBit w = true) →
      ∀ v, (v < 10 ∧ S.testBit v = true) → ∃ w, w ∈ M.getD v [] ∧ (w < 10 ∧ S.testBit w = true) := by
    intro S hS v hv
    obtain ⟨w, hw, hw2⟩ := hS v hv.1 hv.2
    have hwM : w ∈ M.getD v [] := by
      rcases hw with hw | hw
      · exact (hM v hv.1).1 w hw
      · rw [hw]; exact (hext v hv.1).1
    exact ⟨w, hwM, ((hM v hv.1).2.1 w hwM).1, hw2⟩
  obtain ⟨p, hp0, hp1, hp2⟩ := PEqualNP.Outside.L_lib_28799_aux.walk M (fun v => v < 10 ∧ A.testBit v = true) 0
    ⟨by norm_num, hA⟩ (step A hcA)
  obtain ⟨q, hq0, hq1, hq2⟩ := PEqualNP.Outside.L_lib_28799_aux.walk M (fun v => v < 10 ∧ B.testBit v = true) 1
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
