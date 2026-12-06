import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28373_aux

abbrev Graph := List (List ℕ)
def Closed (N : Graph) (P : ℕ → Prop) : Prop :=
  ∀ w : ℕ, P w → ∃ y, y ∈ N.getD w [] ∧ P y

def WalkPair (N : Graph) (s t : ℕ) : Prop :=
  ∃ p q : ℕ → ℕ, p 0 = s ∧ q 0 = t ∧
    (∀ i : ℕ, p (i+1) ∈ N.getD (p i) [] ∧ q (i+1) ∈ N.getD (q i) []) ∧
    (∀ i j : ℕ, p i ≠ q j)

def Partition (N : Graph) (s t : ℕ) : Prop :=
  ∃ P Q : ℕ → Prop, P s ∧ Q t ∧ Closed N P ∧ Closed N Q ∧ (∀ w, P w → Q w → False)

theorem walkOf {N : Graph} {P : ℕ → Prop} (hc : Closed N P) {s : ℕ} (hs : P s) :
    ∃ p : ℕ → ℕ, p 0 = s ∧ (∀ i, p (i+1) ∈ N.getD (p i) []) ∧ (∀ i, P (p i)) := by
  classical
  choose f hf using hc
  let g (w : {w // P w}) : {w // P w} := ⟨f w w.property, (hf w w.property).2⟩
  let p (i : ℕ) : {w // P w} := (g^[i]) ⟨s, hs⟩
  refine ⟨fun i => (p i).val, rfl, ?_, fun i => (p i).property⟩
  intro i
  change (g^[i+1] ⟨s, hs⟩).val ∈ N.getD (p i).val []
  rw [Function.iterate_succ_apply']
  exact (hf (p i) (p i).property).1

theorem pairs (N : Graph) (s t : ℕ) : WalkPair N s t ↔ Partition N s t := by
  constructor
  · rintro ⟨p, q, hp, hq, hw, hd⟩
    refine ⟨fun w => ∃ i : ℕ, p i = w, fun w => ∃ i : ℕ, q i = w,
      ⟨0, hp⟩, ⟨0, hq⟩, ?_, ?_, ?_⟩
    · rintro w ⟨i, rfl⟩
      exact ⟨p (i+1), (hw i).1, i+1, rfl⟩
    · rintro w ⟨i, rfl⟩
      exact ⟨q (i+1), (hw i).2, i+1, rfl⟩
    · rintro w ⟨i, hi⟩ ⟨j, hj⟩
      exact hd i j (hi.trans hj.symm)
  · rintro ⟨P, Q, hs, ht, hP, hQ, hd⟩
    obtain ⟨p, hp, he, hpp⟩ := walkOf hP hs
    obtain ⟨q, hq, hf, hqq⟩ := walkOf hQ ht
    exact ⟨p, q, hp, hq, fun i => ⟨he i, hf i⟩, fun i j e => hd _ (hpp i) (e.symm ▸ hqq j)⟩

abbrev us (N : Graph) (v : ℕ) := N.getD v []
abbrev degree (N : Graph) (v : ℕ) := (us N v).length
abbrev atIndex (N : Graph) (v i : ℕ) := (us N v).getD i 0

def row (N : Graph) (v i : ℕ) : List ℕ :=
  if i + 3 < degree N v then [atIndex N v (i+1), N.length + i + 1]
  else [atIndex N v (i+1), atIndex N v (i+2)]

def chain (N : Graph) (v : ℕ) : Graph :=
  N.set v [atIndex N v 0, N.length] ++ (List.range (degree N v - 2)).map (row N v)

theorem at_mem (N : Graph) (v : ℕ) {i : ℕ} (hi : i < degree N v) :
    atIndex N v i ∈ us N v := by
  rw [atIndex, List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem _

theorem starts (N : Graph) {v : ℕ} (hv : v < N.length) :
    (chain N v).getD v [] = [atIndex N v 0, N.length] := by
  unfold chain
  rw [List.getD_append _ _ _ _ (by simpa using hv), List.getD_eq_getElem _ _ (by simpa using hv),
    List.getElem_set_self]

theorem stays (N : Graph) {v w : ℕ} (hw : w < N.length) (h : w ≠ v) :
    (chain N v).getD w [] = N.getD w [] := by
  unfold chain
  rw [List.getD_append _ _ _ _ (by simpa using hw), List.getD_eq_getElem _ _ (by simpa using hw),
    List.getElem_set_ne h.symm, List.getD_eq_getElem _ _ hw]

theorem added (N : Graph) {v i : ℕ} (hi : i < degree N v - 2) :
    (chain N v).getD (N.length + i) [] = row N v i := by
  unfold chain
  rw [List.getD_append_right _ _ _ _ (by simp), List.length_set, Nat.add_sub_cancel_left]
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

theorem reaches (N : Graph) (v : ℕ) {P : ℕ → Prop} (H : Closed (chain N v) P)
    {i : ℕ} (hi : i < degree N v - 2) (hp : P (N.length + i)) :
    ∃ y, y ∈ us N v ∧ P y := by
  have loop (k : ℕ) : ∀ i : ℕ, i < degree N v - 2 → degree N v - 2 - i = k →
      P (N.length + i) → ∃ y, y ∈ us N v ∧ P y := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro i hlt hk hp
      obtain ⟨y, hy, hpy⟩ := H _ hp
      rw [added N hlt, row] at hy
      by_cases hb : i + 3 < degree N v
      · rw [ite_eq_left hb] at hy
        rcases (show y = atIndex N v (i+1) ∨ y = N.length + i + 1 by simpa using hy) with h | h
        · exact ⟨y, h ▸ at_mem N v (by omega), hpy⟩
        · exact ih _ (by omega) (i+1) (by omega) rfl (by simpa only [h, Nat.add_assoc] using hpy)
      · rw [ite_eq_right hb] at hy
        rcases (show y = atIndex N v (i+1) ∨ y = atIndex N v (i+2) by simpa using hy) with h | h
        · exact ⟨y, h ▸ at_mem N v (by omega), hpy⟩
        · exact ⟨y, h ▸ at_mem N v (by omega), hpy⟩
  exact loop _ i hi rfl hp

theorem shrink (N : Graph) {v : ℕ}
    (bound : ∀ w < N.length, ∀ y ∈ N.getD w [], y < N.length)
    (hv : v < N.length) (hd : 3 ≤ degree N v) {P : ℕ → Prop} (H : Closed (chain N v) P) :
    Closed N (fun w => w < N.length ∧ P w) := by
  rintro w ⟨hw, hp⟩
  obtain ⟨y, hy, hpy⟩ := H w hp
  by_cases h : w = v
  · subst w
    rw [starts N hv] at hy
    have e : y = atIndex N v 0 ∨ y = N.length := by simpa using hy
    have he : ∃ z, z ∈ us N v ∧ P z := by
      rcases e with e | e
      · exact ⟨y, e ▸ at_mem N v (by omega), hpy⟩
      · exact reaches N v H (i := 0) (by omega) (by simpa [e] using hpy)
    obtain ⟨z, hz, hpz⟩ := he
    exact ⟨z, hz, bound v hv z hz, hpz⟩
  · rw [stays N hw h] at hy
    exact ⟨y, hy, bound w hw y hy, hpy⟩

def widen (N : Graph) (v k : ℕ) (P : ℕ → Prop) (w : ℕ) : Prop :=
  (w < N.length ∧ P w) ∨
  (P v ∧ ∃ i, i < degree N v - 2 ∧ i < k ∧ w = N.length + i)

theorem extend (N : Graph) {v k : ℕ}
    (bound : ∀ w < N.length, ∀ y ∈ N.getD w [], y < N.length)
    (hv : v < N.length) (hd : 3 ≤ degree N v) (hk : k < degree N v)
    {P : ℕ → Prop} (H : Closed N P) (hp : P v → P (atIndex N v k)) :
    Closed (chain N v) (widen N v k P) := by
  have target (hn : P v) : widen N v k P (atIndex N v k) :=
    Or.inl ⟨bound v hv _ (at_mem N v hk), hp hn⟩
  intro w hw
  rcases hw with ⟨hw, hpw⟩ | ⟨hpv, i, hi, hik, rfl⟩
  · by_cases h : w = v
    · subst w
      rw [starts N hv]
      by_cases h0 : k = 0
      · subst k
        exact ⟨_, by simp, target hpw⟩
      · exact ⟨N.length, by simp, Or.inr ⟨hpw, 0, by omega, by omega, by simp⟩⟩
    · obtain ⟨y, hy, hpy⟩ := H w hpw
      exact ⟨y, by rw [stays N hw h]; exact hy, Or.inl ⟨bound w hw y hy, hpy⟩⟩
  · rw [added N hi, row]
    by_cases h1 : k = i+1
    · refine ⟨atIndex N v k, ?_, target hpv⟩
      by_cases hb : i + 3 < degree N v <;> simp [h1, hb]
    · by_cases hb : i + 3 < degree N v
      · refine ⟨N.length + i + 1, by simp [hb], Or.inr ⟨hpv, i+1, by omega, by omega, ?_⟩⟩
        omega
      · have h2 : k = i+2 := by omega
        exact ⟨_, by simp [h2, hb], target hpv⟩

theorem chooseIndex (N : Graph) {v : ℕ} (hd : 3 ≤ degree N v) {P : ℕ → Prop} (H : Closed N P) :
    ∃ k, k < degree N v ∧ (P v → P (atIndex N v k)) := by
  classical
  by_cases h : P v
  · obtain ⟨y, hy, hpy⟩ := H v h
    obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.mp hy
    exact ⟨k, hk, fun _ => by rw [atIndex, List.getD_eq_getElem _ _ hk, e]; exact hpy⟩
  · exact ⟨0, by omega, fun hp => (h hp).elim⟩

theorem result (N : Graph) (v s t : ℕ)
    (bound : ∀ w < N.length, ∀ y ∈ N.getD w [], y < N.length)
    (hv : v < N.length) (hd : 3 ≤ degree N v) (hs : s < N.length) (ht : t < N.length) :
    WalkPair (chain N v) s t ↔ WalkPair N s t := by
  rw [pairs, pairs]
  constructor
  · rintro ⟨P, Q, hp, hq, hP, hQ, hdis⟩
    exact ⟨fun w => w < N.length ∧ P w, fun w => w < N.length ∧ Q w,
      ⟨hs, hp⟩, ⟨ht, hq⟩, shrink N bound hv hd hP, shrink N bound hv hd hQ,
      fun w h₁ h₂ => hdis w h₁.2 h₂.2⟩
  · rintro ⟨P, Q, hp, hq, hP, hQ, hdis⟩
    obtain ⟨a, ha, hpa⟩ := chooseIndex N hd hP
    obtain ⟨b, hb, hqb⟩ := chooseIndex N hd hQ
    refine ⟨widen N v a P, widen N v b Q, Or.inl ⟨hs, hp⟩, Or.inl ⟨ht, hq⟩,
      extend N bound hv hd ha hP hpa, extend N bound hv hd hb hQ hqb, ?_⟩
    intro w h₁ h₂
    rcases h₁ with ⟨hwn, hwP⟩ | ⟨hvP, i, hi, hia, e⟩ <;>
      rcases h₂ with ⟨hwm, hwQ⟩ | ⟨hvQ, j, hj, hjb, f⟩
    · exact hdis _ hwP hwQ
    · omega
    · omega
    · exact hdis _ hvP hvQ

end PEqualNP.Outside.L_lib_28373_aux

theorem PEqualNP.Outside.L_lib_28373 :
    ∀ (N : List (List ℕ)) (v s t : ℕ),
  let n : ℕ := N.length
  let us : List ℕ := N.getD v []
  let d : ℕ := us.length
  let M : List (List ℕ) := N.set v [us.getD 0 0, n] ++
    (List.range (d - 2)).map (fun i =>
      if i + 3 < d then [us.getD (i + 1) 0, n + i + 1] else [us.getD (i + 1) 0, us.getD (i + 2) 0])
  (∀ w : ℕ, w < n → ∀ y : ℕ, y ∈ N.getD w [] → y < n) →
  v < n → 3 ≤ d → s < n → t < n →
  ((∃ p q : ℕ → ℕ, p 0 = s ∧ q 0 = t ∧
     (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
     (∀ i j : ℕ, p i ≠ q j)) ↔
   (∃ p q : ℕ → ℕ, p 0 = s ∧ q 0 = t ∧
     (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
     (∀ i j : ℕ, p i ≠ q j))) := by
  exact PEqualNP.Outside.L_lib_28373_aux.result
