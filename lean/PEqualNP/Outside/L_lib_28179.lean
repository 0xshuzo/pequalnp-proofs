import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28179

/-- Options for the first required vertex that has no required successor. -/
def options (N : List (List ℕ)) (A B : List ℕ) : Option (List ℕ) :=
  (A.find? fun a => !((N.getD a []).any (fun x => A.contains x))).map
    (fun a => (N.getD a []).filter (fun x => !B.contains x))

/-- A fuel limit returns true, so a false result is a completed obstruction. -/
def search (N : List (List ℕ)) : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, A, B =>
    match options N A B, options N B A with
    | none, none => true
    | some L, none => L.any (fun y => search N fuel (y :: A) B)
    | none, some R => R.any (fun y => search N fuel A (y :: B))
    | some L, some R =>
      if L.length ≤ R.length then L.any (fun y => search N fuel (y :: A) B)
      else R.any (fun y => search N fuel A (y :: B))

def closedWalkSet (N : List (List ℕ)) (P : ℕ → Prop) : Prop :=
  ∀ a, P a → ∃ b ∈ N.getD a [], P b

theorem options_complete {N : List (List ℕ)} {A B L : List ℕ} {P Q : ℕ → Prop}
    (hP : closedWalkSet N P) (hA : ∀ a ∈ A, P a) (hB : ∀ b ∈ B, Q b)
    (hdis : ∀ a, P a → ¬ Q a) (h : options N A B = some L) :
    ∃ y ∈ L, P y := by
  unfold options at h
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨y, hy, hp⟩ := hP a (hA a (List.mem_of_find?_eq_some ha))
  have hb : y ∉ B := fun hb => hdis y hp (hB y hb)
  exact ⟨y, List.mem_filter.mpr ⟨hy, by simpa [List.contains_iff_mem] using hb⟩, hp⟩

theorem search_complete (N : List (List ℕ)) (fuel : ℕ) (A B : List ℕ) (P Q : ℕ → Prop)
    (hP : closedWalkSet N P) (hQ : closedWalkSet N Q)
    (hA : ∀ a ∈ A, P a) (hB : ∀ b ∈ B, Q b) (hdis : ∀ a, P a → ¬ Q a) :
    search N fuel A B = true := by
  induction fuel generalizing A B with
  | zero => rfl
  | succ fuel ih =>
    have hL (L : List ℕ) (h : options N A B = some L) :
        L.any (fun y => search N fuel (y :: A) B) = true := by
      obtain ⟨y, hy, hp⟩ := options_complete hP hA hB hdis h
      exact List.any_eq_true.mpr ⟨y, hy, ih (y :: A) B
        (fun a ha => (List.mem_cons.mp ha).elim (fun he => he.symm ▸ hp) (hA a)) hB⟩
    have hR (R : List ℕ) (h : options N B A = some R) :
        R.any (fun y => search N fuel A (y :: B)) = true := by
      obtain ⟨y, hy, hq⟩ := options_complete hQ hB hA (fun a hq hp => hdis a hp hq) h
      exact List.any_eq_true.mpr ⟨y, hy, ih A (y :: B) hA
        (fun b hb => (List.mem_cons.mp hb).elim (fun he => he.symm ▸ hq) (hB b))⟩
    cases h₁ : options N A B with
    | none =>
      cases h₂ : options N B A with
      | none => simp [search, h₁, h₂]
      | some R => simpa [search, h₁, h₂] using hR R h₂
    | some L =>
      cases h₂ : options N B A with
      | none => simpa [search, h₁, h₂] using hL L h₁
      | some R =>
        simp only [search, h₁, h₂]
        split
        · exact hL L h₁
        · exact hR R h₂

theorem closed_of_walk (N : List (List ℕ)) (p : ℕ → ℕ)
    (h : ∀ i, p (i + 1) ∈ N.getD (p i) []) :
    closedWalkSet N (fun a => ∃ i, p i = a) := by
  rintro _ ⟨i, rfl⟩
  exact ⟨p (i + 1), h i, i + 1, rfl⟩

theorem walks_imply_search (N : List (List ℕ)) (fuel a b : ℕ) (p q : ℕ → ℕ)
    (ha : p 0 = a) (hb : q 0 = b)
    (hnext : ∀ i, p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])
    (hdis : ∀ i j, p i ≠ q j) : search N fuel [a] [b] = true := by
  apply search_complete N fuel [a] [b] (fun v => ∃ i, p i = v) (fun v => ∃ i, q i = v)
    (closed_of_walk N p (fun i => (hnext i).1)) (closed_of_walk N q (fun i => (hnext i).2))
  · intro c hc
    exact ⟨0, ha.trans (List.mem_singleton.mp hc).symm⟩
  · intro c hc
    exact ⟨0, hb.trans (List.mem_singleton.mp hc).symm⟩
  · rintro _ ⟨i, rfl⟩ ⟨j, he⟩
    exact hdis i j he.symm

end PEqualNP.Outside.L_lib_28179

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_28179 :
let N : List (List ℕ) := [[1, 8], [2, 23], [3, 10], [1, 4], [5, 12], [1, 6], [7, 14], [0, 1], [9, 16],
  [1, 10], [11, 18], [3, 12], [13, 20], [5, 14], [15, 22], [7, 8], [10, 17], [9, 18], [12, 19], [11, 20],
  [13, 21], [13, 22], [16, 23], [15, 16]]
¬ (∃ p q : ℕ → ℕ, p 0 = 16 ∧ q 0 = 21 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  intro N
  rintro ⟨p, q, hp, hq, hn, hd⟩
  have h := PEqualNP.Outside.L_lib_28179.walks_imply_search N 22 16 21 p q hp hq hn hd
  have hno : PEqualNP.Outside.L_lib_28179.search N 22 [16] [21] = false := by rfl
  rw [hno] at h
  contradiction
