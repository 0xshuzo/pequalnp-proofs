import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2083_aux

theorem fold_id {α : Type} (n : ℕ) (x : α) :
    (List.replicate n (1 : Equiv.Perm α)).foldl
      (fun (v : α) (f : Equiv.Perm α) => f v) x = x := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ, List.foldl_cons, Equiv.Perm.one_apply] using ih

theorem fold_one {α : Type} {n : ℕ} (g : Equiv.Perm α) (b : Fin n) (x : α) :
    (List.ofFn (fun i : Fin n => if i = b then g else 1)).foldl
        (fun (v : α) (f : Equiv.Perm α) => f v) x = g x := by
  induction n generalizing x with
  | zero => exact Fin.elim0 b
  | succ n ih =>
    refine Fin.cases ?_ (fun a => ?_) b
    · rw [List.ofFn_succ]
      simpa only [ite_true, List.foldl_cons, Fin.succ_ne_zero, ite_false, List.ofFn_const]
        using fold_id n (g x)
    · rw [List.ofFn_succ]
      have hz : (0 : Fin (n + 1)) ≠ a.succ := fun h => Fin.succ_ne_zero a h.symm
      simpa only [hz, ite_false, List.foldl_cons, Equiv.Perm.one_apply, Fin.succ_inj]
        using ih a x

def one_at {l : ℕ} {Q : Fin l → Type} (b : Fin l) (x : Q b) (d : (j : Fin l) → Q j)
    (j : Fin l) : Q j :=
  if h : b = j then h ▸ x else d j

theorem one_at_self {l : ℕ} {Q : Fin l → Type} (b : Fin l) (x : Q b) (d : (j : Fin l) → Q j) :
    one_at b x d b = x := by simp [one_at]

theorem one_at_other {l : ℕ} {Q : Fin l → Type} (b : Fin l) (x : Q b) (d : (j : Fin l) → Q j)
    {j : Fin l} (h : j ≠ b) : one_at b x d j = d j := by simp [one_at, Ne.symm h]

def word {Q : Type} (c : Q → ℚ) (v : Finset Q) : ℚ :=
  ∏ a ∈ v, c a

def pairWord {Q : Type} [DecidableEq Q] [Fintype Q]
    (x y : Finset Q → ℚ) : ℚ :=
  ∑ v : Finset Q, (-1 : ℚ)^v.card * x v * y (Finset.univ \ v)

def next {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val+1)%n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem pairWord_eq {Q : Type} [DecidableEq Q] [Fintype Q]
    (L R : Q → ℚ) :
    pairWord (word L) (word R) = ∏ a, (R a - L a) := by
  classical
  rw [Finset.prod_sub, Finset.powerset_univ]
  unfold pairWord word
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem wf_of_no_cycle {X : Type} [Finite X] (rel : X → X → Prop)
    (hc : ∀ (n : ℕ) (f : Fin n → X), 1 < n → Function.Injective f →
      (∀ i : Fin n, rel (f i) (f (next i))) → False)
    (hr : ∀ x, ¬ rel x x) : WellFounded rel := by
  classical
  letI := Fintype.ofFinite X
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨?_⟩
  rintro ⟨f, hf⟩
  let N := Fintype.card X
  let g' := fun i : ℕ => f (N-i)
  have hg' (i : ℕ) (hi : i < N) : rel (g' i) (g' (i+1)) := by
    change rel (f (N-i)) (f (N-(i+1)))
    have he : N-i = (N-(i+1))+1 := by omega
    rw [he]
    exact hf _
  have hb := Fintype.not_injective_of_card_lt (fun i : Fin (N+1) => g' i.val)
    (by simp [N])
  unfold Function.Injective at hb
  push Not at hb
  obtain ⟨i, j, he, hn⟩ := hb
  have hpair : ∃ a b : ℕ, a < b ∧ b ≤ N ∧ g' a = g' b := by
    have hv : i.val ≠ j.val := fun h => hn (Fin.ext h)
    rcases lt_or_gt_of_ne hv with hh | hh
    · exact ⟨i.val, j.val, hh, by omega, he⟩
    · exact ⟨j.val, i.val, hh, by omega, he.symm⟩
  let p := fun n : ℕ => 0 < n ∧ ∃ a, a+n ≤ N ∧ g' (a+n) = g' a
  have hp : ∃ n, p n := by
    obtain ⟨a, b, hab, hb, he⟩ := hpair
    exact ⟨b-a, by omega, a, by omega, by rw [show a+(b-a)=b by omega, he]⟩
  let d := Nat.find hp
  obtain ⟨hd, a, ha, he⟩ := Nat.find_spec hp
  change 0 < d at hd
  change a+d ≤ N at ha
  change g' (a+d) = g' a at he
  have h1 : 1 < d := by
    by_contra hh
    have hd' : d = 1 := by omega
    have hstep := hg' a (by omega)
    rw [hd'] at he
    exact hr (g' a) (he ▸ hstep)
  let g := fun i : Fin d => g' (a+i.val)
  have hi : Function.Injective g := by
    intro i j hij
    by_contra hne
    have hv : i.val ≠ j.val := fun h => hne (Fin.ext h)
    have hless (i j : Fin d) (hij : i.val < j.val) (heq : g i = g j) : False := by
      have hl : j.val-i.val < d := by omega
      have hh : p (j.val - i.val) := by
        refine ⟨by omega, a+i.val, by omega, ?_⟩
        rw [show a+i.val+(j.val-i.val) = a+j.val by omega]
        exact heq.symm
      exact (Nat.not_le_of_lt hl) (Nat.find_min' hp hh)
    rcases lt_or_gt_of_ne hv with h | h
    · exact hless i j h hij
    · exact hless j i h hij.symm
  apply hc d g h1 hi
  intro i
  change rel (g' (a+i.val)) (g' (a+(i.val+1)%d))
  have hstep : rel (g' (a+i.val)) (g' (a+i.val+1)) := hg' (a+i.val) (by omega)
  by_cases h : i.val+1 < d
  · rw [Nat.mod_eq_of_lt h, ← Nat.add_assoc]
    exact hstep
  · have hh : i.val+1 = d := by omega
    rw [hh, Nat.mod_self, Nat.add_zero]
    rw [Nat.add_assoc, hh, he] at hstep
    exact hstep

theorem column_independent {X Y : Type} [Fintype X] [DecidableEq Y] [Fintype Y]
    (v w : X → Finset Y → ℚ) (hw : ∀ x, pairWord (v x) (w x) ≠ 0)
    (hf : WellFounded (fun a b => a ≠ b ∧ pairWord (v a) (w b) ≠ 0)) :
    LinearIndependent ℚ v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg y
  by_contra hy
  let S : Set X := {x | g x ≠ 0}
  obtain ⟨z, hz, hmin⟩ := hf.has_min S ⟨y, hy⟩
  have hpt (u : Finset Y) : (∑ x, g x * v x u) = 0 := by
    have he := congrFun hg u
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using he
  have hsum : (∑ x, g x * pairWord (v x) (w z)) = 0 := by
    simp only [pairWord, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro u _
    calc
      (∑ x, g x * ((-1 : ℚ)^u.card * v x u * w z (Finset.univ \ u))) =
          ((-1 : ℚ)^u.card * w z (Finset.univ \ u)) * (∑ x, g x * v x u) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = 0 := by rw [hpt, mul_zero]
  have hsum' (x : X) (hx : x ≠ z) : g x * pairWord (v x) (w z) = 0 := by
    by_cases h : g x = 0
    · simp [h]
    · by_cases hp : pairWord (v x) (w z) = 0
      · simp [hp]
      · exact (hmin _ h ⟨hx, hp⟩).elim
  rw [Finset.sum_eq_single z (fun x _ h => hsum' x h)
    (fun h => (h (Finset.mem_univ z)).elim)] at hsum
  exact hz ((mul_eq_zero.mp hsum).resolve_right (hw z))

theorem packing {I Q : Type} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]
    (L R : I → Q → Fin 3) (F : I → Finset (Finset Q))
    (diag : ∀ i a, L i a ≠ R i a)
    (cross : ∀ n (i : Fin n → I), 1 < n → Function.Injective i →
      (∀ j : Fin n, ∃ s ∈ F (i j), ∃ u ∈ F (i (next j)),
        ∀ a ∉ s ∪ u, L (i j) a ≠ R (i (next j)) a) → False) :
    (∑ i, (F i).card) ≤ 2 ^ Fintype.card Q := by
  classical
  let X := (i : I) × {s : Finset Q // s ∈ F i}
  let L' : X → Q → Fin 3 := fun x a => if a ∈ x.2.val then R x.1 a else L x.1 a
  let R' : X → Q → Fin 3 := fun x a => if a ∈ x.2.val then L x.1 a else R x.1 a
  let v : X → Finset Q → ℚ := fun x => word (fun a => (L' x a : ℕ))
  let w : X → Finset Q → ℚ := fun x => word (fun a => (R' x a : ℕ))
  let rel := fun x y : X => x ≠ y ∧ pairWord (v x) (w y) ≠ 0
  have hz (x y : X) (hxy : x ≠ y) (hi : x.1 = y.1) :
      pairWord (v x) (w y) = 0 := by
    change pairWord (word _) (word _) = 0
    rw [pairWord_eq]
    have he : ∃ a, L' x a = R' y a := by
      have hs : x.2.val ≠ y.2.val := by
          rcases x with ⟨i, s⟩
          rcases y with ⟨j, u⟩
          change i = j at hi
          subst j
          intro hh
          exact hxy (congrArg (Sigma.mk i) (Subtype.ext hh))
      have hex : ∃ a : Q, ¬(a ∈ x.2.val ↔ a ∈ y.2.val) := by
        by_contra h
        push Not at h
        exact hs (Finset.ext h)
      obtain ⟨a, ha⟩ := hex
      use a
      by_cases hx : a ∈ x.2.val <;> by_cases hy : a ∈ y.2.val
      · exact (ha (by simp [hx, hy])).elim
      · simp [L', R', hx, hy, hi]
      · simp [L', R', hx, hy, hi]
      · exact (ha (by simp [hx, hy])).elim
    obtain ⟨a, ha⟩ := he
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by rw [ha, sub_self])
  have hn (x : X) : pairWord (v x) (w x) ≠ 0 := by
    change pairWord (word _) (word _) ≠ 0
    rw [pairWord_eq]
    apply Finset.prod_ne_zero_iff.mpr
    intro a _
    apply sub_ne_zero.mpr
    have ha : R' x a ≠ L' x a := by
      by_cases hm : a ∈ x.2.val
      · simpa [L', R', hm] using diag x.1 a
      · simpa [L', R', hm] using (diag x.1 a).symm
    intro he
    apply ha
    apply Fin.ext
    exact_mod_cast he
  have hdiff (x y : X) (h : rel x y) : x.1 ≠ y.1 := fun h' =>
    h.2 (hz x y h.1 h')
  have hkeep (x y : X) (h : rel x y) (a : Q) (ha : a ∉ x.2.val ∪ y.2.val) :
      L x.1 a ≠ R y.1 a := by
    intro he
    have hx : a ∉ x.2.val := fun hh => ha (Finset.mem_union_left _ hh)
    have hy : a ∉ y.2.val := fun hh => ha (Finset.mem_union_right _ hh)
    apply h.2
    change pairWord (word _) (word _) = 0
    rw [pairWord_eq]
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    simp [L', R', hx, hy, he]
  have hwf : WellFounded rel := by
    apply wf_of_no_cycle rel
    · intro n x hn _ hx
      let p := fun d : ℕ => 0 < d ∧ ∃ j : ℕ, (x ⟨j%n, Nat.mod_lt _ (by omega)⟩).1 =
        (x ⟨(j+d)%n, Nat.mod_lt _ (by omega)⟩).1
      have hp : ∃ d, p d := by
        refine ⟨n, by omega, 0, ?_⟩
        simp
      let d := Nat.find hp
      have hdn : d ≤ n := Nat.find_min' hp (by refine ⟨by omega, 0, ?_⟩; simp)
      obtain ⟨hd, a, he⟩ := Nat.find_spec hp
      let x' := fun j : ℕ => x ⟨(a+j)%n, Nat.mod_lt _ (by omega)⟩
      have hx' (j : ℕ) : rel (x' j) (x' (j+1)) := by
        have h := hx ⟨(a+j)%n, Nat.mod_lt _ (by omega)⟩
        have ht : ((a+j)%n+1)%n = (a+(j+1))%n := by
          rw [← Nat.add_assoc, Nat.mod_add_mod]
        simpa only [next, ht, x'] using h
      have he' : (x' 0).1 = (x' d).1 := by simpa only [x', Nat.add_zero] using he
      have h2 : 1 < d := by
        by_contra hh
        have hd' : d = 1 := by omega
        have ht := hdiff (x' 0) (x' 1) (hx' 0)
        exact ht (by simpa [hd'] using he')
      let j' : Fin d → I := fun j => (x' j.val).1
      have hji : Function.Injective j' := by
        intro i j h
        by_contra hh
        have hn' : i.val ≠ j.val := fun h' => hh (Fin.ext h')
        have hless (i j : Fin d) (hij : i.val < j.val) (heq : j' i = j' j) : False := by
          have hlt : j.val-i.val < d := by omega
          have htest : p (j.val-i.val) := by
            refine ⟨by omega, a+i.val, ?_⟩
            rw [show a+i.val+(j.val-i.val)=a+j.val by omega]
            exact heq
          exact (Nat.not_le_of_lt hlt) (Nat.find_min' hp htest)
        rcases lt_or_gt_of_ne hn' with hi | hi
        · exact hless i j hi h
        · exact hless j i hi h.symm
      apply cross d j' h2 hji
      intro j
      by_cases hlast : j.val+1 < d
      · have hm : (next j).val = j.val+1 := Nat.mod_eq_of_lt hlast
        refine ⟨(x' j.val).2.val, (x' j.val).2.property,
          (x' (j.val+1)).2.val, ?_, ?_⟩
        · change (x' (j.val+1)).2.val ∈ F (x' (next j).val).1
          rw [hm]
          exact (x' (j.val+1)).2.property
        · intro y hy
          change L (x' j.val).1 y ≠ R (x' (next j).val).1 y
          rw [hm]
          exact hkeep _ _ (hx' j.val) y hy
      · have hdj : j.val+1=d := by omega
        have hm : (next j).val = 0 := by simp [next, hdj]
        refine ⟨(x' j.val).2.val, (x' j.val).2.property, (x' d).2.val, ?_, ?_⟩
        · change (x' d).2.val ∈ F (x' (next j).val).1
          rw [hm, he']
          exact (x' d).2.property
        · intro y hy
          change L (x' j.val).1 y ≠ R (x' (next j).val).1 y
          rw [hm, he']
          have h := hx' j.val
          rw [hdj] at h
          exact hkeep _ _ h y hy
    · intro x hx
      exact hx.1 rfl
  have hl := column_independent v w hn hwf
  simpa [X, Fintype.card_sigma, Fintype.card_coe, Module.finrank_pi, Fintype.card_finset]
    using hl.fintype_card_le_finrank

def smallMasks {Q : Type} [DecidableEq Q] (U : Finset Q) (r : ℕ) : Finset (Finset Q) :=
  (Finset.range (r+1)).biUnion (fun a => U.powersetCard a)

theorem mem_smallMasks {Q : Type} [DecidableEq Q] (U v : Finset Q) (r : ℕ) :
    v ∈ smallMasks U r ↔ v ⊆ U ∧ v.card ≤ r := by
  simp only [smallMasks, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
  constructor
  · rintro ⟨a, ha, hv, rfl⟩
    exact ⟨hv, by omega⟩
  · rintro ⟨hs, hc⟩
    exact ⟨v.card, by omega, hs, rfl⟩

theorem card_smallMasks {Q : Type} [DecidableEq Q] (U : Finset Q) (r : ℕ) :
    (smallMasks U r).card = ∑ a ∈ Finset.range (r+1), U.card.choose a := by
  rw [smallMasks, Finset.card_biUnion]
  · simp only [Finset.card_powersetCard]
  · intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro v ha hb
    exact hab ((Finset.mem_powersetCard.mp ha).2.symm.trans (Finset.mem_powersetCard.mp hb).2)

theorem sphere {I Q : Type} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]
    (A : Finset Q → Prop) (L R : I → Q → Fin 3)
    (diag : ∀ i a, L i a ≠ R i a)
    (cross : ∀ n (i : Fin n → I), 1 < n → Function.Injective i →
      (∀ j : Fin n, ∃ u, A u ∧ ∀ a ∉ u, L (i j) a ≠ R (i (next j)) a) → False)
    (s r : ℕ) (hs : s ≤ Fintype.card Q)
    (hA : ∀ u : Finset Q, u.card ≤ s+2*r → A u) :
    Fintype.card I * (∑ h ∈ Finset.range (r+1), (Fintype.card Q-s).choose h) ≤
      2^(Fintype.card Q-s) := by
  classical
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset Q))
    (by simpa using hs)
  let U := (Finset.univ : Finset Q) \ S
  let t := fun v : Finset U => v.map (Function.Embedding.subtype (fun a : Q => a ∈ U))
  let F := fun _ : I => smallMasks (Finset.univ : Finset U) r
  have cc : Fintype.card U = Fintype.card Q - s := by
    rw [Fintype.card_coe]
    simpa [U, hS] using Finset.card_sdiff_of_subset (Finset.subset_univ S)
  have hcut (n : ℕ) (i : Fin n → I) (hn : 1 < n) (hi : Function.Injective i)
      (h : ∀ j : Fin n, ∃ v ∈ F (i j), ∃ w ∈ F (i (next j)),
        ∀ a : U, a ∉ v ∪ w → L (i j) a.val ≠ R (i (next j)) a.val) : False := by
    apply cross n i hn hi
    intro j
    obtain ⟨v, hv, w, hw, hcol⟩ := h j
    have htv : (t v).card ≤ r := by
      simpa [t] using ((mem_smallMasks _ _ _).mp hv).2
    have htw : (t w).card ≤ r := by
      simpa [t] using ((mem_smallMasks _ _ _).mp hw).2
    have hc : (S ∪ (t v ∪ t w)).card ≤ s + 2*r := by
      have h₁ := Finset.card_union_le S (t v ∪ t w)
      have h₂ := Finset.card_union_le (t v) (t w)
      omega
    refine ⟨S ∪ (t v ∪ t w), hA _ hc, ?_⟩
    intro a ha
    have haU : a ∈ U := Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, fun h => ha (Finset.mem_union_left _ h)⟩
    apply hcol ⟨a, haU⟩
    intro ha'
    apply ha
    rcases Finset.mem_union.mp ha' with h | h
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨_, h, rfl⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨_, h, rfl⟩))
  have hb := packing (fun (i : I) (a : U) => L i a.val)
    (fun (i : I) (a : U) => R i a.val) F (fun i a => diag i a.val) hcut
  have cc' : U.card = Fintype.card Q - s := by simpa only [Fintype.card_coe] using cc
  simpa [F, card_smallMasks, Finset.sum_const, cc, cc'] using hb

end PEqualNP.Outside.L_lib_2083_aux

theorem PEqualNP.Outside.L_lib_2083 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (m l : Nat), 0 < m → 0 < l →
  let I := Fin m
  let B := Fin l
  ∀ q : B → Nat,
    let Q := fun b : B => Fin (q b)
    let Port := (b : B) × (Bool × I × Q b)
    let V := fun n : Nat => Port ⊕ Fin n
    let Edges := fun n : Nat => Finset (V n × V n)
    let Input := B → Equiv.Perm I
    let Loss := (b : B) → I → Finset (Q b)
    let colorable := fun (n : Nat) (E : Edges n) (π : Input) (D : Loss) =>
      ∃ c : V n → Fin 3, (∀ p ∈ E, c p.1 ≠ c p.2) ∧
        ∀ b i a, a ∉ D b i →
          c (Sum.inl ⟨b, false, i, a⟩) ≠ c (Sum.inl ⟨b, true, π b i, a⟩)
    let identityProduct := fun (π : Input) =>
      ∀ i : I, (List.ofFn π).foldl (fun (v : I) (f : Equiv.Perm I) => f v) i = i
    ∀ A : (b : B) → Finset (Q b) → Prop,
      (∀ b, A b ∅) → (∀ b (s u : Finset (Q b)), s ⊆ u → A b u → A b s) →
      let detects := fun (n : Nat) (E : Edges n) =>
        ∀ (π : Input) (D : Loss), (∀ b i, A b (D b i)) →
          (colorable n E π D ↔ identityProduct π)
      (∃ (n : Nat) (E : Edges n), detects n E) →
      ∀ b : B,
        (∀ F : I → Finset (Finset (Q b)),
          (∀ i j : I, i ≠ j → ∀ s ∈ F i, ∀ u ∈ F j, A b (s ∪ u)) →
          Finset.univ.sum (fun i => (F i).card) ≤ 2^(q b)) ∧
        (∀ s r : Nat, s ≤ q b →
          (∀ u : Finset (Q b), u.card ≤ s+2*r → A b u) →
          m * ((Finset.range (r+1)).sum (fun h => (q b - s).choose h)) ≤ 2^(q b-s)) := by
  open PEqualNP.Outside.L_lib_2083_aux in
  intro m l hm hl I B q Q Port V Edges Input Loss colorable identityProduct A hn hd detects hex b
  obtain ⟨n, E, hdet⟩ := hex
  have hunit : identityProduct (fun _ => (1 : Equiv.Perm I)) := by
    intro i
    change (List.ofFn (fun _ : Fin l => (1 : Equiv.Perm I))).foldl
      (fun (v : I) (g : Equiv.Perm I) => g v) i = i
    simpa only [List.ofFn_const] using fold_id l i
  obtain ⟨c, hE, hc⟩ := (hdet (fun _ => (1 : Equiv.Perm I)) (fun _ _ => ∅)
    (fun j _ => hn j)).mpr hunit
  let L := fun (i : I) (a : Q b) => c (Sum.inl ⟨b, false, i, a⟩)
  let R := fun (i : I) (a : Q b) => c (Sum.inl ⟨b, true, i, a⟩)
  have hdiag : ∀ i a, L i a ≠ R i a := fun i a => hc b i a (by simp)
  have hcycle (d : ℕ) (f : Fin d → I) (hh : 1 < d) (hi : Function.Injective f)
      (hc' : ∀ j : Fin d, ∃ u : Finset (Q b), A b u ∧
        ∀ a ∉ u, L (f j) a ≠ R (f (next j)) a) : False := by
    choose U hU hgood using hc'
    let γ := (List.ofFn f).formPerm
    have hnodup : (List.ofFn f).Nodup := by
      apply List.nodup_iff_injective_get.mpr
      intro i j he
      apply Fin.ext
      have ht := hi (show f ⟨i.val, by simpa using i.isLt⟩ = f ⟨j.val, by simpa using j.isLt⟩
        by simpa using he)
      exact congrArg (fun z : Fin d => z.val) ht
    have hγ (j : Fin d) : γ (f j) = f (next j) := by
      have hj : j.val < (List.ofFn f).length := by simpa using j.isLt
      simpa [γ, next] using List.formPerm_apply_getElem (List.ofFn f) hnodup j.val hj
    have hfix {t : I} (ht : ¬∃ j, f j = t) : γ t = t := by
      exact List.formPerm_apply_of_notMem (fun hm => ht (List.mem_ofFn.mp hm))
    let π : Input := fun j' => if j' = b then γ else 1
    let Db : I → Finset (Q b) := fun t => if ht : ∃ j, f j = t then U (Classical.choose ht) else ∅
    let D : Loss := one_at (Q := fun j' => I → Finset (Q j')) b Db (fun _ _ => ∅)
    have hp : ¬ identityProduct π := by
      intro he
      let z : Fin d := ⟨0, by omega⟩
      have h := he (f z)
      change (List.ofFn (fun j' : B => if j' = b then γ else 1)).foldl
        (fun (v : I) (g : Equiv.Perm I) => g v) (f z) = f z at h
      rw [fold_one, hγ] at h
      have h' := congrArg Fin.val (hi h)
      change (0+1)%d = 0 at h'
      rw [Nat.mod_eq_of_lt hh] at h'
      omega
    have hall : ∀ j' t, A j' (D j' t) := by
      intro j' t
      by_cases hj : j' = b
      · subst j'
        change A b (one_at (Q := fun j' => I → Finset (Q j')) b Db (fun _ _ => ∅) b t)
        rw [one_at_self]
        unfold Db
        split_ifs with ht
        · exact hU (Classical.choose ht)
        · exact hn b
      · change A j' (one_at (Q := fun j' => I → Finset (Q j')) b Db (fun _ _ => ∅) j' t)
        rw [one_at_other _ _ _ hj]
        exact hn j'
    apply hp ((hdet π D hall).mp ?_)
    refine ⟨c, hE, ?_⟩
    intro j' t a hmem
    by_cases hj : j' = b
    · subst j'
      change a ∉ one_at (Q := fun j' => I → Finset (Q j')) b Db (fun _ _ => ∅) b t at hmem
      rw [one_at_self] at hmem
      change L t a ≠ R (π b t) a
      have hπ : π b = γ := by simp [π]
      rw [hπ]
      by_cases ht : ∃ j, f j = t
      · rw [← Classical.choose_spec ht, hγ]
        exact hgood (Classical.choose ht) a (by simpa [Db, dite_eq_left ht] using hmem)
      · rw [hfix ht]
        exact hdiag t a
    · have hπ : π j' = 1 := by simp [π, hj]
      rw [hπ, Equiv.Perm.one_apply]
      exact hc j' t a (by simp)
  constructor
  · intro F hF
    have hcross (d : ℕ) (f : Fin d → I) (hn' : 1 < d) (hi : Function.Injective f)
        (hb : ∀ j : Fin d, ∃ s ∈ F (f j), ∃ u ∈ F (f (next j)),
          ∀ a ∉ s ∪ u, L (f j) a ≠ R (f (next j)) a) : False := by
      apply hcycle d f hn' hi
      intro j
      obtain ⟨s, hs, u, hu, hh⟩ := hb j
      have hne : f j ≠ f (next j) := by
        intro he
        have hv := congrArg Fin.val (hi he)
        change j.val = (j.val+1)%d at hv
        by_cases ht : j.val+1 < d
        · rw [Nat.mod_eq_of_lt ht] at hv
          omega
        · have h : j.val+1=d := by omega
          rw [h, Nat.mod_self] at hv
          omega
      let v : Finset (Q b) := s ∪ u
      have hsame : v = (haveI := fun (a a' : Q b) => Classical.propDecidable (a = a'); s ∪ u) := by
        apply Finset.ext
        intro a
        simp [v, Finset.mem_union]
      refine ⟨v, ?_, hh⟩
      rw [hsame]
      exact hF _ _ hne _ hs _ hu
    simpa [Q] using packing L R F hdiag hcross
  · intro s r hs hA
    simpa [I, Q] using sphere (A b) L R hdiag hcycle s r (by simpa [Q] using hs) hA
