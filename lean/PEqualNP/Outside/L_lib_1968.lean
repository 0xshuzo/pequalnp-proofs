import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1968_aux

abbrev Sites (k : Nat) := Finset (Fin k)
abbrev Row (k : Nat) := Fin k → Bool × Bool
abbrev Probe (k : Nat) := Fin k → Option Bool × Option Bool
abbrev Hist (k n : Nat) := Fin n → Option (Row k)
abbrev Bits (n : Nat) := Fin n → Bool

noncomputable def cost {k : Nat} (u : Probe k) : Nat :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  Finset.univ.sum (fun i : Fin k =>
    (if (u i).1.isSome then 1 else 0) + (if (u i).2.isSome then 1 else 0))

noncomputable def forced {k : Nat} (u : Probe k) : Sites k :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  Finset.univ.filter (fun i => (u i).1 = some true ∧ (u i).2 = some false)

theorem mem_forced {k : Nat} (u : Probe k) (i : Fin k) :
    i ∈ forced u ↔ (u i).1 = some true ∧ (u i).2 = some false := by
  simp [forced]

def fits {k : Nat} (F : Sites k) (u : Probe k) (v : Row k) :=
  ∀ i, ((u i).1 = none ∨ (u i).1 = some (v i).1) ∧
    ((u i).2 = none ∨ (u i).2 = some (v i).2) ∧
    (i ∉ F → ((v i).1 = true → (v i).2 = true))

def allowed {k : Nat} (F : Sites k) (u : Probe k) (o : Option (Row k)) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  if forced u ⊆ F then ∃ v, o = some v ∧ fits F u v else o = none

noncomputable def chk {k : Nat} (F J : Sites k) : Bool :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  decide (J ⊆ F)

theorem forced_cost {k : Nat} (u : Probe k) : 2*(forced u).card ≤ cost u := by
  unfold forced cost
  rw [Finset.card_filter, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : (u i).1 = some true ∧ (u i).2 = some false
  · simp [h]
  · simp [h]

def complete {k : Nat} (u : Probe k) : Row k :=
  fun i => let x := (u i).1.getD false; (x,(u i).2.getD x)

theorem option_respects (o : Option Bool) (b : Bool) :
    o = none ∨ o = some (o.getD b) := by cases o <;> simp

theorem option_imp (x y : Option Bool) (h : ¬(x = some true ∧ y = some false))
    (hx : x.getD false = true) : y.getD (x.getD false) = true := by
  rcases x with _ | x
  · simp at hx
  · cases x
    · simp at hx
    · rcases y with _ | y
      · rfl
      · cases y <;> simp_all

theorem complete_fits {k : Nat} {F : Sites k} {u : Probe k} (h : forced u ⊆ F) :
    fits F u (complete u) := by
  intro i
  refine ⟨option_respects _ _,option_respects _ _,?_⟩
  intro hi hx
  exact option_imp _ _ (fun w => hi (h ((mem_forced u i).mpr w))) hx

theorem reply_of_bool {k : Nat} (F : Sites k) (u : Probe k) (b : Bool) (h : b = chk F (forced u)) :
    allowed F u (if b then some (complete u) else none) := by
  classical
  by_cases hp : forced u ⊆ F
  · have hb : b = true := by simpa [chk,hp] using h
    unfold allowed
    rw [ite_eq_left hp]
    exact ⟨_, by simp [hb], complete_fits hp⟩
  · have hb : b = false := by simpa [chk,hp] using h
    simp [allowed,hp,hb]

theorem bool_of_reply {k : Nat} {F : Sites k} {u : Probe k} {o : Option (Row k)}
    (h : allowed F u o) : o.isSome = chk F (forced u) := by
  classical
  by_cases hp : forced u ⊆ F
  · have hf : ∃ v, o = some v ∧ fits F u v := by simpa [allowed,hp] using h
    obtain ⟨v,rfl,_⟩ := hf
    simp [chk,hp]
  · have hf : o = none := by simpa [allowed,hp] using h
    simp [chk,hp,hf]

def poolProbe {k : Nat} (J : Sites k) : Probe k :=
  fun i => if i ∈ J then (some true,some false) else (none,none)

theorem pool_forced {k : Nat} (J : Sites k) : forced (poolProbe J) = J := by
  ext i
  rw [mem_forced]
  by_cases h : i ∈ J <;> simp [poolProbe,h]

theorem pool_cost {k : Nat} (J : Sites k) : cost (poolProbe J) = 2*J.card := by
  unfold cost
  calc
    _ = ∑ i : Fin k, if i ∈ J then 2 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i ∈ J <;> simp [poolProbe,h]
    _ = ∑ i ∈ J, (2 : Nat) := by
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp
    _ = _ := by simp [Nat.mul_comm]

def play {k n : Nat} (f : Fin n → Hist k n → Probe k) (t : Bits n) : Nat → Hist k n
  | 0 => fun _ => none
  | s+1 => if hs : s < n then
      Function.update (play f t s) ⟨s,hs⟩
        (if t ⟨s,hs⟩ then some (complete (f ⟨s,hs⟩ (play f t s))) else none)
    else play f t s

theorem play_inputs {k n : Nat} (f : Fin n → Hist k n → Probe k) (t u : Bits n)
    (s : Nat) (h : ∀ i : Fin n, i.val < s → t i = u i) : play f t s = play f u s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have he := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    by_cases hs : s < n
    · have ht := h ⟨s,hs⟩ (Nat.lt_succ_self _)
      simp [play,hs,he,ht]
    · simp [play,hs,he]

theorem stable {k n : Nat} (f : Fin n → Hist k n → Probe k) (t : Bits n)
    (j : Fin n) (s : Nat) (hj : j.val < s) (d : Nat) : play f t (s+d) j = play f t s j := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.add_succ]
    by_cases hs : s+d < n
    · have hne : j ≠ (⟨s+d,hs⟩ : Fin n) := by
        intro he
        have hv := congrArg Fin.val he
        simp at hv
        omega
      simp [play,hs,Function.update_of_ne hne,ih]
    · simp [play,hs,ih]

theorem given_at {k n : Nat} (f : Fin n → Hist k n → Probe k) (t : Bits n) (i : Fin n) :
    play f t n i = if t i then some (complete (f i (play f t i.val))) else none := by
  have h := stable f t i (i.val+1) (by omega) (n-(i.val+1))
  rw [Nat.add_sub_of_le (Nat.succ_le_of_lt i.isLt)] at h
  rw [h]
  simp [play,i.isLt]

def causal {n : Nat} {A B : Type} (fixed : Bool) (f : Fin n → (Fin n → A) → B) :=
  ∀ i s t, (fixed = true ∨ ∀ j : Fin n, j < i → s j = t j) → f i s = f i t

def rich {k n m : Nat} (b : Nat) (H : Finset (Sites k))
    (goal : Sites k → Fin m → Prop) (fixed : Bool) :=
  ∃ (f : Fin n → Hist k n → Probe k) (g : Hist k n → Fin m),
    (∀ i t, cost (f i t) ≤ b) ∧ causal fixed f ∧
    ∀ F ∈ H, ∀ t : Hist k n, (∀ i, allowed F (f i t) (t i)) → goal F (g t)

def binary {k n m : Nat} (b : Nat) (H : Finset (Sites k))
    (goal : Sites k → Fin m → Prop) (fixed : Bool) :=
  ∃ (f : Fin n → Bits n → Sites k) (g : Bits n → Fin m),
    (∀ i t, 2*(f i t).card ≤ b) ∧ causal fixed f ∧
    ∀ F ∈ H, ∀ t : Bits n, (∀ i, t i = chk F (f i t)) → goal F (g t)

theorem solve {k n m : Nat} (b : Nat) (H : Finset (Sites k))
    (goal : Sites k → Fin m → Prop) (fixed : Bool) :
    rich (n:=n) b H goal fixed ↔ binary (n:=n) b H goal fixed := by
  classical
  constructor
  · rintro ⟨f,g,hc,hca,hg⟩
    let f' (i : Fin n) (t : Bits n) := forced (f i (play f t i.val))
    refine ⟨f',fun t => g (play f t n),fun i t => (forced_cost _).trans (hc i _),?_,?_⟩
    · intro i s t h
      rcases h with h | h
      · exact congrArg forced (hca i _ _ (Or.inl h))
      · exact congrArg (fun x => forced (f i x))
          (play_inputs f s t i.val (fun j hj => h j hj))
    · intro F hF t ht
      apply hg F hF (play f t n)
      intro i
      have hf : f i (play f t n) = f i (play f t i.val) := by
        apply hca i _ _ (Or.inr ?_)
        intro j hj
        have he := stable f t j i.val hj (n-i.val)
        rw [Nat.add_sub_of_le i.isLt.le] at he
        exact he
      rw [hf,given_at]
      exact reply_of_bool _ _ _ (ht i)
  · rintro ⟨f,g,hc,hca,hg⟩
    let flags (t : Hist k n) : Bits n := fun i => (t i).isSome
    let f' (i : Fin n) (t : Hist k n) := poolProbe (f i (flags t))
    refine ⟨f',fun t => g (flags t),fun i t => (pool_cost _).trans_le (hc i _),?_,?_⟩
    · intro i s t h
      apply congrArg poolProbe
      apply hca i _ _
      rcases h with h|h
      · exact Or.inl h
      · exact Or.inr (fun j hj => congrArg Option.isSome (h j hj))
    · intro F hF t ht
      apply hg F hF (flags t)
      intro i
      have eq := bool_of_reply (ht i)
      change (flags t) i = chk F (forced (poolProbe (f i (flags t)))) at eq
      rwa [pool_forced] at eq

end PEqualNP.Outside.L_lib_1968_aux

theorem PEqualNP.Outside.L_lib_1968 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k b n m : Nat,
let I := Fin k
  let Sites := Finset I
  let Row := I → Bool × Bool
  let Probe := I → (Option Bool × Option Bool)
  let Hist := Fin n → Option Row
  let Bits := Fin n → Bool
  let cost : Probe → Nat := fun u => Finset.univ.sum (fun i : I =>
  (if (u i).1.isSome then 1 else 0) + (if (u i).2.isSome then 1 else 0))
  let forced := fun u : Probe => (Finset.univ : Sites).filter (fun i =>
  (u i).1 = some true ∧ (u i).2 = some false)
  let fits := fun (F : Sites) (u : Probe) (v : Row) => ∀ i,
  ((u i).1 = none ∨ (u i).1 = some (v i).1) ∧
  ((u i).2 = none ∨ (u i).2 = some (v i).2) ∧
  (i ∉ F → ((v i).1 = true → (v i).2 = true))
  let allowed := fun (F : Sites) (u : Probe) (o : Option Row) =>
  if forced u ⊆ F then ∃ v, o = some v ∧ fits F u v else o = none
  ∀ (H : Finset Sites) (goal : Sites → Fin m → Prop) (fixed : Bool),
let rich := ∃ (f : Fin n → Hist → Probe) (g : Hist → Fin m),
  (∀ i t, cost (f i t) ≤ b) ∧
  (∀ (i : Fin n) (s t : Hist),
    (fixed = true ∨ ∀ j : Fin n, j < i → s j = t j) → f i s = f i t) ∧
  ∀ F ∈ H, ∀ t : Hist, (∀ i, allowed F (f i t) (t i)) → goal F (g t)
  let binary := ∃ (f : Fin n → Bits → Sites) (g : Bits → Fin m),
  (∀ i t, 2*(f i t).card ≤ b) ∧
  (∀ (i : Fin n) (s t : Bits),
    (fixed = true ∨ ∀ j : Fin n, j < i → s j = t j) → f i s = f i t) ∧
  ∀ F ∈ H, ∀ t : Bits, (∀ i, t i = decide (f i t ⊆ F)) → goal F (g t)
  rich ↔ binary := by
  intro k b n m
  dsimp only
  intro H goal fixed
  exact PEqualNP.Outside.L_lib_1968_aux.solve b H goal fixed
