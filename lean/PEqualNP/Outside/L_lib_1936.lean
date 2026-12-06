import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1936_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

private abbrev Perm (m : ℕ) := Equiv.Perm (Fin m)
private abbrev Hidden (m : ℕ) := Perm m × (Fin m → Bool)
private abbrev Probe (m : ℕ) := (Fin m → Fin 4) × (Fin m → Fin 4)
private abbrev Label (m q : ℕ) := Fin m → Fin q → Bool

private def fits (a : Fin 4) (v : Bool) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  a = 3 ∨ a = (if v then 1 else 2)

private noncomputable def answer {m : ℕ} (x : Hidden m) (p : Probe m) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ.filter (fun s : Fin m → Bool => ∀ i, fits (p.1 i) (s i) ∧
    fits (p.2 (x.1 i)) (if x.2 i then !(s i) else s i))).card

private noncomputable def gauge {m : ℕ} (p : Probe m) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ.filter (fun i => p.1 i ≠ 3)).card +
    (Finset.univ.filter (fun i => p.2 i ≠ 3)).card

private def separated {m q : ℕ} (d : ℕ) (L : Label m q) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ i k, i ≠ k → d ≤ (Finset.univ.filter (fun j => L i j ≠ L k j)).card

private def protects {m q : ℕ} (d : ℕ) (σ : Perm m) (B : Fin q → Probe m) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (∀ j, gauge (B j) ≤ m) ∧ ∀ x y : Hidden m, x.1 = σ → y.1 ≠ σ →
    d ≤ (Finset.univ.filter (fun j => answer x (B j) % 2 ≠ answer y (B j) % 2)).card

private theorem class_mem {α : Type} {p : α → Prop} {S : Finset α} {x : α} :
    x ∈ @Finset.filter α p (fun a => Classical.propDecidable (p a)) S ↔ x ∈ S ∧ p x :=
  @Finset.mem_filter α p (fun a => Classical.propDecidable (p a)) S x

private def opts (a b : Fin 4) (s : Bool) : Finset Bool :=
  Finset.univ.filter (fun v => (a = 3 ∨ a = if v then 1 else 2) ∧
    (b = 3 ∨ b = if (if s then !v else v) then 1 else 2))

private def pin (a : Fin 4) : ℕ := if a = 3 then 0 else 1

private theorem opts_one : ∀ (a b : Fin 4) (s : Bool),
    ((opts a b s).card = 1 → a ≠ 0 ∧ b ≠ 0 ∧ 1 ≤ pin a + pin b) ∧
      (a ≠ 0 → b ≠ 0 → pin a + pin b = 1 → (opts a b s).card = 1) := by
  decide +kernel

private theorem opts_mem (a b : Fin 4) (s v : Bool) :
    v ∈ opts a b s ↔ fits a v ∧ fits b (if s then !v else v) := by
  cases s <;> cases v <;> simp [opts,fits]

private theorem answer_prod {m : ℕ} (x : Hidden m) (p : Probe m) :
    answer x p = ∏ i : Fin m, (opts (p.1 i) (p.2 (x.1 i)) (x.2 i)).card := by
  classical
  let F (i : Fin m) := opts (p.1 i) (p.2 (x.1 i)) (x.2 i)
  let S : Finset (Fin m → Bool) :=
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    Finset.univ.filter (fun s => ∀ i, fits (p.1 i) (s i) ∧ fits (p.2 (x.1 i)) (if x.2 i then !(s i) else s i))
  have hm (s : Fin m → Bool) : s ∈ S ↔ ∀ i, s i ∈ F i := by
    simp only [S,class_mem,Finset.mem_univ,true_and,F,opts_mem]
    exact forall_congr' fun i => by by_cases h : x.2 i = true <;> simp [h]
  let E : ↥S ≃ ∀ i : Fin m, ↥(F i) :=
    ⟨fun s i => ⟨s.val i,(hm _).mp s.property i⟩,
      fun s => ⟨fun i => (s i).val,(hm _).mpr fun i => (s i).property⟩,
      fun _ => rfl,fun _ => rfl⟩
  change S.card = _
  simpa only [Fintype.card_coe,Fintype.card_pi,F] using Fintype.card_congr E

private theorem odd_prod {m : ℕ} (x : Hidden m) (p : Probe m) :
    answer x p % 2 = 1 ↔ ∀ i, (opts (p.1 i) (p.2 (x.1 i)) (x.2 i)).card = 1 := by
  rw [answer_prod]
  let f (i : Fin m) := (opts (p.1 i) (p.2 (x.1 i)) (x.2 i)).card
  change (∏ i, f i) % 2 = 1 ↔ ∀ i, f i = 1
  constructor
  · intro h i
    have sz := Finset.card_le_univ (s := opts (p.1 i) (p.2 (x.1 i)) (x.2 i))
    have hb : f i ≤ 2 := by simpa [f] using sz
    have eq := Finset.prod_erase_mul Finset.univ f (Finset.mem_univ i)
    rw [←eq,Nat.mul_mod] at h
    by_contra hf
    have hz : f i % 2 = 0 := by omega
    simp [hz] at h
  · intro h
    simp [h]

private theorem gauge_sum {m : ℕ} (p : Probe m) (π : Perm m) :
    gauge p = ∑ i, (pin (p.1 i) + pin (p.2 (π i))) := by
  classical
  let count (f : Fin m → Fin 4) := (Finset.univ.filter (fun i => f i ≠ 3)).card
  have hc (f : Fin m → Fin 4) : count f = ∑ i, pin (f i) := by
    have hp (i : Fin m) : pin (f i) = if f i ≠ 3 then 1 else 0 := by
      by_cases he : f i = 3 <;> simp [pin,he]
    simp only [hp]
    rw [←Finset.sum_filter]
    simp [count]
  have he : gauge p = count p.1 + count p.2 := by
    unfold gauge count
    congr 2 <;> ext i <;> simp
  rw [he,hc,hc,Finset.sum_add_distrib,Equiv.sum_comp π (fun i => pin (p.2 i))]

private theorem pin_iff (a b : Fin 4) : pin a + pin b = 1 ↔ (a ≠ 3 ↔ b = 3) := by
  by_cases h : a = 3 <;> by_cases h' : b = 3 <;> simp [pin,h,h']

private theorem parity {m : ℕ} (x : Hidden m) (p : Probe m) (hw : gauge p ≤ m) :
    answer x p % 2 = 1 ↔
      (∀ i, p.1 i ≠ 0 ∧ p.2 i ≠ 0) ∧ ∀ i, p.1 i ≠ 3 ↔ p.2 (x.1 i) = 3 := by
  rw [odd_prod]
  constructor
  · intro h
    have loc (i : Fin m) := (opts_one (p.1 i) (p.2 (x.1 i)) (x.2 i)).1 (h i)
    refine ⟨fun i => ⟨(loc i).1,by simpa using (loc (x.1.symm i)).2.1⟩,fun i => ?_⟩
    apply (pin_iff _ _).mp
    by_contra hn
    let f (i : Fin m) := pin (p.1 i) + pin (p.2 (x.1 i))
    have hl : 1 < f i := by
      change f i ≠ 1 at hn
      have h' : 1 ≤ f i := (loc i).2.2
      omega
    have hs : (∑ j : Fin m, (1:ℕ)) < ∑ j, f j :=
      Finset.sum_lt_sum (fun j _ => (loc j).2.2) ⟨i,Finset.mem_univ i,hl⟩
    change _ < ∑ j, (pin (p.1 j) + pin (p.2 (x.1 j))) at hs
    rw [←gauge_sum p x.1] at hs
    simp at hs
    omega
  · rintro ⟨hv,h⟩ i
    exact (opts_one _ _ _).2 (hv i).1 (hv (x.1 i)).2 ((pin_iff _ _).mpr (h i))

private theorem necessity {m q d : ℕ} (σ : Perm m) (B : Fin q → Probe m) (hB : protects d σ B) :
    ∃ L : Label m q, separated d L := by
  classical
  let L : Label m q := fun i j => decide ((B j).1 i ≠ 3)
  refine ⟨L,fun i k hik => ?_⟩
  let τ := (Equiv.swap i k).trans σ
  have hNe : τ ≠ σ := by
    intro he
    have he' : τ i = σ i := congrArg (fun e : Perm m => e i) he
    have hh : σ k = σ i := by simpa [τ] using he'
    exact hik (σ.injective hh.symm)
  obtain ⟨hw,hs⟩ := hB
  apply (hs (σ,fun _ => false) (τ,fun _ => false) rfl hNe).trans
  apply Finset.card_le_card
  intro j hj
  obtain ⟨_,hA⟩ := class_mem.mp hj
  apply class_mem.mpr
  refine ⟨Finset.mem_univ _,fun he => hA ?_⟩
  let p := B j
  have hIK : p.1 i ≠ 3 ↔ p.1 k ≠ 3 := by
    change decide (p.1 i ≠ 3) = decide (p.1 k ≠ 3) at he
    simpa using Bool.eq_iff_iff.mp he
  have invariance (u : Fin m) : p.1 (Equiv.swap i k u) ≠ 3 ↔ p.1 u ≠ 3 := by
    by_cases hi : u = i
    · subst u; simpa using hIK.symm
    by_cases hk : u = k
    · subst u; simpa using hIK
    rw [Equiv.swap_apply_of_ne_of_ne hi hk]
  have hp :
      answer (σ,fun _ => false) p % 2 = 1 ↔ answer (τ,fun _ => false) p % 2 = 1 := by
    rw [parity _ _ (hw j),parity _ _ (hw j)]
    refine and_congr_right fun _ => ⟨fun h u => ?_,fun h u => ?_⟩
    · exact (invariance u).symm.trans (h (Equiv.swap i k u))
    · have hh := (invariance (Equiv.swap i k u)).trans (h (Equiv.swap i k u))
      simpa [τ] using hh
  change answer (σ,fun _ => false) p % 2 = answer (τ,fun _ => false) p % 2
  have hL := Nat.mod_lt (answer (σ,fun _ => false) p) (by decide : 0 < 2)
  have hR := Nat.mod_lt (answer (τ,fun _ => false) p) (by decide : 0 < 2)
  omega

private def token (b : Bool) : Fin 4 := if b then 1 else 3

private theorem tok : ∀ b : Bool, token b ≠ 0 ∧
    (token b ≠ 3 ↔ b = true) ∧ (token b = 3 ↔ b = false) ∧
    (token b).val.testBit 0 = true ∧ (token b).val.testBit 1 = !b := by decide +kernel

private def probes {m q : ℕ} (L : Label m q) (σ : Perm m) (j : Fin q) : Probe m :=
  (fun i => token (L i j),fun i => token (!(L (σ.symm i) j)))

private theorem probes_gauge {m q : ℕ} (L : Label m q) (σ : Perm m) (j : Fin q) :
    gauge (probes L σ j) = m := by
  rw [gauge_sum _ σ]
  have h (i : Fin m) : pin ((probes L σ j).1 i) + pin ((probes L σ j).2 (σ i)) = 1 := by
    simp only [probes,Equiv.symm_apply_apply]
    cases L i j <;> decide
  simp [h]

private theorem reply_iff {m q : ℕ} (L : Label m q) (σ : Perm m) (j : Fin q) (x : Hidden m) :
    answer x (probes L σ j) % 2 = 1 ↔ ∀ i, L i j = L (σ.symm (x.1 i)) j := by
  rw [parity _ _ (probes_gauge L σ j).le]
  have valid (i : Fin m) : (probes L σ j).1 i ≠ 0 ∧ (probes L σ j).2 i ≠ 0 :=
    ⟨(tok _).1,(tok _).1⟩
  rw [and_iff_right valid]
  apply forall_congr'
  intro i
  change (token (L i j) ≠ 3 ↔ token (!(L (σ.symm (x.1 i)) j)) = 3) ↔ _
  rw [(tok (L i j)).2.1,(tok (!(L (σ.symm (x.1 i)) j))).2.2.1]
  cases L i j <;> cases L (σ.symm (x.1 i)) j <;> decide

private theorem reply_correct {m q : ℕ} (L : Label m q) (σ : Perm m) (j : Fin q) (s : Fin m → Bool) :
    answer (σ,s) (probes L σ j) % 2 = 1 := by
  rw [reply_iff]
  simp

private theorem sufficient {m q d : ℕ} {L : Label m q} (hL : separated d L) (σ : Perm m) :
    protects d σ (probes L σ) := by
  refine ⟨fun j => (probes_gauge L σ j).le,?_⟩
  rintro ⟨π,s⟩ ⟨τ,t⟩ hπ hτ
  change π = σ at hπ
  subst π
  obtain ⟨i,hi⟩ : ∃ i, τ i ≠ σ i := by
    by_contra! h
    exact hτ (Equiv.ext h)
  let k := σ.symm (τ i)
  have hik : i ≠ k := fun h => hi (by simpa [k] using (congrArg σ h).symm)
  apply (hL i k hik).trans
  apply Finset.card_le_card
  intro j hj
  have hj' := (class_mem.mp hj).2
  exact class_mem.mpr ⟨Finset.mem_univ _,fun he => hj'
    ((reply_iff L σ j (τ,t)).mp (he.symm.trans (reply_correct L σ j s)) i)⟩

private def tape {α : Type} (step : List α → Gate → α) (r : List α) (G : List Gate) :=
  G.foldl (fun w g => w ++ [step w g]) r

private theorem tape_len {α : Type} (step : List α → Gate → α) (r : List α) (G : List Gate) :
    (tape step r G).length = r.length+G.length := by
  induction G generalizing r with
  | nil => simp [tape]
  | cons g G ih =>
    change (tape step (r++[step r g]) G).length = _
    rw [ih]
    simp [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

private theorem tape_app {α : Type} (step : List α → Gate → α) (r : List α) (G E : List Gate) :
    tape step r (G++E) = tape step (tape step r G) E := by simp [tape,List.foldl_append]

private theorem tape_pref {α : Type} (step : List α → Gate → α) (G : List Gate) (r : List α) :
    r <+: tape step r G := by
  induction G generalizing r with
  | nil => exact List.prefix_rfl
  | cons g G ih =>
    exact (show r <+: r++[step r g] from ⟨_,rfl⟩).trans (ih (r++[step r g]))

private theorem tape_read {α : Type} (step : List α → Gate → α) (r : List α) (G E : List Gate)
    (i : ℕ) (hi : i < r.length+G.length) (d : α) :
    (tape step r (G++E)).getD i d = (tape step r G).getD i d := by
  obtain ⟨B,hB⟩ := tape_pref step E (tape step r G)
  rw [tape_app,←hB,List.getD_append _ _ _ _ (by rw [tape_len]; exact hi)]

private theorem tape_last {α : Type} (step : List α → Gate → α) (r : List α) (G : List Gate)
    (g : Gate) (d : α) : (tape step r (G++[g])).getD (r.length+G.length) d = step (tape step r G) g := by
  rw [tape_app,←tape_len step r G]
  change ((tape step r G)++[_]).getD _ d = _
  rw [List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
  rfl

private def valStep (r : List Bool) (g : Gate) := g.op.eval (g.inputs.map fun i => r.getD i false)
private def depStep (r : List ℕ) (g : Gate) := (g.inputs.map fun i => r.getD i 0).foldr max 0 + 1

private def legal (n : ℕ) (G : List Gate) :=
  (∀ g ∈ G, g.op = .or ∧ g.inputs.length = 2) ∧ ReadsBack n (⟨G,0⟩ : Circuit)

private def added (n : ℕ) (G H : List Gate) (s : ℕ) :=
  ∃ E : List Gate, H=G++E ∧ legal (n+G.length) E ∧ E.length ≤ s

private theorem legal_app {n : ℕ} {G E : List Gate} (hG : legal n G) (hE : legal (n+G.length) E) :
    legal n (G++E) := by
  constructor
  · intro g hg
    exact (List.mem_append.mp hg).elim (hG.1 g) (hE.1 g)
  · intro j hj i hi
    change j < (G++E).length at hj
    change i ∈ ((G++E).getD j ⟨.or,[]⟩).inputs at hi
    by_cases h : j < G.length
    · rw [List.getD_append _ _ _ _ h] at hi
      exact hG.2 j h i hi
    · rw [List.getD_append_right _ _ _ _ (le_of_not_gt h)] at hi
      simp only [List.length_append] at hj
      have hb := hE.2 (j-G.length) (by change j-G.length < E.length; omega) i hi
      omega

private theorem extends_self (n : ℕ) (G : List Gate) (s : ℕ) : added n G G s :=
  ⟨[],by simp,by simp [legal,ReadsBack],by simp⟩

private theorem extends_trans {n a b : ℕ} {G H J : List Gate}
    (h : added n G H a) (h' : added n H J b) : added n G J (a+b) := by
  obtain ⟨E,rfl,hG,hA⟩ := h
  obtain ⟨F,rfl,hE,hB⟩ := h'
  refine ⟨E++F,by simp [List.append_assoc],legal_app hG ?_,by simpa using Nat.add_le_add hA hB⟩
  simpa [Nat.add_assoc] using hE

private theorem extends_le {n a b : ℕ} {G H : List Gate} (h : added n G H a) (hab : a ≤ b) :
    added n G H b := by
  obtain ⟨E,hE,hL,hC⟩ := h
  exact ⟨E,hE,hL,hC.trans hab⟩

private noncomputable def entry {m : ℕ} (σ : Perm m) (i j : Fin m) : Bool :=
  @decide (σ i = j) (Classical.propDecidable _)

private noncomputable def rows {m : ℕ} (σ : Perm m) : List (List Bool) :=
  List.ofFn (fun i : Fin m => List.ofFn (entry σ i))

private noncomputable def input {m : ℕ} (σ : Perm m) : List Bool :=
  (rows σ).flatten ++ [false,true]

private def inputs (m : ℕ) := m*m+2

private theorem flat_len {α : Type} (L : List (List α)) (m : ℕ) (hL : ∀ l ∈ L, List.length l = m) :
    L.flatten.length = L.length*m := by
  induction L with
  | nil => simp
  | cons l L ih =>
    rw [List.flatten_cons,List.length_append,hL l (by simp),ih (fun r hr => hL r (by simp [hr])),
      List.length_cons,Nat.succ_mul,Nat.add_comm]

private theorem flat_bit {α : Type} (L : List (List α)) (m i j : ℕ) (d : α)
    (hL : ∀ l ∈ L, List.length l = m) (hi : i < L.length) (hj : j < m) :
    L.flatten.getD (i*m+j) d = (L.getD i []).getD j d := by
  induction L generalizing i with
  | nil => simp at hi
  | cons l L ih =>
    have hl := hL l (by simp)
    cases i with
    | zero =>
      rw [List.flatten_cons,Nat.zero_mul,Nat.zero_add,List.getD_append _ _ _ _ (hl ▸ hj)]
      rfl
    | succ i =>
      have he : (i+1)*m+j-l.length = i*m+j := by rw [Nat.succ_mul,hl]; omega
      rw [List.flatten_cons,List.getD_append_right _ _ _ _ (by rw [hl,Nat.succ_mul]; omega),he]
      exact ih i (fun l hl' => hL l (by simp [hl'])) (by simpa using hi)

private theorem input_len {m : ℕ} (σ : Perm m) : (input σ).length = inputs m := by
  unfold input inputs rows
  rw [List.length_append,flat_len _ m]
  · simp
  · intro l hl
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    simp

private theorem input_bit {m : ℕ} (σ : Perm m) (i j : Fin m) :
    (input σ).getD (i.val*m+j.val) false = decide (σ i = j) := by
  let f (i : Fin m) := List.ofFn (entry σ i)
  have hL (l) (hl : l ∈ List.ofFn f) : List.length l = m := by
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hl
    simp [f]
  have hM : i.val*m+j.val < m*m := by
    have h' := Nat.mul_le_mul_right m (show i.val+1 ≤ m by omega)
    rw [Nat.succ_mul] at h'
    omega
  change ((List.ofFn f).flatten++[false,true]).getD _ false = _
  rw [List.getD_append _ _ _ _ (by rw [flat_len _ m hL,List.length_ofFn]; exact hM)]
  rw [flat_bit _ m i.val j.val false hL (by simpa using i.isLt) j.isLt]
  by_cases he : σ i = j <;> simp [List.getD_eq_getElem?_getD,f,i.isLt,j.isLt,entry,he]

private theorem input_const {m : ℕ} (σ : Perm m) (b : Bool) :
    (input σ).getD (m*m+b.toNat) false = b := by
  unfold input
  have hL : (rows σ).flatten.length = m*m := by
    unfold rows
    rw [flat_len _ m]
    · simp
    · intro l hl
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
      simp
  rw [List.getD_append_right _ _ _ _ (by rw [hL]; omega),hL,Nat.add_sub_cancel_left]
  cases b <;> rfl

private def Tap {m : ℕ} (G : List Gate) (f : Perm m → Bool) (i h : ℕ) :=
  i < inputs m+G.length ∧ (∀ σ, (tape valStep (input σ) G).getD i false = f σ) ∧
    (tape depStep (List.replicate (inputs m) 0) G).getD i 0 ≤ h

private theorem tap_relax {m : ℕ} {G : List Gate} {f : Perm m → Bool} {i h k : ℕ}
    (hp : Tap G f i h) (hk : h ≤ k) : Tap G f i k :=
  ⟨hp.1,hp.2.1,hp.2.2.trans hk⟩

private theorem tap_equal {m : ℕ} {G : List Gate} {f g : Perm m → Bool} {i h : ℕ}
    (hp : Tap G f i h) (hg : ∀ σ, f σ = g σ) : Tap G g i h := funext hg ▸ hp

private theorem tap_moved {m s : ℕ} {G H : List Gate} {f : Perm m → Bool} {i h : ℕ}
    (hG : added (inputs m) G H s) (hp : Tap G f i h) : Tap H f i h := by
  obtain ⟨E,rfl,_,_⟩ := hG
  refine ⟨by simp only [List.length_append]; have := hp.1; omega,fun σ => ?_,?_⟩
  · rw [tape_read valStep (input σ) G E i (by rw [input_len]; exact hp.1)]
    exact hp.2.1 σ
  · rw [tape_read depStep _ G E i (by simpa using hp.1)]
    exact hp.2.2

private theorem input_tap {m : ℕ} (G : List Gate) (f : Perm m → Bool) (i : ℕ)
    (hi : i < inputs m) (hF : ∀ σ, (input σ).getD i false = f σ) : Tap G f i 0 := by
  have base : Tap [] f i 0 := by
    refine ⟨by simpa using hi,hF,?_⟩
    simp [tape,List.getD_eq_getElem?_getD,hi]
  refine ⟨by omega,fun σ => ?_,?_⟩
  · have hh := tape_read valStep (input σ) [] G i (by simpa [input_len] using hi) false
    change (tape valStep (input σ) G).getD i false = (input σ).getD i false at hh
    exact hh.trans (hF σ)
  · have hh := tape_read depStep (List.replicate (inputs m) 0) [] G i (by simpa using hi) 0
    change (tape depStep (List.replicate (inputs m) 0) G).getD i 0 =
      (tape depStep (List.replicate (inputs m) 0) []).getD i 0 at hh
    rw [hh]
    exact base.2.2

private theorem const_tap {m : ℕ} (G : List Gate) (b : Bool) :
    Tap G (fun _ : Perm m => b) (m*m+b.toNat) 0 := by
  apply input_tap
  · unfold inputs
    cases b <;> simp <;> omega
  · exact fun σ => input_const σ b

private def cell {m : ℕ} (i j : Fin m) (σ : Perm m) : Bool := decide (σ i = j)

private theorem cell_tap {m : ℕ} (G : List Gate) (i j : Fin m) :
    Tap G (cell i j) (i.val*m+j.val) 0 := by
  apply input_tap
  · unfold inputs
    have h := Nat.mul_le_mul_right m (show i.val+1 ≤ m by omega)
    rw [Nat.succ_mul] at h
    have := j.isLt
    omega
  · exact fun σ => input_bit σ i j

private theorem append_or {m : ℕ} (G : List Gate) {f g : Perm m → Bool} {i j h : ℕ}
    (hf : Tap G f i h) (hg : Tap G g j h) :
    ∃ E, added (inputs m) G E 1 ∧
      Tap E (fun σ => f σ || g σ) (inputs m+G.length) (h+1) := by
  let a : Gate := ⟨.or,[i,j]⟩
  refine ⟨G++[a],⟨[a],rfl,⟨?_,?_⟩,le_rfl⟩,⟨by simp,fun σ => ?_,?_⟩⟩
  · intro g h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨rfl,rfl⟩
  · intro t ht k hk
    have he : t=0 := by change t < 1 at ht; omega
    subst t
    change k ∈ [i,j] at hk
    rcases List.mem_cons.mp hk with rfl|hk
    · exact hf.1
    · have := List.mem_singleton.mp hk
      subst k
      exact hg.1
  · have hd := tape_last valStep (input σ) G a false
    rw [input_len] at hd
    rw [hd]
    have he : valStep (tape valStep (input σ) G) a =
        ((tape valStep (input σ) G).getD i false || (tape valStep (input σ) G).getD j false) := by
      simp [a,valStep,GateOp.eval]
    rw [he,hf.2.1 σ,hg.2.1 σ]
  · have hd := tape_last depStep (List.replicate (inputs m) 0) G a 0
    rw [List.length_replicate] at hd
    rw [hd]
    simpa [a,depStep] using Nat.succ_le_succ (max_le hf.2.2 hg.2.2)

private def anyOf {m : ℕ} (L : List (Perm m → Bool)) (σ : Perm m) := L.any (fun f => f σ)

private theorem balanced {m : ℕ} (d : ℕ) (G : List Gate) (L : List (Perm m → Bool))
    (hL : L.length ≤ 2^d) (hp : ∀ f ∈ L, ∃ i, Tap G f i 0) :
    ∃ H, added (inputs m) G H (L.length-1) ∧ ∃ i, Tap H (anyOf L) i d := by
  induction d generalizing G L with
  | zero =>
    cases L with
    | nil => exact ⟨G,extends_self ..,m*m,(tap_equal (const_tap G false) (fun _ => rfl))⟩
    | cons f L =>
      have hz : L = [] := by
        have hh : L.length+1 ≤ 1 := hL
        exact List.length_eq_zero_iff.mp (by omega)
      subst L
      obtain ⟨i,hi⟩ := hp f (by simp)
      exact ⟨G,extends_self ..,i,tap_equal hi (fun σ => by simp [anyOf])⟩
  | succ d ih =>
    by_cases h : L.length ≤ 2^d
    · obtain ⟨H,hH,i,hi⟩ := ih G L h hp
      exact ⟨H,hH,i,tap_relax hi (Nat.le_succ d)⟩
    · let A := L.take (2^d)
      let B := L.drop (2^d)
      have he : A++B=L := List.take_append_drop _ _
      have hA : A.length=2^d := by simp [A,Nat.min_eq_left (by omega : 2^d ≤ L.length)]
      have hsum : A.length+B.length=L.length := by simpa using congrArg List.length he
      have hB : B.length ≤ 2^d := by rw [pow_succ] at hL; omega
      have hpos : 0 < (2:ℕ)^d := by positivity
      have take_mem {f : Perm m → Bool} (hf : f ∈ A) : f ∈ L := by
        rw [←he]
        exact List.mem_append_left _ hf
      have drop_mem {f : Perm m → Bool} (hf : f ∈ B) : f ∈ L := by
        rw [←he]
        exact List.mem_append_right _ hf
      obtain ⟨I,hI,i,hi⟩ := ih G A hA.le (fun f hf => hp f (take_mem hf))
      obtain ⟨J,hJ,j,hj⟩ := ih I B hB (fun f hf => by
        obtain ⟨u,hu⟩ := hp f (drop_mem hf)
        exact ⟨u,tap_moved hI hu⟩)
      obtain ⟨H,hH,hT⟩ := append_or J (tap_moved hJ hi) hj
      refine ⟨H,extends_le (extends_trans (extends_trans hI hJ) hH) (by omega),_,tap_equal hT ?_⟩
      intro σ
      simp only [anyOf,←List.any_append,he]

private theorem build_many {m : ℕ} {α : Type} (S : Finset α) (F : α → Perm m → Bool) (G : List Gate)
    (b d : ℕ) (h : ∀ x ∈ S, ∀ I : List Gate, ∃ J, added (inputs m) I J b ∧ ∃ i, Tap J (F x) i d) :
    ∃ H, added (inputs m) G H (S.card*b) ∧ ∀ x ∈ S, ∃ i, Tap H (F x) i d := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨G,extends_self ..,by simp⟩
  | insert a S ha ih =>
    obtain ⟨I,hI,hIS⟩ := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    obtain ⟨J,hJ,j,hT⟩ := h a (Finset.mem_insert_self ..) I
    refine ⟨J,by simpa only [Finset.card_insert_of_notMem ha,Nat.add_mul,one_mul] using extends_trans hI hJ,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ⟨j,hT⟩
    · obtain ⟨i,hi⟩ := hIS x hx
      exact ⟨i,tap_moved hJ hi⟩

private theorem build_column {m q : ℕ} (L : Label m q) (j : Fin q) (k : Fin m) (G : List Gate) :
    ∃ H, added (inputs m) G H (m-1) ∧ ∃ i, Tap H (fun σ => L (σ.symm k) j) i (Nat.clog 2 m) := by
  let F := (List.finRange m).filter (fun i => L i j)
  let R := F.map (fun i => cell i k)
  have hs : R.length ≤ m := by
    simpa [R,F] using List.length_filter_le (fun i : Fin m => L i j) (List.finRange m)
  obtain ⟨H,hH,i,hi⟩ := balanced (Nat.clog 2 m) G R (hs.trans (Nat.le_pow_clog (by decide) m))
    (fun f hf => by obtain ⟨a,_,rfl⟩ := List.mem_map.mp hf; exact ⟨_,cell_tap G a k⟩)
  refine ⟨H,extends_le hH (Nat.sub_le_sub_right hs _),i,tap_equal hi (fun σ => ?_)⟩
  apply Bool.eq_iff_iff.mpr
  change R.any (fun g => g σ) = true ↔ L (σ.symm k) j = true
  rw [List.any_eq_true]
  constructor
  · rintro ⟨g,hg,hv⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
    have hEq : σ a=k := by simpa [cell] using hv
    have e : a=σ.symm k := by simpa using congrArg σ.symm hEq
    have hLa := (List.mem_filter.mp ha).2
    exact e ▸ hLa
  · intro hv
    refine ⟨cell (σ.symm k) k,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨by simp,hv⟩,rfl⟩,by simp [cell]⟩

private theorem construct {m q d : ℕ} (L : Label m q) (hL : separated d L) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∃ (B : Perm m → Fin q → Probe m) (C : Circuit) (tap : Fin q → Bool → Fin m → Fin 2 → ℕ),
      (∀ g ∈ C.gates, g.op = .or ∧ g.inputs.length = 2) ∧ ReadsBack (inputs m) C ∧
      C.output < inputs m+C.size ∧ C.size ≤ q*m*(m-1) ∧
      (∀ j side i h, tap j side i h < inputs m+C.size ∧
        (C.depths (inputs m)).getD (tap j side i h) 0 ≤ Nat.clog 2 m) ∧
      ∀ σ : Perm m, protects d σ (B σ) ∧
        (∀ s j, answer (σ,s) (B σ j) % 2 = 1) ∧
        ∀ j side i h, (C.wires (input σ)).getD (tap j side i h) false =
          (if side then (B σ j).2 i else (B σ j).1 i).val.testBit h.val := by
  classical
  obtain ⟨G,hG,hT⟩ := build_many (Finset.univ : Finset (Fin q × Fin m))
    (fun a σ => L (σ.symm a.2) a.1) [] (m-1) (Nat.clog 2 m)
    (fun z _ I => build_column L z.1 z.2 I)
  have picks (j : Fin q) (i : Fin m) : ∃ r, Tap G (fun σ => L (σ.symm i) j) r (Nat.clog 2 m) :=
    hT (j,i) (Finset.mem_univ _)
  let pick (j : Fin q) (i : Fin m) : ℕ := (picks j i).choose
  let tap (j : Fin q) (s : Bool) (i : Fin m) (h : Fin 2) : ℕ :=
    if h = 0 then m*m+1 else if s then pick j i else m*m+(!(L i j)).toNat
  have T (j : Fin q) (s : Bool) (i : Fin m) (h : Fin 2) :
      Tap G (fun σ => (if s then (probes L σ j).2 i else (probes L σ j).1 i).val.testBit h.val)
        (tap j s i h) (Nat.clog 2 m) := by
    fin_cases h
    · have hh := tap_relax (const_tap G (m:=m) true) (Nat.zero_le (Nat.clog 2 m))
      change Tap G (fun σ => (if s then (probes L σ j).2 i else (probes L σ j).1 i).val.testBit 0)
        (tap j s i 0) _
      have hp : tap j s i 0=m*m+1 := by simp [tap]
      rw [hp]
      apply tap_equal hh
      intro σ
      cases s <;> exact (tok _).2.2.2.1.symm
    · cases s
      · have hh := tap_relax (const_tap (m:=m) G (!(L i j))) (Nat.zero_le (Nat.clog 2 m))
        simpa [tap,probes,(tok _).2.2.2.2] using hh
      · have hh : Tap G (fun σ => L (σ.symm i) j) (pick j i) (Nat.clog 2 m) := (picks j i).choose_spec
        simpa [tap,probes,(tok _).2.2.2.2] using hh
  have hP : legal (inputs m) G ∧ G.length ≤ q*m*(m-1) := by
    obtain ⟨R,hR,hg,hs⟩ := hG
    simp only [List.nil_append] at hR
    subst G
    exact ⟨by simpa using hg,by simpa using hs⟩
  refine ⟨probes L,⟨G,0⟩,tap,hP.1.1,hP.1.2,?_,hP.2,fun j s i h => ⟨(T j s i h).1,(T j s i h).2.2⟩,
    fun σ => ⟨sufficient hL σ,fun s j => reply_correct L σ j s,fun j s i h => ?_⟩⟩
  · change 0 < inputs m+G.length
    unfold inputs
    omega
  · change (tape valStep (input σ) G).getD (tap j s i h) false = _
    cases s
    · simpa using (T j false i h).2.1 σ
    · simpa using (T j true i h).2.1 σ

end PEqualNP.Outside.L_lib_1936_aux

theorem PEqualNP.Outside.L_lib_1936 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (m q d : Nat), 2 ≤ m → 0 < d →
  let I := Fin m
  let Hidden := (Equiv.Perm I) × (I → Bool)
  let Probe := (I → Fin 4) × (I → Fin 4)
  let fits := fun (a : Fin 4) (v : Bool) => a = 3 ∨ a = (if v then 1 else 2)
  let ans := fun (x : Hidden) (probe : Probe) =>
    (Finset.univ.filter (fun s : I → Bool => ∀ i,
      fits (probe.1 i) (s i) ∧ fits (probe.2 (x.1 i)) (if x.2 i then !(s i) else s i))).card
  let width := fun (z : Probe) =>
    (Finset.univ.filter (fun i => z.1 i ≠ 3)).card +
    (Finset.univ.filter (fun i => z.2 i ≠ 3)).card
  let Perm := Equiv.Perm I
  let Code := ∃ labels : I → Fin q → Bool, ∀ i k : I, i ≠ k →
    d ≤ (Finset.univ.filter (fun j => labels i j ≠ labels k j)).card
  let protects := fun (σ : Perm) (bank : Fin q → Probe) =>
    (∀ j, width (bank j) ≤ m) ∧ ∀ x y : Hidden, x.1 = σ → y.1 ≠ σ →
      d ≤ (Finset.univ.filter (fun j => ans x (bank j) % 2 ≠ ans y (bank j) % 2)).card
  (∀ (σ : Perm) (bank : Fin q → Probe), protects σ bank → Code) ∧
  (Code →
    let n := m*m+2
    let input := fun (σ : Perm) =>
      (List.ofFn (fun i : I => List.ofFn (fun k : I => decide (σ i = k)))).flatten ++ [false,true]
    ∃ (bank : Perm → Fin q → Probe) (C : PEqualNP.CircuitLowerBounds.Circuit)
      (tap : Fin q → Bool → I → Fin 2 → Nat),
      (∀ gate ∈ C.gates, gate.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧
        gate.inputs.length = 2) ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack n C ∧ C.output < n+C.size ∧
      C.size ≤ q*m*(m-1) ∧
      (∀ j side i h, tap j side i h < n+C.size ∧
        (C.depths n).getD (tap j side i h) 0 ≤ Nat.clog 2 m) ∧
      ∀ σ : Perm, protects σ (bank σ) ∧
        (∀ (s : I → Bool) j, ans (σ,s) (bank σ j) % 2 = 1) ∧
        ∀ j side i h, (C.wires (input σ)).getD (tap j side i h) false =
          (if side then (bank σ j).2 i else (bank σ j).1 i).val.testBit h.val) := by
  intro m q d hm hd
  constructor
  · exact PEqualNP.Outside.L_lib_1936_aux.necessity
  · rintro ⟨L,hL⟩
    exact PEqualNP.Outside.L_lib_1936_aux.construct L hL
