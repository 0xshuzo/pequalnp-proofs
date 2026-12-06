import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

namespace PEqualNP.Outside.L_lib_1948

abbrev I (m : Nat) := Fin m
abbrev Perm (m : Nat) := Equiv.Perm (I m)
abbrev Hidden (m : Nat) := Perm m × (I m → Bool)
abbrev Probe (m : Nat) := (I m → Fin 4) × (I m → Fin 4)
abbrev Edge (m : Nat) := {e : I m × I m // e.1 < e.2}

variable {m q d : Nat}

def fits (a : Fin 4) (v : Bool) := a = 3 ∨ a = (if v then 1 else 2)

noncomputable def ans (x : Hidden m) (z : Probe m) : Nat := by
  classical
  exact (Finset.univ.filter (fun s : I m → Bool => ∀ i,
    fits (z.1 i) (s i) ∧ fits (z.2 (x.1 i)) (if x.2 i then !(s i) else s i))).card

def width (z : Probe m) :=
  (Finset.univ.filter (fun i => z.1 i ≠ 3)).card + (Finset.univ.filter (fun i => z.2 i ≠ 3)).card

def moved (σ π : Perm m) := Finset.univ.filter (fun i => π i ≠ σ i)

def feasible (σ : Perm m) (q d : Nat) := ∃ bank : Fin q → Probe m,
  (∀ j, width (bank j) ≤ m) ∧ ∀ x y : Hidden m,
    (moved σ x.1).card = 3 → moved σ x.1 = moved σ y.1 → x.1 ≠ y.1 →
    d ≤ (Finset.univ.filter (fun j => ans x (bank j) % 2 ≠ ans y (bank j) % 2)).card

def cover (m q d : Nat) := ∃ w : Edge m → Nat, (∑ e, w e) ≤ q ∧
  ∀ (i j k : I m) (hij : i < j) (hjk : j < k),
    d ≤ w ⟨(i,j),hij⟩ + w ⟨(j,k),hjk⟩ + w ⟨(i,k),lt_trans hij hjk⟩

def slot (a b : Fin 4) (t : Bool) :=
  (Finset.univ.filter (fun s : Bool => (a = 3 ∨ a = (if s then 1 else 2)) ∧
    (b = 3 ∨ b = (if (if t then !s else s) then 1 else 2)))).card

lemma slot_props (a b : Fin 4) (t : Bool) :
    (slot a b t % 2 = 1 → a ≠ 0 ∧ b ≠ 0 ∧ (a = 3 → b ≠ 3)) ∧
    (a ≠ 0 → b ≠ 0 → (a = 3 ↔ b ≠ 3) → slot a b t = 1) := by
  revert a b t
  decide +kernel

lemma prod_ans (x : Hidden m) (z : Probe m) :
    ans x z = ∏ i, slot (z.1 i) (z.2 (x.1 i)) (x.2 i) := by
  classical
  unfold ans slot
  rw [← Fintype.card_piFinset]
  congr 1
  ext s
  simp [Fintype.mem_piFinset, fits]

def valid (z : Probe m) := ∀ i, z.1 i ≠ 0 ∧ z.2 i ≠ 0
def aligned (π : Perm m) (z : Probe m) := ∀ i, z.1 i = 3 ↔ z.2 (π i) ≠ 3

lemma odd_iff (x : Hidden m) (z : Probe m) (hw : width z ≤ m) :
    ans x z % 2 = 1 ↔ valid z ∧ aligned x.1 z := by
  classical
  rw [prod_ans]
  constructor
  · intro h
    have H (i : I m) := slot_props (z.1 i) (z.2 (x.1 i)) (x.2 i)
    have H' (i : I m) : z.1 i ≠ 0 ∧ z.2 (x.1 i) ≠ 0 ∧ (z.1 i = 3 → z.2 (x.1 i) ≠ 3) := by
      apply (H i).1
      by_contra hn
      have he : 2 ∣ slot (z.1 i) (z.2 (x.1 i)) (x.2 i) := by omega
      have := he.trans (Finset.dvd_prod_of_mem (fun j => slot (z.1 j) (z.2 (x.1 j)) (x.2 j)) (Finset.mem_univ i))
      omega
    refine ⟨fun i => ⟨(H' i).1, by simpa using (H' (x.1.symm i)).2.1⟩, ?_⟩
    let A := Finset.univ.filter (fun i => z.1 i = 3)
    let B := Finset.univ.filter (fun i => z.2 (x.1 i) ≠ 3)
    have hab : A ⊆ B := by simpa [A, B, Finset.subset_iff] using fun i => (H' i).2.2
    have hb : B.card = (Finset.univ.filter (fun i => z.2 i ≠ 3)).card :=
      Finset.card_equiv x.1 (by simp [B])
    have ha := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (I m))) (fun i => z.1 i = 3)
    simp only [Finset.card_univ, Fintype.card_fin] at ha
    unfold width at hw
    have ha' : A.card + (Finset.univ.filter (fun i => z.1 i ≠ 3)).card = m := by
      exact ha
    have he : A = B := Finset.eq_of_subset_of_card_le hab (by omega)
    intro i
    simpa [A, B] using Finset.ext_iff.mp he i
  · rintro ⟨hv, ha⟩
    have H i := (slot_props (z.1 i) (z.2 (x.1 i)) (x.2 i)).2 (hv i).1 (hv (x.1 i)).2 (ha i)
    simp [H]

def rot (σ π : Perm m) (a b c : I m) := π a = σ b ∧ π b = σ c ∧ π c = σ a ∧
  ∀ i, i ≠ a → i ≠ b → i ≠ c → π i = σ i

lemma mkrot (σ : Perm m) (a b c : I m) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ π, rot σ π a b c := by
  refine ⟨((Equiv.swap b c).trans (Equiv.swap a b)).trans σ, ?_⟩
  simp [rot, Equiv.swap_apply_def, Ne.symm hac, Ne.symm hbc, *]
  grind

lemma rot_align {σ π : Perm m} {a b c : I m} (h : rot σ π a b c) (z : Probe m) :
    aligned π z ↔
      (z.1 a = 3 ↔ z.2 (σ b) ≠ 3) ∧ (z.1 b = 3 ↔ z.2 (σ c) ≠ 3) ∧
      (z.1 c = 3 ↔ z.2 (σ a) ≠ 3) ∧
      ∀ i, i ≠ a → i ≠ b → i ≠ c → (z.1 i = 3 ↔ z.2 (σ i) ≠ 3) := by
  rcases h with ⟨ha,hb,hc,ho⟩
  unfold aligned
  constructor
  · intro H
    exact ⟨ha ▸ H a,hb ▸ H b,hc ▸ H c,fun i u v w => ho i u v w ▸ H i⟩
  · rintro ⟨A,B,C,O⟩ i
    by_cases u : i = a
    · simpa [u,ha] using A
    by_cases v : i = b
    · simpa [v,hb] using B
    by_cases w : i = c
    · simpa [w,hc] using C
    rw [ho i u v w]
    exact O i u v w

def bad (σ : Perm m) (z : Probe m) (i : I m) := ¬ (z.1 i = 3 ↔ z.2 (σ i) ≠ 3)
def badEdge (σ : Perm m) (z : Probe m) (e : Edge m) := bad σ z e.1.1 ∧ bad σ z e.1.2

lemma mismatch (A B C D E F : Prop)
    (h : ¬ (((A ↔ E) ∧ (B ↔ F) ∧ (C ↔ D)) ↔ ((A ↔ F) ∧ (C ↔ E) ∧ (B ↔ D)))) :
    (¬ (A ↔ D) ∧ ¬ (B ↔ E)) ∨ (¬ (B ↔ E) ∧ ¬ (C ↔ F)) ∨ (¬ (A ↔ D) ∧ ¬ (C ↔ F)) := by
  grind

noncomputable def charge (σ : Perm m) (z : Probe m) : Option (Edge m) := by
  classical
  exact if h : ∃ e, badEdge σ z e then some h.choose else none

lemma charge_hit {σ : Perm m} {x y : Hidden m} {a b c : I m}
    (ab : a < b) (bc : b < c) (hx : rot σ x.1 a b c) (hy : rot σ y.1 a c b)
    (z : Probe m) (hw : width z ≤ m) (hne : ans x z % 2 ≠ ans y z % 2) :
    charge σ z = some ⟨(a,b),ab⟩ ∨ charge σ z = some ⟨(b,c),bc⟩ ∨
    charge σ z = some ⟨(a,c),ab.trans bc⟩ := by
  classical
  have Hx := (odd_iff x z hw).trans (and_congr_right fun _ => rot_align hx z)
  have Hy := (odd_iff y z hw).trans (and_congr_right fun _ => rot_align hy z)
  have H : ¬ (ans x z % 2 = 1 ↔ ans y z % 2 = 1) := by omega
  rw [Hx, Hy] at H
  have out : ∀ i, i ≠ a → i ≠ b → i ≠ c → ¬ bad σ z i := by
    intro i ha hb hc
    unfold bad
    by_cases h : z.1 i = 3 ↔ z.2 (σ i) ≠ 3
    · exact not_not_intro h
    · exfalso
      apply H
      constructor <;> intro v
      · exact False.elim (h (v.2.2.2.2 i ha hb hc))
      · exact False.elim (h (v.2.2.2.2 i ha hc hb))
  have hh := mismatch (z.1 a = 3) (z.1 b = 3) (z.1 c = 3)
    (z.2 (σ a) ≠ 3) (z.2 (σ b) ≠ 3) (z.2 (σ c) ≠ 3) (by
      intro eq
      apply H
      constructor
      · rintro ⟨v,u,s,t,o⟩
        obtain ⟨u',s',t'⟩ := eq.mp ⟨u,s,t⟩
        exact ⟨v,u',s',t',fun i ha hc hb => o i ha hb hc⟩
      · rintro ⟨v,u,s,t,o⟩
        obtain ⟨u',s',t'⟩ := eq.mpr ⟨u,s,t⟩
        exact ⟨v,u',s',t',fun i ha hb hc => o i ha hc hb⟩)
  have ex : ∃ e, badEdge σ z e := by
    rcases hh with h | h | h
    · exact ⟨⟨(a,b),ab⟩,h⟩
    · exact ⟨⟨(b,c),bc⟩,h⟩
    · exact ⟨⟨(a,c),ab.trans bc⟩,h⟩
  simp only [charge, dif_pos ex, Option.some.injEq]
  generalize he : ex.choose = e
  obtain ⟨⟨i,j⟩,ij⟩ := e
  have ⟨hi,hj⟩ := ex.choose_spec
  rw [he] at hi hj
  change bad σ z i at hi
  change bad σ z j at hj
  have mem (n : I m) (hn : bad σ z n) : n = a ∨ n = b ∨ n = c := by
    by_contra! h
    exact out n h.1 h.2.1 h.2.2 hn
  change i < j at ij
  simp only [Subtype.mk.injEq, Prod.mk.injEq]
  have := mem i hi
  have := mem j hj
  grind

lemma rot_moved {σ π : Perm m} {a b c : I m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : rot σ π a b c) : moved σ π = {a,b,c} := by
  ext i
  simp only [moved, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  obtain ⟨ha,hb,hc,ho⟩ := h
  grind [Equiv.apply_eq_iff_eq]

def E (a b : I m) (h : a < b) : Edge m := ⟨(a,b),h⟩

lemma lower (σ : Perm m) (hm : 3 ≤ m) (h : feasible σ q d) : cover m q d := by
  classical
  obtain ⟨bank,hw,hd⟩ := h
  let e0 : Edge m := E ⟨0,by omega⟩ ⟨1,by omega⟩ (by exact Nat.zero_lt_one)
  let f (t : Fin q) := (charge σ (bank t)).getD e0
  let w (e : Edge m) := (Finset.univ.filter (fun t => f t = e)).card
  refine ⟨w, ?_, ?_⟩
  · have H := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
        (f := f) (fun _ _ => Finset.mem_univ _)
    simpa [w, ← H]
  intro a b c ab bc
  have ac := ab.trans bc
  obtain ⟨π,hπ⟩ := mkrot σ a b c ab.ne ac.ne bc.ne
  obtain ⟨ρ,hρ⟩ := mkrot σ a c b ac.ne ab.ne bc.ne'
  let x : Hidden m := (π, fun _ => false)
  let y : Hidden m := (ρ, fun _ => false)
  have hx := rot_moved ab.ne ac.ne bc.ne hπ
  have hy := rot_moved ac.ne ab.ne bc.ne' hρ
  have hh := hd x y (by change (moved σ π).card = 3; simp [hx,ab.ne,ac.ne,bc.ne])
    (by change moved σ π = moved σ ρ; rw [hx,hy]; ext; simp [or_left_comm,or_comm,or_assoc])
    (by intro eq; change π = ρ at eq; have h1 := hπ.1; have h2 := hρ.1; grind [Equiv.apply_eq_iff_eq])
  apply hh.trans
  simp only [w, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t _
  by_cases hn : ans x (bank t) % 2 ≠ ans y (bank t) % 2
  · have ht := charge_hit (x := x) (y := y) ab bc hπ hρ (bank t) (hw t) hn
    rcases ht with H | H | H <;> simp [hn,f,H, ab.ne, bc.ne, ab.ne', bc.ne']
  · simp [hn]

lemma triple_sorted (s : Finset (I m)) (hs : s.card = 3) :
    ∃ a b c : I m, a < b ∧ b < c ∧ s = {a,b,c} := by
  let f := s.orderEmbOfFin hs
  refine ⟨f 0,f 1,f 2,f.strictMono (by decide : (0 : Fin 3) < 1),
    f.strictMono (by decide : (1 : Fin 3) < 2),?_⟩
  have h : Finset.univ.image f = s := s.image_orderEmbOfFin_univ hs
  have hu : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by decide
  rw [hu] at h
  simpa using h.symm

lemma classify {σ π : Perm m} {a b c : I m} (ab : a < b) (bc : b < c) (hs : moved σ π = {a,b,c}) :
    rot σ π a b c ∨ rot σ π a c b := by
  have H i : π i ≠ σ i ↔ i = a ∨ i = b ∨ i = c := by
    simpa [moved] using Finset.ext_iff.mp hs i
  have ho i (ha : i ≠ a) (hb : i ≠ b) (hc : i ≠ c) : π i = σ i := by grind
  have im i (hi : i = a ∨ i = b ∨ i = c) : π i = σ a ∨ π i = σ b ∨ π i = σ c := by
    let n := σ.symm (π i)
    have he : σ n = π i := σ.apply_symm_apply _
    by_contra! hn
    have hn' : π n = σ n := ho n (by grind) (by grind) (by grind)
    have : n = i := π.injective (hn'.trans he)
    grind
  have ha := im a (Or.inl rfl)
  have hb := im b (Or.inr (Or.inl rfl))
  have hc := im c (Or.inr (Or.inr rfl))
  unfold rot
  grind [Equiv.apply_eq_iff_eq]

lemma rot_unique {σ π ρ : Perm m} {a b c : I m} (h : rot σ π a b c) (h' : rot σ ρ a b c) :
    π = ρ := by
  obtain ⟨u,v,w,o⟩ := h
  obtain ⟨u',v',w',o'⟩ := h'
  ext i
  by_cases i = a <;> by_cases i = b <;> by_cases i = c <;> grind

def cell (σ : Perm m) (e : Edge m) : Probe m :=
  (fun i => if i = e.1.1 then 3 else 1, fun j => if j = σ e.1.2 then 1 else 3)

lemma cell_width (σ : Perm m) (e : Edge m) : width (cell σ e) ≤ m := by
  have sing (i : I m) : (Finset.univ.filter (fun j => j = i)) = {i} := by ext; simp
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (I m))) (· = e.1.1)
  simp [sing] at h
  simp [width,cell,ite_eq_iff, sing]
  omega

lemma cell_ans (σ : Perm m) (x : Hidden m) (e : Edge m) :
    ans x (cell σ e) % 2 = 1 ↔ x.1 e.1.1 = σ e.1.2 := by
  rw [odd_iff _ _ (cell_width ..)]
  simp [valid, aligned, cell, ite_eq_iff]
  constructor
  · intro h
    exact (h _).mp rfl
  · intro h i
    rw [← h, Equiv.apply_eq_iff_eq]

lemma cell_hit {σ : Perm m} {x y : Hidden m} (e : Edge m)
    (h : ¬ (x.1 e.1.1 = σ e.1.2 ↔ y.1 e.1.1 = σ e.1.2)) :
    ans x (cell σ e) % 2 ≠ ans y (cell σ e) % 2 := by
  rw [← cell_ans, ← cell_ans] at h
  omega

lemma upper (σ : Perm m) (h : cover m q d) : feasible σ q d := by
  classical
  obtain ⟨w,hw,ht⟩ := h
  let T := Σ e : Edge m, Fin (w e)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := T) (β := Fin q)
    (by simpa [T,Fintype.card_sigma] using hw)
  let bank (j : Fin q) : Probe m := if h : ∃ t, f t = j then cell σ h.choose.1 else (fun _ => 3, fun _ => 3)
  have atf (t : T) : bank (f t) = cell σ t.1 := by
    have h : ∃ t', f t' = f t := ⟨t,rfl⟩
    simp [bank,dif_pos h,f.injective h.choose_spec]
  refine ⟨bank,fun j => ?_,?_⟩
  · dsimp only [bank]
    split
    · exact cell_width ..
    · simp [width]
  intro x y hm hs hn
  obtain ⟨a,b,c,ab,bc,hS⟩ := triple_sorted _ hm
  have hX := classify ab bc hS
  have hY := classify ab bc (hs.symm.trans hS)
  let S : Finset (Edge m) := {E a b ab,E b c bc,E a c (ab.trans bc)}
  have sep (e : Edge m) (he : e ∈ S) :
      ans x (cell σ e) % 2 ≠ ans y (cell σ e) % 2 := by
    apply cell_hit
    simp only [S, Finset.mem_insert,Finset.mem_singleton] at he
    rcases hX with hX | hX <;> rcases hY with hY | hY
    all_goals first | exact (hn (rot_unique hX hY)).elim | skip
    all_goals
      obtain ⟨X1,X2,X3,_⟩ := hX
      obtain ⟨Y1,Y2,Y3,_⟩ := hY
      rcases he with rfl | rfl | rfl <;> dsimp [E] <;> grind [Equiv.apply_eq_iff_eq]
  let U := Finset.univ.filter (fun t : T => t.1 ∈ S)
  have sub : U.map f ⊆ Finset.univ.filter (fun j => ans x (bank j) % 2 ≠ ans y (bank j) % 2) := by
    intro j hj
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hj
    simpa [atf] using sep t.1 (Finset.mem_filter.mp ht).2
  have cardU : U.card = ∑ e ∈ S, w e := by
    have hu : U = S.sigma (fun e => (Finset.univ : Finset (Fin (w e)))) := by
      ext t
      constructor
      · intro h
        exact Finset.mem_sigma.mpr ⟨(Finset.mem_filter.mp h).2,Finset.mem_univ _⟩
      · intro h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_sigma.mp h).1⟩
    rw [hu,Finset.card_sigma]
    simp
  have hab : E a b ab ≠ E b c bc := by simp [E,ab.ne]
  have hac : E a b ab ≠ E a c (ab.trans bc) := by simp [E,bc.ne]
  have hbc : E b c bc ≠ E a c (ab.trans bc) := by simp [E,ab.ne']
  have hh := Finset.card_le_card sub
  rw [Finset.card_map,cardU] at hh
  apply (ht a b c ab bc).trans
  simp only [S, Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,hab,hac,hbc,
    or_self,not_false_eq_true,Finset.sum_singleton] at hh
  rw [add_assoc]
  exact hh

def edgeCount (G : SimpleGraph (I m)) [DecidableRel G.Adj] : Nat :=
  (Finset.univ.filter (fun e : Edge m => G.Adj e.1.1 e.1.2)).card

lemma edgeCount_eq (G : SimpleGraph (I m)) [DecidableRel G.Adj] : edgeCount G = G.edgeFinset.card := by
  classical
  unfold edgeCount
  apply Finset.card_bij (fun e _ => s(e.1.1,e.1.2))
  · intro e he
    exact SimpleGraph.mem_edgeFinset.mpr ((Finset.mem_filter.mp he).2)
  · rintro ⟨⟨a,b⟩,ab⟩ _ ⟨⟨c,d⟩,cd⟩ _ he
    change a < b at ab
    change c < d at cd
    change s(a,b) = s(c,d) at he
    rcases Sym2.eq_iff.mp he with h | h
    · exact Subtype.ext (Prod.ext h.1 h.2)
    · obtain ⟨rfl,rfl⟩ := h
      exact False.elim (lt_asymm ab cd)
  · intro s
    induction s using Sym2.ind with
    | _ a b =>
      intro hs
      have h : G.Adj a b := SimpleGraph.mem_edgeFinset.mp hs
      rcases lt_or_gt_of_ne h.ne with ab | ba
      · exact ⟨E a b ab, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
      · exact ⟨E b a ba, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.symm⟩,Sym2.eq_swap⟩

lemma edge_card : Fintype.card (Edge m) = m.choose 2 := by
  have h := edgeCount_eq (⊤ : SimpleGraph (I m))
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at h
  simpa [edgeCount, fun e : Edge m => e.2.ne] using h

lemma total_minus (G : SimpleGraph (I m)) [DecidableRel G.Adj] :
    (∑ e : Edge m, if G.Adj e.1.1 e.1.2 then 0 else 1) + G.edgeFinset.card = m.choose 2 := by
  classical
  rw [← edgeCount_eq]
  unfold edgeCount
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Edge m)))
    (fun e => G.Adj e.1.1 e.1.2)
  simp only [Finset.card_univ,edge_card] at h
  rw [add_comm]
  simpa only [Finset.card_filter,ite_not] using h

lemma halves : m ^ 2 / 4 = (m / 2) * ((m + 1) / 2) := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have h1 : m = 2 * (m / 2) := by omega
    have h2 : (m + 1) / 2 = m / 2 := by omega
    rw [h2]
    have : m ^ 2 = 4 * ((m/2)*(m/2)) := by
      conv_lhs => rw [h1]
      ring
    rw [this,Nat.mul_div_cancel_left _ (by decide)]
  · have h1 : m = 2 * (m / 2) + 1 := by omega
    have h2 : (m + 1) / 2 = m / 2 + 1 := by omega
    rw [h2]
    have : m ^ 2 = 4 * ((m/2)*(m/2+1)) + 1 := by
      conv_lhs => rw [h1]
      ring
    omega

lemma mantel : cover m q 1 ↔ m.choose 2 - (m/2)*((m+1)/2) ≤ q := by
  classical
  constructor
  · rintro ⟨w,hw,ht⟩
    let G := SimpleGraph.fromRel (fun a b : I m => ∃ h : a < b, w (E a b h) = 0)
    have adj {a b : I m} (ab : a < b) : G.Adj a b ↔ w (E a b ab) = 0 := by
      simp [G,ab,ab.ne,not_lt_of_gt ab]
    have cf : G.CliqueFree 3 := by
      intro s hs
      obtain ⟨a,b,c,ab,bc,h⟩ := triple_sorted s hs.card_eq
      rw [h] at hs
      obtain ⟨u,v,t⟩ := SimpleGraph.is3Clique_triple_iff.mp hs
      have h1 := (adj ab).mp u
      have h2 := (adj (ab.trans bc)).mp v
      have h3 := (adj bc).mp t
      have ht' := ht a b c ab bc
      change 1 ≤ w (E a b ab) + w (E b c bc) + w (E a c (ab.trans bc)) at ht'
      omega
    have hcap := cf.card_edgeFinset_le (r := 2)
    simp only [Fintype.card_fin,SimpleGraph.turanNumber_two,halves] at hcap
    have hn := total_minus G
    have hle : (∑ e : Edge m, if G.Adj e.1.1 e.1.2 then 0 else 1) ≤ ∑ e, w e := by
      apply Finset.sum_le_sum
      intro e _
      split
      · omega
      · rename_i hn
        have hne : w e ≠ 0 := fun h => hn ((adj e.2).mpr h)
        omega
    omega
  · intro hq
    let G := SimpleGraph.turanGraph m 2
    let w (e : Edge m) : Nat := if G.Adj e.1.1 e.1.2 then 0 else 1
    refine ⟨w,?_,?_⟩
    · have hn := total_minus G
      have hcap : G.edgeFinset.card = (m/2)*((m+1)/2) :=
        (SimpleGraph.turanNumber_two (n := m)).trans halves
      change (∑ e, w e) + G.edgeFinset.card = m.choose 2 at hn
      omega
    · intro a b c ab bc
      have cf := SimpleGraph.turanGraph_cliqueFree (n := m) (r := 2) (by decide)
      have no : ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := fun h =>
        cf _ (SimpleGraph.is3Clique_triple_iff.mpr h)
      dsimp only [w]
      split <;> split <;> split <;> grind

end PEqualNP.Outside.L_lib_1948

open PEqualNP.Outside.L_lib_1948 in
theorem PEqualNP.Outside.L_lib_1948 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (m q : Nat), 3 ≤ m →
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
  let moved := fun (σ π : Perm) => Finset.univ.filter (fun i => π i ≠ σ i)
  let Edge := {e : I × I // e.1 < e.2}
  ∀ σ : Perm,
    let feasible := fun (d : Nat) => ∃ bank : Fin q → Probe,
      (∀ j, width (bank j) ≤ m) ∧ ∀ x y : Hidden,
        (moved σ x.1).card = 3 → moved σ x.1 = moved σ y.1 → x.1 ≠ y.1 →
        d ≤ (Finset.univ.filter (fun j => ans x (bank j) % 2 ≠ ans y (bank j) % 2)).card
    (∀ d : Nat, feasible d ↔ ∃ w : Edge → Nat, (∑ e, w e) ≤ q ∧
      ∀ (i j k : I) (hij : i < j) (hjk : j < k),
        d ≤ w ⟨(i,j),hij⟩ + w ⟨(j,k),hjk⟩ + w ⟨(i,k),lt_trans hij hjk⟩) ∧
    (feasible 1 ↔ Nat.choose m 2 - (m/2)*((m+1)/2) ≤ q)) := by
  classical
  dsimp only
  intro m q hm σ
  have h d : feasible σ q d ↔ cover m q d := ⟨lower σ hm, upper σ⟩
  have H := And.intro h ((h 1).trans mantel)
  unfold feasible width moved ans fits cover at H
  convert H using 1 <;> congr!
