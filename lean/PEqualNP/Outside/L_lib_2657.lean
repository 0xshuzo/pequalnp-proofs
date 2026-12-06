import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2657_aux

open Finset PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

private inductive Node (w : ℕ)
  | bit
  | both (l r : Fin w)
  | either (l r : Fin w)

private def Node.read {w : ℕ} (u : ℕ) : Node w → Prop
  | .bit => False
  | .both l r | .either l r => u = l.val ∨ u = r.val

private structure Net where
  node : (w : ℕ) → Node w
  uses : ℕ → ℕ
  out : ℕ
  det : ∀ {u v w}, uses u ≤ 1 → (node v).read u → (node w).read u → v = w
  exit : ∀ {u v}, uses u ≤ 1 → (node v).read u → u ≠ out

private def noneOn : ℕ → Prop := fun _ => False
private def one (x : ℕ) : ℕ → Prop := fun i => i = x
private def two (x y : ℕ) : ℕ → Prop := fun i => i = x ∨ i = y

private def value (N : Net) (raw force : ℕ → Prop) (w : ℕ) : Prop :=
  force w ∨ match N.node w with
    | .bit => raw w
    | .both l r => value N raw force l.val ∧ value N raw force r.val
    | .either l r => value N raw force l.val ∨ value N raw force r.val
termination_by w
decreasing_by all_goals exact Fin.isLt _

private abbrev On (N : Net) (x : ℕ) := value N (one x) noneOn
private abbrev edge (N : Net) (u v : ℕ) := (N.node v).read u
private def simple (N : Net) (u v : ℕ) : Prop := N.uses u ≤ 1 ∧ edge N u v

private theorem force_in {N : Net} {raw force : ℕ → Prop} {w : ℕ}
    (h : force w) : value N raw force w := by
  rw [value]
  exact Or.inl h

private theorem transfer {N : Net} {p q f g : ℕ → Prop}
    (hp : ∀ a, p a → q a) (hf : ∀ a, f a → value N q g a) :
    ∀ w, value N p f w → value N q g w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    rw [value]
    rintro (h | h)
    · exact hf w h
    · rw [value]
      right
      cases hn : N.node w with
      | bit => exact hp w (by simpa only [hn] using h)
      | both l r =>
        simp only [hn] at h
        exact ⟨ih _ l.isLt h.1, ih _ r.isLt h.2⟩
      | either l r =>
        simp only [hn] at h
        exact h.elim (fun hl => Or.inl (ih _ l.isLt hl)) (fun hr => Or.inr (ih _ r.isLt hr))

private theorem pair_left {N : Net} {x y w : ℕ} (h : On N x w) :
    value N (two x y) noneOn w :=
  transfer (fun _ h => Or.inl h) (fun _ h => False.elim h) _ h

private theorem pair_right {N : Net} {x y w : ℕ} (h : On N y w) :
    value N (two x y) noneOn w :=
  transfer (fun _ h => Or.inr h) (fun _ h => False.elim h) _ h

private theorem unforce {N : Net} {p : ℕ → Prop} {w z : ℕ}
    (hw : value N p noneOn w) (hz : value N p (one w) z) :
    value N p noneOn z :=
  transfer (fun _ h => h) (fun _ h => h.symm ▸ hw) _ hz

private inductive Walk (R : ℕ → ℕ → Prop) : ℕ → ℕ → Prop
  | nil (u) : Walk R u u
  | cons {u v w} : R u v → Walk R v w → Walk R u w

private theorem Walk.map {R S : ℕ → ℕ → Prop} {u v : ℕ}
    (p : Walk R u v) (h : ∀ a b, R a b → S a b) : Walk S u v := by
  induction p with
  | nil _ => exact .nil _
  | cons he _ ih => exact .cons (h _ _ he) ih

private theorem Walk.snoc {R : ℕ → ℕ → Prop} {u v w : ℕ}
    (p : Walk R u v) (a : R v w) : Walk R u w := by
  induction p with
  | nil _ => exact .cons a (.nil _)
  | cons he _ ih => exact .cons he (ih a)

private theorem change_path (N : Net) (p q f : ℕ → Prop) :
    ∀ w, value N p f w → ¬ value N q f w →
      ¬ f w ∧ ∃ a, p a ∧ ¬ q a ∧ Walk (fun u v => ¬ f u ∧ edge N u v) a w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    rw [value, value]
    intro hp hq
    have hf : ¬ f w := fun h => hq (Or.inl h)
    refine ⟨hf, ?_⟩
    have hp' := hp.resolve_left hf
    have hq' := fun h => hq (Or.inr h)
    clear hp hq
    cases he : N.node w with
    | bit =>
      simp only [he] at hp' hq'
      exact ⟨w, hp', hq', .nil _⟩
    | both l r =>
      simp only [he] at hp' hq'
      by_cases hl : value N q f l.val
      · obtain ⟨hs,a,ha,hna,hw⟩ := ih _ r.isLt hp'.2 (fun hr => hq' ⟨hl,hr⟩)
        exact ⟨a,ha,hna,hw.snoc ⟨hs,by simp [edge,he,Node.read]⟩⟩
      · obtain ⟨hs,a,ha,hna,hw⟩ := ih _ l.isLt hp'.1 hl
        exact ⟨a,ha,hna,hw.snoc ⟨hs,by simp [edge,he,Node.read]⟩⟩
    | either l r =>
      simp only [he] at hp' hq'
      rcases hp' with hl | hr
      · obtain ⟨hs,a,ha,hna,hw⟩ := ih _ l.isLt hl (fun g => hq' (Or.inl g))
        exact ⟨a,ha,hna,hw.snoc ⟨hs,by simp [edge,he,Node.read]⟩⟩
      · obtain ⟨hs,a,ha,hna,hw⟩ := ih _ r.isLt hr (fun g => hq' (Or.inr g))
        exact ⟨a,ha,hna,hw.snoc ⟨hs,by simp [edge,he,Node.read]⟩⟩

private theorem blocked {N : Net} {a w : ℕ}
    (p : Walk (simple N) a w) (ho : N.out ≠ w)
    (q : Walk (fun u v => ¬ one w u ∧ edge N u v) a N.out) : False := by
  induction p with
  | nil =>
    cases q with
    | nil => exact ho rfl
    | cons h _ => exact h.1 rfl
  | cons hp p ih =>
    cases q with
    | nil => exact N.exit hp.1 hp.2 rfl
    | cons hq q =>
      have h := N.det hp.1 hp.2 hq.2
      cases h
      exact ih ho q

private theorem substitute {N : Net} {p q : ℕ → Prop} {w : ℕ}
    (hw : ∀ a, p a → ¬ q a → Walk (simple N) a w)
    (h : value N p noneOn N.out) : value N q (one w) N.out := by
  have h₁ : value N p (one w) N.out :=
    transfer (fun _ hp => hp) (fun _ h => False.elim h) _ h
  by_contra h₂
  obtain ⟨hn,a,ha,hnq,ht⟩ := change_path N p q (one w) _ h₁ h₂
  exact blocked (hw a ha hnq) hn ht

private theorem live_chain (N : Net) (x : ℕ) :
    ∀ w, On N x w → (∀ u < w, On N x u → N.uses u ≤ 1) →
      Walk (fun u v => On N x u ∧ simple N u v) x w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw hu
    change value N (one x) noneOn w at hw
    rw [value] at hw
    have hw := hw.resolve_left id
    have step (u : Fin w) (hv : On N x u.val) (he : edge N u.val w) :
        Walk (fun u v => On N x u ∧ simple N u v) x w := by
      apply (ih _ u.isLt hv (fun i hi => hu i (hi.trans u.isLt))).snoc
      exact ⟨hv, hu _ u.isLt hv, he⟩
    cases h : N.node w with
    | bit =>
      simp only [h] at hw
      have hw : w = x := hw
      exact hw.symm ▸ Walk.nil _
    | both l r =>
      simp only [h] at hw
      exact step l hw.1 (by simp [edge,h,Node.read])
    | either l r =>
      simp only [h] at hw
      exact hw.elim
        (fun hl => step l hl (by simp [edge,h,Node.read]))
        (fun hr => step r hr (by simp [edge,h,Node.read]))

private inductive Stops (R : ℕ → ℕ → Prop) (L : ℕ → Prop) : ℕ → (ℕ × ℕ) → Prop
  | last {u v} : L u → ¬ L v → R u v → Stops R L u (u,v)
  | cons {u v p} : L u → R u v → Stops R L v p → Stops R L u p

private theorem Stops.live {R : ℕ → ℕ → Prop} {L : ℕ → Prop} {u : ℕ}
    {p : ℕ × ℕ} (h : Stops R L u p) : L u := by
  cases h with
  | last hu _ _ => exact hu
  | cons hu _ _ => exact hu

private theorem Stops.tail_live {R : ℕ → ℕ → Prop} {L : ℕ → Prop} {u : ℕ}
    {p : ℕ × ℕ} (h : Stops R L u p) : L p.1 := by
  induction h with
  | last hu _ _ => exact hu
  | cons _ _ _ ih => exact ih

private theorem Stops.walk {R : ℕ → ℕ → Prop} {L : ℕ → Prop} {u : ℕ}
    {p : ℕ × ℕ} (h : Stops R L u p) : Walk R u p.2 := by
  induction h with
  | last _ _ he => exact .cons he (.nil _)
  | cons _ he _ ih => exact .cons he ih

private theorem Stops.prepend {R : ℕ → ℕ → Prop} {L : ℕ → Prop} {u v : ℕ}
    {p : ℕ × ℕ} (h : Stops R L v p) (q : Walk (fun i j => L i ∧ R i j) u v) :
    Stops R L u p := by
  induction q with
  | nil => exact h
  | cons he _ ih => exact .cons he.1 he.2 (ih h)

private theorem Stops.uniq {N : Net} {L : ℕ → Prop} {u : ℕ} {p q : ℕ × ℕ}
    (h : Stops (simple N) L u p) (g : Stops (simple N) L u q) : p = q := by
  induction h generalizing q with
  | last hu hv he =>
    cases g with
    | last _ _ hf => have k := N.det he.1 he.2 hf.2; rw [k]
    | cons _ hf hrest =>
      have k := N.det he.1 he.2 hf.2
      exact False.elim (hv (k.symm ▸ hrest.live))
  | cons hu he hrest ih =>
    cases g with
    | last _ hv hf =>
      have k := N.det he.1 he.2 hf.2
      exact False.elim (hv (k ▸ hrest.live))
    | cons _ hf grest =>
      have k := N.det he.1 he.2 hf.2
      cases k
      exact ih grest

private def AndAt (N : Net) (w a b : ℕ) : Prop :=
  ∃ l r : Fin w, N.node w = .both l r ∧
    ((a = l.val ∧ b = r.val) ∨ (a = r.val ∧ b = l.val))

private theorem AndAt.swap {N : Net} {w a b : ℕ} (h : AndAt N w a b) : AndAt N w b a := by
  obtain ⟨l,r,h,h'⟩ := h
  exact ⟨l,r,h,h'.elim (fun k => Or.inr ⟨k.2,k.1⟩) (fun k => Or.inl ⟨k.2,k.1⟩)⟩

private theorem AndAt.uniq {N : Net} {w a b c : ℕ}
    (h : AndAt N w a b) (g : AndAt N w a c) : b = c := by
  obtain ⟨l,r,h,hab⟩ := h
  obtain ⟨l',r',g,hac⟩ := g
  have k := h.symm.trans g
  injection k with hl hr
  subst l'; subst r'
  rcases hab with ⟨⟨ha,hb⟩ | ⟨ha,hb⟩⟩ <;>
    rcases hac with ⟨⟨ha',hc⟩ | ⟨ha',hc⟩⟩ <;> omega

private def Residual (N : Net) (x y : ℕ) : Prop :=
  ∃ w a b, AndAt N w a b ∧
    Stops (simple N) (On N x) x (a,w) ∧ Stops (simple N) (On N y) y (b,w) ∧
    value N noneOn (one w) N.out

private theorem residual_closure {N : Net} {x u y v : ℕ}
    (hxy : Residual N x y) (huy : Residual N u y) (huv : Residual N u v) :
    Residual N x v := by
  obtain ⟨w,a,b,h,xstop,ystop,pass⟩ := hxy
  obtain ⟨w',a',b',h',ustop,ystop',_⟩ := huy
  obtain ⟨w'',a'',b'',h'',ustop',vstop,_⟩ := huv
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ystop.uniq ystop')
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ustop.uniq ustop')
  have k := h'.uniq h''
  subst b''
  exact ⟨_,_,_,h,xstop,vstop,pass⟩

private def RectL (N : Net) (x y w : ℕ) : Prop := On N x w ∧ value N (one y) (one w) N.out
private def RectR (N : Net) (x y w : ℕ) : Prop := On N y w ∧ value N (one x) (one w) N.out

private theorem rectL_sound {N : Net} {x y w : ℕ} (h : RectL N x y w) :
    value N (two x y) noneOn N.out :=
  transfer (fun _ a => Or.inr a) (fun _ h' => h'.symm ▸ pair_left h.1) _ h.2

private theorem rectR_sound {N : Net} {x y w : ℕ} (h : RectR N x y w) :
    value N (two x y) noneOn N.out :=
  transfer (fun _ a => Or.inl a) (fun _ h' => h'.symm ▸ pair_right h.1) _ h.2

private theorem residual_sound {N : Net} {x y : ℕ} (h : Residual N x y) :
    value N (two x y) noneOn N.out := by
  obtain ⟨w,a,b,⟨l,r,hn,hs⟩,hx,hy,ho⟩ := h
  have ha := pair_left (y := y) hx.tail_live
  have hb := pair_right (x := x) hy.tail_live
  have hw : value N (two x y) noneOn w := by
    rw [value,hn]
    rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inr ⟨ha,hb⟩
    · exact Or.inr ⟨hb,ha⟩
  exact transfer (fun _ g => False.elim g) (fun _ g => g.symm ▸ hw) _ ho

private def shared (N : Net) (k bound w : ℕ) : Prop :=
  k ≤ w ∧ w < bound ∧ 2 ≤ N.uses w

private theorem before_shared {N : Net} {k bound x w : ℕ}
    (raw : ∀ u < k, N.node u = .bit) (hx : N.uses x ≤ 1)
    (hw : w ≤ bound)
    (hs : ∀ u < w, shared N k bound u → ¬ On N x u) :
    ∀ u < w, On N x u → N.uses u ≤ 1 := by
  intro u hu hon
  by_cases hk : u < k
  · change value N (one x) noneOn u at hon
    rw [value,raw u hk] at hon
    have he : u = x := hon.resolve_left id
    exact he.symm ▸ hx
  · by_contra h
    exact hs u hu ⟨by omega, by omega, by omega⟩ hon

private theorem rect_from_left {N : Net} {k bound x y : ℕ}
    (raw : ∀ u < k, N.node u = .bit) (hx : N.uses x ≤ 1)
    (hp : value N (two x y) noneOn N.out)
    (h : ∃ w, shared N k bound w ∧ On N x w) :
    ∃ w, shared N k bound w ∧ RectL N x y w := by
  classical
  let w := Nat.find h
  obtain ⟨hws, hw⟩ := Nat.find_spec h
  have hchain := live_chain N x w hw (before_shared raw hx hws.2.1.le
    (fun u hu hsh hon => Nat.find_min h hu ⟨hsh,hon⟩))
  refine ⟨w,hws,hw, substitute (p := two x y) ?_ hp⟩
  intro a ha hna
  have ha' : a = x := ha.resolve_right hna
  subst a
  exact hchain.map (fun _ _ g => g.2)

private theorem rect_from_right {N : Net} {k bound x y : ℕ}
    (raw : ∀ u < k, N.node u = .bit) (hy : N.uses y ≤ 1)
    (hp : value N (two x y) noneOn N.out)
    (h : ∃ w, shared N k bound w ∧ On N y w) :
    ∃ w, shared N k bound w ∧ RectR N x y w := by
  have hp' : value N (two y x) noneOn N.out :=
    transfer (fun _ h => h.symm) (fun _ h => False.elim h) _ hp
  exact rect_from_left raw hy hp' h

private theorem join_at {N : Net} {x y w : ℕ}
    (hp : value N (two x y) noneOn w) (hx : ¬ On N x w) (hy : ¬ On N y w)
    (ht : ∀ v < w, value N (two x y) noneOn v → On N x v ∨ On N y v) :
    ∃ a b : Fin w, AndAt N w a.val b.val ∧ On N x a.val ∧ On N y b.val := by
  change ¬ value N (one x) noneOn w at hx
  change ¬ value N (one y) noneOn w at hy
  rw [value] at hp hx hy
  have hp' := hp.resolve_left id
  have hx' := fun h => hx (Or.inr h)
  have hy' := fun h => hy (Or.inr h)
  clear hp hx hy
  cases h : N.node w with
  | bit =>
    simp only [h] at hp' hx' hy'
    exact False.elim (hp'.elim hx' hy')
  | both l r =>
    simp only [h] at hp' hx' hy'
    rcases ht _ l.isLt hp'.1 with hl | hl
    · have hr := (ht _ r.isLt hp'.2).resolve_left (fun hr => hx' ⟨hl,hr⟩)
      exact ⟨l,r,⟨l,r,h,Or.inl ⟨rfl,rfl⟩⟩,hl,hr⟩
    · have hr := (ht _ r.isLt hp'.2).resolve_right (fun hr => hy' ⟨hl,hr⟩)
      exact ⟨r,l,⟨l,r,h,Or.inr ⟨rfl,rfl⟩⟩,hr,hl⟩
  | either l r =>
    simp only [h] at hp' hx' hy'
    exact False.elim (hp'.elim
      (fun hl => (ht _ l.isLt hl).elim (fun g => hx' (Or.inl g)) (fun g => hy' (Or.inl g)))
      (fun hr => (ht _ r.isLt hr).elim (fun g => hx' (Or.inr g)) (fun g => hy' (Or.inr g))))

private theorem AndAt.reads {N : Net} {w a b : ℕ} (h : AndAt N w a b) :
    edge N a w ∧ edge N b w := by
  obtain ⟨l,r,hn,hab⟩ := h
  rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [edge,hn,Node.read]

private theorem cover {N : Net} {k bound x y : ℕ}
    (raw : ∀ u < k, N.node u = .bit) (hout : N.out < bound)
    (hux : N.uses x ≤ 1) (huy : N.uses y ≤ 1)
    (hx : ¬ On N x N.out) (hy : ¬ On N y N.out)
    (hp : value N (two x y) noneOn N.out) :
    Residual N x y ∨ ∃ w, shared N k bound w ∧ (RectL N x y w ∨ RectR N x y w) := by
  classical
  by_cases sx : ∃ w, shared N k bound w ∧ On N x w
  · obtain ⟨w,hws,hwr⟩ := rect_from_left raw hux hp sx
    exact Or.inr ⟨w,hws,Or.inl hwr⟩
  by_cases sy : ∃ w, shared N k bound w ∧ On N y w
  · obtain ⟨w,hws,hwr⟩ := rect_from_right raw huy hp sy
    exact Or.inr ⟨w,hws,Or.inr hwr⟩
  have hex : ∃ w, value N (two x y) noneOn w ∧ ¬ On N x w ∧ ¬ On N y w :=
    ⟨N.out,hp,hx,hy⟩
  let w := Nat.find hex
  have hw : w ≤ N.out := Nat.find_min' hex ⟨hp,hx,hy⟩
  obtain ⟨hpw,hxw,hyw⟩ := Nat.find_spec hex
  obtain ⟨a,b,hab,ha,hb⟩ := join_at hpw hxw hyw (fun v hv h =>
    by
      by_contra hv'
      push Not at hv'
      exact Nat.find_min hex hv ⟨h,hv'⟩)
  have hwb : w ≤ bound := hw.trans hout.le
  have hnx := before_shared raw hux hwb (fun u _ hs hon => sx ⟨u,hs,hon⟩)
  have hny := before_shared raw huy hwb (fun u _ hs hon => sy ⟨u,hs,hon⟩)
  have px : Stops (simple N) (On N x) x (a.val,w) :=
    (Stops.last ha hxw ⟨hnx _ a.isLt ha,hab.reads.1⟩).prepend
      (live_chain N _ _ ha (fun i hi => hnx i (hi.trans a.isLt)))
  have py : Stops (simple N) (On N y) y (b.val,w) :=
    (Stops.last hb hyw ⟨hny _ b.isLt hb,hab.reads.2⟩).prepend
      (live_chain N _ _ hb (fun i hi => hny i (hi.trans b.isLt)))
  left
  refine ⟨w,a.val,b.val,hab,px,py,substitute (p := two x y) ?_ hp⟩
  intro i hi _
  rcases hi with h | h
  · exact h.symm ▸ px.walk
  · exact h.symm ▸ py.walk

private def pins (C : Circuit) : List ℕ := C.gates.flatMap Gate.inputs ++ [C.output]
private abbrev internal (k : ℕ) (C : Circuit) (w : ℕ) := k ≤ w ∧ w < k + C.size
private abbrev gate (k : ℕ) (C : Circuit) (w : ℕ) := gateAt C (w-k)
private def pin (k : ℕ) (C : Circuit) (w t : ℕ) : ℕ := (gate k C w).inputs.getD t 0

private theorem index_lt {k : ℕ} {C : Circuit} {w : ℕ} (h : internal k C w) :
    w-k < C.gates.length := by
  have h' : w < k + C.gates.length := h.2
  omega

private theorem gate_mem {k : ℕ} {C : Circuit} {w : ℕ} (h : internal k C w) :
    gate k C w ∈ C.gates := by
  change C.gates.getD (w-k) ⟨.or,[]⟩ ∈ C.gates
  rw [List.getD_eq_getElem _ _ (index_lt h)]
  exact List.getElem_mem _

private theorem pin_shape {k : ℕ} {C : Circuit} (hc : PEqualNP.TopForm.IsAO2 k C)
    {w : ℕ} (h : internal k C w) : (gate k C w).inputs = [pin k C w 0, pin k C w 1] := by
  obtain ⟨a,b,hs⟩ := List.length_eq_two.mp (hc.2.2 _ (gate_mem h))
  simp [pin,hs]

private theorem read_back {k : ℕ} {C : Circuit} (hc : PEqualNP.TopForm.IsAO2 k C)
    {w u : ℕ} (h : internal k C w) (hu : u ∈ (gate k C w).inputs) : u < w := by
  have hl := hc.2.1 _ (index_lt h) _ hu
  omega

private theorem pin_lt {k : ℕ} {C : Circuit} (hc : PEqualNP.TopForm.IsAO2 k C)
    {w : ℕ} (h : internal k C w) (t : Fin 2) : pin k C w t.val < w := by
  apply read_back hc h
  rw [pin_shape hc h]
  fin_cases t <;> simp

private def circuitNode (k : ℕ) (C : Circuit) (hc : PEqualNP.TopForm.IsAO2 k C) (w : ℕ) : Node w :=
  if h : internal k C w then
    let l : Fin w := ⟨pin k C w 0, pin_lt hc h 0⟩
    let r : Fin w := ⟨pin k C w 1, pin_lt hc h 1⟩
    match (gate k C w).op with
    | .and => .both l r
    | _ => .either l r
  else .bit

private theorem node_shape {k : ℕ} {C : Circuit} {hc : PEqualNP.TopForm.IsAO2 k C}
    {w : ℕ} (h : internal k C w) :
    ∃ l r : Fin w, (gate k C w).inputs = [l.val,r.val] ∧
      (((gate k C w).op = .and ∧ circuitNode k C hc w = .both l r) ∨
       ((gate k C w).op = .or ∧ circuitNode k C hc w = .either l r)) := by
  refine ⟨⟨_,pin_lt hc h 0⟩,⟨_,pin_lt hc h 1⟩,pin_shape hc h,?_⟩
  rcases hc.1 _ (gate_mem h) with ho | ho
  · exact Or.inl ⟨ho, by rw [circuitNode,dite_eq_left h,ho]; rfl⟩
  · exact Or.inr ⟨ho, by rw [circuitNode,dite_eq_left h,ho]; rfl⟩

private theorem node_read {k : ℕ} {C : Circuit} {hc : PEqualNP.TopForm.IsAO2 k C}
    {u w : ℕ} (hr : (circuitNode k C hc w).read u) :
    internal k C w ∧ u ∈ (gate k C w).inputs := by
  by_cases h : internal k C w
  · obtain ⟨l,r,hi,hnd⟩ := node_shape (hc := hc) h
    refine ⟨h,?_⟩
    rcases hnd with ⟨_,he⟩ | ⟨_,he⟩ <;>
      simpa only [he,Node.read,hi,List.mem_cons,List.not_mem_nil,or_false] using hr
  · simp [circuitNode,h,Node.read] at hr

private theorem one_reader (gs : List Gate) (u j : ℕ) (hj : j < gs.length)
    (hr : u ∈ gs[j].inputs) : 1 ≤ (gs.flatMap Gate.inputs).count u := by
  exact List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨gs[j],List.getElem_mem _,hr⟩)

private theorem two_readers (gs : List Gate) (u i j : ℕ) (hij : i < j) (hj : j < gs.length)
    (hri : u ∈ (gs[i]'(hij.trans hj)).inputs) (hrj : u ∈ gs[j].inputs) :
    2 ≤ (gs.flatMap Gate.inputs).count u := by
  induction gs generalizing i j with
  | nil => simp at hj
  | cons g gs ih =>
    cases j with
    | zero => omega
    | succ j =>
      have hj' : j < gs.length := by simpa using hj
      have hrj' : u ∈ gs[j].inputs := hrj
      simp only [List.flatMap_cons,List.count_append]
      cases i with
      | zero =>
        have h₁ : 1 ≤ g.inputs.count u := List.count_pos_iff.mpr hri
        have h₂ := one_reader gs u j hj' hrj'
        omega
      | succ i =>
        have h₁ := ih i j (by omega) hj' hri hrj'
        omega

private def asNet (k : ℕ) (C : Circuit) (hc : PEqualNP.TopForm.IsAO2 k C) : Net where
  node := circuitNode k C hc
  uses u := (pins C).count u
  out := C.output
  det := by
    intro u v w h hr hs
    obtain ⟨hv,hr⟩ := node_read hr
    obtain ⟨hw,hs⟩ := node_read hs
    by_contra hne
    have h' : (v-k) ≠ (w-k) := by have := hv.1; have := hw.1; omega
    have hv' := index_lt hv
    have hw' := index_lt hw
    have er : u ∈ C.gates[v-k].inputs := by
      simpa only [gateAt,List.getD_eq_getElem _ _ hv'] using hr
    have es : u ∈ C.gates[w-k].inputs := by
      simpa only [gateAt,List.getD_eq_getElem _ _ hw'] using hs
    have hcontra : 2 ≤ (C.gates.flatMap Gate.inputs).count u :=
      (lt_or_gt_of_ne h').elim
        (fun hh => two_readers _ _ _ _ hh hw' er es)
        (fun hh => two_readers _ _ _ _ hh hv' es er)
    simp only [pins,List.count_append] at h
    omega
  exit := by
    intro u v h hr he
    obtain ⟨hv,hr⟩ := node_read hr
    have hv' := index_lt hv
    have er : u ∈ C.gates[v-k].inputs := by
      simpa only [gateAt,List.getD_eq_getElem _ _ hv'] using hr
    have hc := one_reader _ _ _ hv' er
    subst u
    simp [pins,List.count_append] at h
    omega

private def runStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]

private theorem run_len (gs : List Gate) (w : List Bool) :
    (gs.foldl runStep w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons a gs ih => simp [runStep,ih]; omega

private theorem run_get (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl runStep w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (gs.foldl runStep (runStep w g)).getD i false = _
    rw [ih _ (by simp [runStep]; omega)]
    exact List.getD_append _ _ _ _ hi

private def wire {k : ℕ} (C : Circuit) (x : Fin k → Bool) (w : ℕ) : Bool :=
  (C.wires (List.ofFn x)).getD w false

private theorem wire_input {k : ℕ} (C : Circuit) (x : Fin k → Bool) (i : ℕ) (hi : i < k) :
    wire C x i = x ⟨i,hi⟩ := by
  change (C.gates.foldl runStep (List.ofFn x)).getD i false = _
  rw [run_get _ _ _ (by simpa using hi)]
  simp [List.getD_eq_getElem?_getD,hi]

private theorem wire_gate {k : ℕ} {C : Circuit} (hc : PEqualNP.TopForm.IsAO2 k C)
    (x : Fin k → Bool) (w : ℕ) (hw : internal k C w) :
    wire C x w = (gate k C w).op.eval ((gate k C w).inputs.map (wire C x)) := by
  let j := w-k
  have hj : j < C.gates.length := index_lt hw
  have he : k+j = w := by unfold j; omega
  let p := (C.gates.take j).foldl runStep (List.ofFn x)
  let g := C.gates[j]
  have hg : g = gate k C w := (List.getD_eq_getElem _ _ hj).symm
  have hd : C.gates = C.gates.take j ++ g :: C.gates.drop (j+1) := by
    nth_rw 1 [← List.take_append_drop j C.gates]
    rw [List.drop_eq_getElem_cons hj]
  have hp : p.length = w := by
    rw [run_len,List.length_ofFn,List.length_take,Nat.min_eq_left hj.le,he]
  have H (i : ℕ) (hi : i < w) : wire C x i = p.getD i false := by
    change (C.gates.foldl runStep (List.ofFn x)).getD i false = _
    rw [hd,List.foldl_append]
    change ((g :: C.gates.drop (j+1)).foldl runStep p).getD i false = p.getD i false
    exact run_get _ _ _ (hp.symm ▸ hi)
  have hm : (g.inputs.map (fun i => p.getD i false)) = (g.inputs.map (wire C x)) := by
    apply List.map_congr_left
    intro i hi
    exact (H i (read_back hc hw (hg ▸ hi))).symm
  change (C.gates.foldl runStep (List.ofFn x)).getD w false = _
  rw [hd,List.foldl_append,List.foldl_cons]
  change ((C.gates.drop (j+1)).foldl runStep (runStep p g)).getD w false = _
  rw [run_get _ _ _ (by simp [runStep,hp])]
  change (p ++ [g.op.eval (g.inputs.map (fun i => p.getD i false))]).getD w false = _
  rw [List.getD_append_right _ _ _ _ (by rw [hp]),hp,Nat.sub_self]
  rw [List.getD_cons_zero,hm,hg]

private theorem wire_equiv {k : ℕ} {C : Circuit} (hc : PEqualNP.TopForm.IsAO2 k C)
    (x : Fin k → Bool) (raw : ℕ → Prop) (hr : ∀ i : Fin k, raw i.val ↔ x i = true) :
    ∀ w < k + C.size, value (asNet k C hc) raw noneOn w ↔ wire C x w = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases h : w < k
    · have hn : (asNet k C hc).node w = .bit := by
        simp [asNet,circuitNode,show ¬ internal k C w from fun hh => h.not_ge hh.1]
      rw [value,hn,wire_input C x w h]
      simpa only [noneOn,false_or] using hr ⟨w,h⟩
    · have hg : internal k C w := ⟨by omega,hw⟩
      obtain ⟨l,r,hi,hshape⟩ := node_shape (hc := hc) hg
      rw [wire_gate hc x w hg,hi]
      have H₁ := ih _ l.isLt (l.isLt.trans hw)
      have H₂ := ih _ r.isLt (r.isLt.trans hw)
      rcases hshape with ⟨ho,he⟩ | ⟨ho,he⟩
      · have hn : (asNet k C hc).node w = .both l r := he
        rw [value,hn,ho]
        simp [noneOn,GateOp.eval,H₁,H₂]
      · have hn : (asNet k C hc).node w = .either l r := he
        rw [value,hn,ho]
        simp [noneOn,GateOp.eval,H₁,H₂]

private def board {n m : ℕ} (i : Fin n) (j : Fin m) (u : Fin (n+m)) : Bool :=
  decide (u.val = i.val ∨ u.val = n+j.val)

private theorem board_list {n m : ℕ} (i : Fin n) (j : Fin m) :
    List.ofFn (board i j) = PEqualNP.Represents.oneEach i j := by
  rw [List.ofFn_add,PEqualNP.Represents.oneEach]
  apply congrArg₂ List.append
  · apply congrArg List.ofFn
    funext u
    have H : u.val ≠ n+j.val := by have := u.isLt; omega
    simp [board,H,Fin.ext_iff]
  · apply congrArg List.ofFn
    funext v
    have H : n+v.val ≠ i.val := by have := i.isLt; omega
    simp [board,H,Fin.ext_iff]

private theorem table_value {n m : ℕ} {C : Circuit} (hc : PEqualNP.TopForm.IsAO2 (n+m) C)
    (hOut : C.output < n+m+C.size) {A : Fin n → Fin m → Bool}
    (hA : PEqualNP.Represents.Represents A C) (i : Fin n) (j : Fin m) :
    value (asNet (n+m) C hc) (two i.val (n+j.val)) noneOn C.output ↔ A i j = true := by
  have hw := wire_equiv hc (board i j) (two i.val (n+j.val))
    (fun _ => by simp [board,two]) _ hOut
  rw [hw]
  change C.eval (List.ofFn (board i j)) = true ↔ _
  rw [board_list,hA i j]

set_option maxHeartbeats 800000 in
private theorem decompose {n m : ℕ} {A : Fin n → Fin m → Bool} (C : Circuit)
    (hc : PEqualNP.TopForm.IsAO2 (n+m) C) (hout : C.output < n+m+C.size)
    (hA : PEqualNP.Represents.Represents A C)
    (U : Finset (Fin n)) (V : Finset (Fin m))
    (hU : ∀ i ∈ U, (pins C).count i.val ≤ 1 ∧ ∃ j, A i j = false)
    (hV : ∀ j ∈ V, (pins C).count (n+j.val) ≤ 1 ∧ ∃ i, A i j = false) :
    let f := ((Finset.range C.size).filter (fun j => 2 ≤ (pins C).count (n+m+j))).card
    ∃ (H : Fin n → Fin m → Bool) (R : Fin (2*f) → Finset (Fin n))
      (S : Fin (2*f) → Finset (Fin m)),
      (∀ i ∈ U, ∀ j ∈ V, A i j = true ↔
        H i j = true ∨ ∃ a, i ∈ R a ∧ j ∈ S a) ∧
      ∀ i ∈ U, ∀ u ∈ U, ∀ j ∈ V, ∀ v ∈ V,
        H i j = true → H u j = true → H u v = true → H i v = true := by
  classical
  let k := n+m
  let N := asNet k C hc
  let F := (Finset.range C.size).filter (fun j => 2 ≤ (pins C).count (k+j))
  have gates (w : ℕ) : shared N k (k+C.size) w ↔ ∃ j : ↥F, w = k+j.val := by
    constructor
    · intro ⟨h₁,h₂,h₃⟩
      have he : k+(w-k)=w := by omega
      have hj : w-k ∈ F := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩
        rw [he]
        exact h₃
      exact ⟨⟨w-k,hj⟩,he.symm⟩
    · rintro ⟨j,rfl⟩
      obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp j.property
      exact ⟨by omega, by have := Finset.mem_range.mp hj; omega, hj'⟩
  let e : Fin (2 * F.card) ≃ Bool × ↥F := Fintype.equivOfCardEq (by simp)
  let w (a : Fin (2 * F.card)) := k+(e a).2.val
  let R (a : Fin (2 * F.card)) : Finset (Fin n) := univ.filter fun i =>
    if (e a).1 then On N i.val (w a) else value N (one i.val) (one (w a)) N.out
  let S (a : Fin (2 * F.card)) : Finset (Fin m) := univ.filter fun j =>
    if (e a).1 then value N (one (n+j.val)) (one (w a)) N.out else On N (n+j.val) (w a)
  have rm (i : Fin n) (a : Fin (2 * F.card)) : i ∈ R a ↔
      if (e a).1 then On N i.val (w a) else value N (one i.val) (one (w a)) N.out := by
    simp only [R,mem_filter,mem_univ,true_and]
  have sm (j : Fin m) (a : Fin (2 * F.card)) : j ∈ S a ↔
      if (e a).1 then value N (one (n+j.val)) (one (w a)) N.out else On N (n+j.val) (w a) := by
    simp only [S,mem_filter,mem_univ,true_and]
  have rect (i : Fin n) (j : Fin m) :
      (∃ w', shared N k (k+C.size) w' ∧ (RectL N i.val (n+j.val) w' ∨
        RectR N i.val (n+j.val) w')) ↔ ∃ a, i ∈ R a ∧ j ∈ S a := by
    constructor
    · rintro ⟨z,hz,hr | hr⟩
      · obtain ⟨b,rfl⟩ := (gates z).mp hz
        refine ⟨e.symm (true,b),?_⟩
        rw [rm,sm]
        simpa only [w,Equiv.apply_symm_apply,ite_true,RectL] using hr
      · obtain ⟨b,rfl⟩ := (gates z).mp hz
        refine ⟨e.symm (false,b),?_⟩
        rw [rm,sm]
        have h : value N (one i.val) (one (k+b.val)) N.out ∧ On N (n+j.val) (k+b.val) :=
          ⟨hr.2,hr.1⟩
        simpa only [w,Equiv.apply_symm_apply,Bool.false_eq_true,ite_false] using h
    · rintro ⟨a,ha,hb⟩
      refine ⟨w a,(gates _).mpr ⟨(e a).2,rfl⟩,?_⟩
      rw [rm] at ha
      rw [sm] at hb
      cases hb' : (e a).1
      · right
        simp only [hb',Bool.false_eq_true,ite_false] at ha hb
        exact ⟨hb,ha⟩
      · left
        simp only [hb',ite_true] at ha hb
        exact ⟨ha,hb⟩
  have raw (z : ℕ) (hz : z < k) : N.node z = .bit := by
    simp [N,asNet,circuitNode,show ¬ internal k C z from fun h => hz.not_ge h.1]
  have lzero (i : Fin n) (hi : i ∈ U) : ¬ On N i.val N.out := by
    obtain ⟨j,hj⟩ := (hU i hi).2
    intro h
    have hh := (table_value hc hout hA i j).mp (pair_left (y := n+j.val) h)
    simp only [hj,Bool.false_eq_true] at hh
  have rzero (j : Fin m) (hj : j ∈ V) : ¬ On N (n+j.val) N.out := by
    obtain ⟨i,hi⟩ := (hV j hj).2
    intro h
    have hh := (table_value hc hout hA i j).mp (pair_right (x := i.val) h)
    simp only [hi,Bool.false_eq_true] at hh
  refine ⟨fun i j => decide (Residual N i.val (n+j.val)),R,S,?_,?_⟩
  · intro i hi j hj
    simp only [decide_eq_true_eq, ← table_value hc hout hA i j]
    constructor
    · intro hp
      rcases cover raw hout (hU i hi).1 (hV j hj).1 (lzero i hi) (rzero j hj) hp with hr | hr
      · exact Or.inl hr
      · exact Or.inr ((rect i j).mp hr)
    · rintro (hr | hr)
      · exact residual_sound hr
      · obtain ⟨z,_,hr | hr⟩ := (rect i j).mpr hr
        · exact rectL_sound hr
        · exact rectR_sound hr
  · intro i _ u _ j _ v _ h₁ h₂ h₃
    simp only [decide_eq_true_eq] at h₁ h₂ h₃ ⊢
    exact residual_closure h₁ h₂ h₃

end PEqualNP.Outside.L_lib_2657_aux

theorem PEqualNP.Outside.L_lib_2657 :
    ∀ (n m : ℕ) (A : Fin n → Fin m → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit),
  PEqualNP.TopForm.IsAO2 (n+m) C → C.output < n+m+C.size →
  PEqualNP.Represents.Represents A C →
  let pins := C.gates.flatMap (fun g => g.inputs) ++ [C.output]
  let f := ((Finset.range C.size).filter (fun j => 2 ≤ pins.count (n+m+j))).card
  ∀ (U : Finset (Fin n)) (V : Finset (Fin m)),
    (∀ i ∈ U, pins.count i.val ≤ 1 ∧ ∃ j, A i j = false) →
    (∀ j ∈ V, pins.count (n+j.val) ≤ 1 ∧ ∃ i, A i j = false) →
    ∃ (H : Fin n → Fin m → Bool) (R : Fin (2*f) → Finset (Fin n))
      (S : Fin (2*f) → Finset (Fin m)),
      (∀ i ∈ U, ∀ j ∈ V, A i j = true ↔
        H i j = true ∨ ∃ a, i ∈ R a ∧ j ∈ S a) ∧
      ∀ i ∈ U, ∀ u ∈ U, ∀ j ∈ V, ∀ v ∈ V,
        H i j = true → H u j = true → H u v = true → H i v = true := by
  intro n m A C hc hout hA
  dsimp only
  intro U V hU hV
  exact L_lib_2657_aux.decompose C hc hout hA U V hU hV
