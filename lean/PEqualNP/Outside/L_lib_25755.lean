import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25755_aux

def adj (nb L : ℕ) (inc : ℕ→ℕ→ℕ) (c : ℕ→ℕ) (x y : ℕ) : Prop :=
    (x < L ∧ y < L ∧ x / 2 = y / 2 ∧ x ≠ y) ∨
    (x < L ∧ L ≤ y ∧ (y - L) / 8 < nb ∧ ((inc ((y - L) / 8) (2 * ((y - L) / 4 % 2)) = x / 2 ∧ x % 2 = (y - L) / 2 % 2) ∨ (inc ((y - L) / 8) (2 * ((y - L) / 4 % 2) + 1) = x / 2 ∧ x % 2 = (y - L) % 2))) ∨
    (y < L ∧ L ≤ x ∧ (x - L) / 8 < nb ∧ ((inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) = y / 2 ∧ y % 2 = (x - L) / 2 % 2) ∨ (inc ((x - L) / 8) (2 * ((x - L) / 4 % 2) + 1) = y / 2 ∧ y % 2 = (x - L) % 2))) ∨
    (L ≤ x ∧ L ≤ y ∧ (x - L) / 8 = (y - L) / 8 ∧ (x - L) / 8 < nb ∧
      (((x - L) / 4 % 2 = (y - L) / 4 % 2 ∧ (x - L) % 2 = (y - L) % 2 ∧ (x - L) / 2 % 2 ≠ (y - L) / 2 % 2) ∨
       ((x - L) / 4 % 2 ≠ (y - L) / 4 % 2 ∧ ((x - L) / 2 % 2 + (x - L) % 2 + (y - L) / 2 % 2 + (y - L) % 2 + c ((x - L) / 8)) % 2 = 1)))

def lit (e : ℕ) (a : Fin 2) : ℕ := 2*e+a.val
def blk (L v : ℕ) (h a b : Fin 2) : ℕ := L+8*v+4*h.val+2*a.val+b.val
def lcol (C : ℕ→Fin 3) (inc : ℕ→ℕ→ℕ) (v i : ℕ) (a : Fin 2) := C (lit (inc v i) a)
def bcol (C : ℕ→Fin 3) (L v : ℕ) (h a b : Fin 2) := C (blk L v h a b)

lemma lit_div (e : ℕ) (a : Fin 2) : lit e a / 2 = e := by unfold lit; have := a.isLt; omega
lemma lit_mod (e : ℕ) (a : Fin 2) : lit e a % 2 = a.val := by unfold lit; have := a.isLt; omega
lemma lit_lt {e ne : ℕ} (h : e < ne) (a : Fin 2) : lit e a < 2*ne := by
  unfold lit; have := a.isLt; omega
lemma blk_id (L v : ℕ) (h a b : Fin 2) : (blk L v h a b-L)/8=v := by
  unfold blk; have := h.isLt; have := a.isLt; have := b.isLt; omega
lemma blk_h (L v : ℕ) (h a b : Fin 2) : (blk L v h a b-L)/4%2=h.val := by
  unfold blk; have := h.isLt; have := a.isLt; have := b.isLt; omega
lemma blk_a (L v : ℕ) (h a b : Fin 2) : (blk L v h a b-L)/2%2=a.val := by
  unfold blk; have := h.isLt; have := a.isLt; have := b.isLt; omega
lemma blk_b (L v : ℕ) (h a b : Fin 2) : (blk L v h a b-L)%2=b.val := by
  unfold blk; have := h.isLt; have := a.isLt; have := b.isLt; omega
lemma blk_ge (L v : ℕ) (h a b : Fin 2) : L ≤ blk L v h a b := by unfold blk; omega
lemma blk_lt {L v nb : ℕ} (hv : v < nb) (h a b : Fin 2) : blk L v h a b < L+8*nb := by
  unfold blk; have := h.isLt; have := a.isLt; have := b.isLt; omega

def slotRel (nb : ℕ) (inc : ℕ→ℕ→ℕ) (a b : ℕ) : Prop :=
  a < nb ∧ b < nb ∧ ∃ i : ℕ, i < 4 ∧ ∃ j : ℕ, j < 4 ∧ inc a i=inc b j

structure Proper (nb ne : ℕ) (inc : ℕ→ℕ→ℕ) (c : ℕ→ℕ) (C : ℕ→Fin 3) : Prop where
  sep : ∀ e, e < ne → C (lit e 0) ≠ C (lit e 1)
  avoidA : ∀ v, v < nb → ∀ h a b, bcol C (2*ne) v h a b ≠ lcol C inc v (2*h.val) a
  avoidB : ∀ v, v < nb → ∀ h a b, bcol C (2*ne) v h a b ≠ lcol C inc v (2*h.val+1) b
  row : ∀ v, v < nb → ∀ h b, bcol C (2*ne) v h 0 b ≠ bcol C (2*ne) v h 1 b
  cross : ∀ v, v < nb → ∀ a b d e : Fin 2,
    (a.val+b.val+d.val+e.val+c v)%2=1 →
    bcol C (2*ne) v 0 a b ≠ bcol C (2*ne) v 1 d e

lemma proper_of {nb ne : ℕ} {inc : ℕ→ℕ→ℕ} {c : ℕ→ℕ} {C : ℕ→Fin 3}
    (hi : ∀ v i, v < nb → i < 4 → inc v i < ne)
    (hc : ∀ x y, x < 2*ne+8*nb → y < 2*ne+8*nb → adj nb (2*ne) inc c x y → C x ≠ C y) :
    Proper nb ne inc c C := by
  have le (e : ℕ) (he : e < ne) (a : Fin 2) : lit e a < 2*ne+8*nb := lt_of_lt_of_le (lit_lt he a) (Nat.le_add_right _ _)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e he
    apply hc _ _ (le e he 0) (le e he 1)
    exact Or.inl ⟨lit_lt he 0,lit_lt he 1,by simp only [lit_div],by change 2*e≠2*e+1; omega⟩
  · intro v hv h a b
    have hh := h.isLt
    obtain he := hi v (2*h.val) hv (by omega)
    apply hc _ _ (blk_lt hv h a b) (le _ he a)
    refine Or.inr (Or.inr (Or.inl ⟨lit_lt he a,blk_ge _ _ _ _ _,?_,Or.inl ⟨?_,?_⟩⟩))
    all_goals simp only [blk_id,blk_h,blk_a,lit_div,lit_mod,hv]
  · intro v hv h a b
    have hh := h.isLt
    obtain he := hi v (2*h.val+1) hv (by omega)
    apply hc _ _ (blk_lt hv h a b) (le _ he b)
    refine Or.inr (Or.inr (Or.inl ⟨lit_lt he b,blk_ge _ _ _ _ _,?_,Or.inr ⟨?_,?_⟩⟩))
    all_goals simp only [blk_id,blk_h,blk_b,lit_div,lit_mod,hv]
  · intro v hv h b
    apply hc _ _ (blk_lt hv h 0 b) (blk_lt hv h 1 b)
    refine Or.inr (Or.inr (Or.inr ⟨blk_ge _ _ _ _ _,blk_ge _ _ _ _ _,?_,?_,Or.inl ⟨?_,?_,?_⟩⟩))
    all_goals simp only [blk_id,blk_h,blk_a,blk_b,hv,Fin.val_zero,Fin.val_one] <;> decide
  · intro v hv a b d e hh
    apply hc _ _ (blk_lt hv 0 a b) (blk_lt hv 1 d e)
    refine Or.inr (Or.inr (Or.inr ⟨blk_ge _ _ _ _ _,blk_ge _ _ _ _ _,?_,?_,Or.inr ⟨?_,?_⟩⟩))
    all_goals simp only [blk_id,blk_h,blk_a,blk_b,hv,Fin.val_zero,Fin.val_one,hh] <;> decide


abbrev cover (a b c d : Fin 3) := ∀ t : Fin 3, t=a ∨ t=b ∨ t=c ∨ t=d

lemma row_cover : ∀ a b z t : Fin 3, a≠b → a≠z → b≠z → t≠z → t=a ∨ t=b := by
  decide +kernel

lemma unique_missing : ∀ a b T U : Fin 3,
    a≠b → a≠T → b≠T → a≠U → b≠U → T=U := by decide +kernel

lemma coverage_distinct : ∀ a c d : Fin 3, cover a a c d → a≠c ∧ a≠d ∧ c≠d := by
  unfold cover
  decide +kernel

lemma share_colors : ∀ a b c d e f g h : Fin 3,
    cover a b c d → cover e f g h →
    a≠e → a≠f → b≠e → b≠f → c≠g → c≠h → d≠g → d≠h →
    (a=b ∧ a=g ∧ a=h) ∨ (c=d ∧ c=e ∧ c=f) := by
  intro a b c d e f g h ha hb ae af be bf cg ch dg dh
  by_cases ab : a=b
  · subst b
    obtain ⟨ac,ad,cd⟩ := coverage_distinct a c d ha
    have gh := unique_missing c d g h cd cg dg ch dh
    have ag := unique_missing c d a g cd ac.symm ad.symm cg dg
    exact Or.inl ⟨rfl,ag,ag.trans gh⟩
  · have ef := unique_missing a b e f ab ae be af bf
    subst f
    obtain ⟨eg,eh,gh⟩ := coverage_distinct e g h hb
    have cd := unique_missing g h c d gh cg.symm ch.symm dg.symm dh.symm
    have ce := unique_missing g h c e gh cg.symm ch.symm eg.symm eh.symm
    exact Or.inr ⟨cd,ce,ce⟩

def bit (P x : Fin 3) : ℕ := if x=P then 0 else 1

set_option maxHeartbeats 3500000 in
lemma half_bit : ∀ (P T A B U V W : Fin 3) (p : Fin 2),
    P≠T → A≠B → U≠V → T≠A → T≠B → T≠U → T≠V →
    W≠T → W≠A → W≠(if p=0 then V else U) →
    (bit P A+bit P U+p.val)%2=1 := by
  intro P T
  fin_cases P <;> fin_cases T <;> decide +kernel

lemma half_cover {nb ne : ℕ} {inc : ℕ→ℕ→ℕ} {c : ℕ→ℕ} {C : ℕ→Fin 3}
    (hc : Proper nb ne inc c C) (hi : ∀ v i, v < nb → i < 4 → inc v i < ne)
    {v : ℕ} (hv : v < nb) (h : Fin 2) :
    cover (bcol C (2*ne) v h 0 0) (bcol C (2*ne) v h 1 1)
      (bcol C (2*ne) v h 0 1) (bcol C (2*ne) v h 1 0) := by
  intro t
  have hh := h.isLt
  have hd := hc.sep _ (hi v (2*h.val+1) hv (by omega))
  change lcol C inc v (2*h.val+1) 0 ≠ lcol C inc v (2*h.val+1) 1 at hd
  by_cases ht : t=lcol C inc v (2*h.val+1) 0
  · have hn : t≠lcol C inc v (2*h.val+1) 1 := ht ▸ hd
    have h' := row_cover _ _ _ _ (hc.row v hv h 1) (hc.avoidB v hv h 0 1) (hc.avoidB v hv h 1 1) hn
    tauto
  · have h' := row_cover _ _ _ _ (hc.row v hv h 0) (hc.avoidB v hv h 0 0) (hc.avoidB v hv h 1 0) ht
    tauto

lemma half_info {nb ne : ℕ} {inc : ℕ→ℕ→ℕ} {c : ℕ→ℕ} {C : ℕ→Fin 3}
    (hc : Proper nb ne inc c C) (hi : ∀ v i, v < nb → i < 4 → inc v i < ne)
    {v : ℕ} (hv : v < nb) (h p : Fin 2) (T : Fin 3)
    (hp : bcol C (2*ne) v h 0 p=T)
    (hq : bcol C (2*ne) v h 1 (1-p)=T) :
    (∀ t : Fin 2, lcol C inc v (2*h.val) t ≠ T ∧ lcol C inc v (2*h.val+1) t ≠ T) ∧
    (∀ P : Fin 3, P≠T → (bit P (lcol C inc v (2*h.val) 0) +
      bit P (lcol C inc v (2*h.val+1) 0)+p.val)%2=1) := by
  have hh := h.isLt
  have dA := hc.sep _ (hi v (2*h.val) hv (by omega))
  have dB := hc.sep _ (hi v (2*h.val+1) hv (by omega))
  change lcol C inc v (2*h.val) 0 ≠ lcol C inc v (2*h.val) 1 at dA
  change lcol C inc v (2*h.val+1) 0 ≠ lcol C inc v (2*h.val+1) 1 at dB
  have tA₀ := hc.avoidA v hv h 0 p
  have tA₁ := hc.avoidA v hv h 1 (1-p)
  have tBₚ := hc.avoidB v hv h 0 p
  have tBq := hc.avoidB v hv h 1 (1-p)
  have hW := hc.row v hv h (1-p)
  rw [hp] at tA₀ tBₚ
  rw [hq] at tA₁ tBq hW
  have hB (t : Fin 2) : T ≠ lcol C inc v (2*h.val+1) t := by
    fin_cases p <;> fin_cases t <;> first | exact tBₚ | exact tBq
  have hA (t : Fin 2) : T ≠ lcol C inc v (2*h.val) t := by
    fin_cases t <;> first | exact tA₀ | exact tA₁
  refine ⟨fun t=>⟨(hA t).symm,(hB t).symm⟩,?_⟩
  intro P hPT
  have hU := hc.avoidA v hv h 0 (1-p)
  have hV := hc.avoidB v hv h 0 (1-p)
  apply half_bit _ _ _ _ _ _ (bcol C (2*ne) v h 0 (1-p)) _ hPT dA dB
    (hA 0) (hA 1) (hB 0) (hB 1) hW hU
  fin_cases p <;> exact hV

lemma aligned (A B : Fin 2→Fin 2→Fin 3) (k : ℕ)
    (ha : cover (A 0 0) (A 1 1) (A 0 1) (A 1 0))
    (hb : cover (B 0 0) (B 1 1) (B 0 1) (B 1 0))
    (hx : ∀ a b d e : Fin 2, (a.val+b.val+d.val+e.val+k)%2=1 → A a b≠B d e) :
    ∃ (p q : Fin 2) (T : Fin 3), A 0 p=T ∧ A 1 (1-p)=T ∧
      B 0 q=T ∧ B 1 (1-q)=T ∧ (p.val+q.val+k)%2=0 := by
  by_cases h : k%2=0
  · have hb' : cover (B 0 1) (B 1 0) (B 0 0) (B 1 1) := by intro t; have ht := hb t; tauto
    rcases share_colors _ _ _ _ _ _ _ _ ha hb'
      (hx 0 0 0 1 (by change (1+k)%2=1; omega))
      (hx 0 0 1 0 (by change (1+k)%2=1; omega))
      (hx 1 1 0 1 (by change (3+k)%2=1; omega))
      (hx 1 1 1 0 (by change (3+k)%2=1; omega))
      (hx 0 1 0 0 (by change (1+k)%2=1; omega))
      (hx 0 1 1 1 (by change (3+k)%2=1; omega))
      (hx 1 0 0 0 (by change (1+k)%2=1; omega))
      (hx 1 0 1 1 (by change (3+k)%2=1; omega)) with ⟨e₁,e₂,e₃⟩|⟨e₁,e₂,e₃⟩
    · exact ⟨0,0,A 0 0,rfl,e₁.symm,e₂.symm,e₃.symm,by simpa only [Fin.val_zero,Nat.zero_add] using h⟩
    · exact ⟨1,1,A 0 1,rfl,e₁.symm,e₂.symm,e₃.symm,by change (2+k)%2=0; omega⟩
  · rcases share_colors _ _ _ _ _ _ _ _ ha hb
      (hx 0 0 0 0 (by simp only [Fin.val_zero,Nat.zero_add]; omega))
      (hx 0 0 1 1 (by change (2+k)%2=1; omega))
      (hx 1 1 0 0 (by change (2+k)%2=1; omega))
      (hx 1 1 1 1 (by change (4+k)%2=1; omega))
      (hx 0 1 0 1 (by change (2+k)%2=1; omega))
      (hx 0 1 1 0 (by change (2+k)%2=1; omega))
      (hx 1 0 0 1 (by change (2+k)%2=1; omega))
      (hx 1 0 1 0 (by change (2+k)%2=1; omega)) with ⟨e₁,e₂,e₃⟩|⟨e₁,e₂,e₃⟩
    · exact ⟨0,1,A 0 0,rfl,e₁.symm,e₂.symm,e₃.symm,by change (1+k)%2=0; omega⟩
    · exact ⟨1,0,A 0 1,rfl,e₁.symm,e₂.symm,e₃.symm,by change (1+k)%2=0; omega⟩

lemma block_info {nb ne : ℕ} {inc : ℕ→ℕ→ℕ} {c : ℕ→ℕ} {C : ℕ→Fin 3}
    (hc : Proper nb ne inc c C) (hi : ∀ v i, v < nb → i < 4 → inc v i < ne)
    {v : ℕ} (hv : v < nb) :
    ∃ T : Fin 3, (∀ i, i < 4 → ∀ t, lcol C inc v i t ≠ T) ∧
      (∀ P, P≠T → (bit P (lcol C inc v 0 0) + bit P (lcol C inc v 1 0) +
        bit P (lcol C inc v 2 0) + bit P (lcol C inc v 3 0) + c v)%2=0) := by
  obtain ⟨p,q,T,h₁,h₂,h₃,h₄,he⟩ := aligned _ _ (c v)
    (half_cover hc hi hv 0) (half_cover hc hi hv 1) (hc.cross v hv)
  obtain ⟨hA,hAp⟩ := half_info hc hi hv 0 p T h₁ h₂
  obtain ⟨hB,hBp⟩ := half_info hc hi hv 1 q T h₃ h₄
  refine ⟨T,?_,?_⟩
  · intro i hi t
    interval_cases i
    · exact (hA t).1
    · exact (hA t).2
    · exact (hB t).1
    · exact (hB t).2
  · intro P hP
    have e₁ := hAp P hP
    have e₂ := hBp P hP
    change (bit P (lcol C inc v 0 0)+bit P (lcol C inc v 1 0)+p.val)%2=1 at e₁
    change (bit P (lcol C inc v 2 0)+bit P (lcol C inc v 3 0)+q.val)%2=1 at e₂
    omega

def other (T : Fin 3) : Fin 3 := if T=0 then 1 else 0

lemma other_ne (T : Fin 3) : other T≠T := by revert T; decide +kernel

lemma bit_other : ∀ P T a b : Fin 3, P≠T → a≠T → b≠T → a≠b → (bit P a+1)%2=bit P b := by
  decide +kernel

lemma bit_decode {P T a b : Fin 3} (hP : P≠T) (ha : a≠T) (hb : b≠T) (h : a≠b) (s : Fin 2) :
    (bit P a+s.val)%2=bit P (if s=0 then a else b) := by
  fin_cases s
  · change (bit P a+0)%2=bit P a
    unfold bit
    split <;> decide
  · exact bit_other _ _ _ _ hP ha hb h

lemma predicted_eq : ∀ (T P a b d e : Fin 3) (s t : Fin 2),
    P≠T → a≠T → b≠T → d≠T → e≠T → a≠b → d≠e →
    (if s=0 then a else b)=(if t=0 then d else e) →
    (bit P a+s.val)%2=(bit P d+t.val)%2 := by
  intro T P a b d e s t hP ha hb hd he hab hde h
  rw [bit_decode hP ha hb hab,bit_decode hP hd he hde,h]

lemma all_edges_present {nb ne : ℕ} {inc : ℕ→ℕ→ℕ}
    (ht : ∀ j, j < ne → ((Finset.range nb ×ˢ Finset.range 4).filter (fun p=>inc p.1 p.2=j)).card=2)
    {e : ℕ} (he : e < ne) : ∃ v i, v < nb ∧ i < 4 ∧ inc v i=e := by
  have hpos : 0 < ((Finset.range nb ×ˢ Finset.range 4).filter (fun p=>inc p.1 p.2=e)).card := by rw [ht _ he]; decide
  obtain ⟨⟨v,i⟩,hx⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter,Finset.mem_product,Finset.mem_range,Finset.mem_range] at hx
  exact ⟨v,i,hx.1.1,hx.1.2,hx.2⟩

lemma lit_decode (C : ℕ→Fin 3) (e : ℕ) (s : Fin 2) :
    (if s=0 then C (lit e 0) else C (lit e 1))=C (lit e s) := by
  fin_cases s <;> rfl

lemma extract {nb ne : ℕ} {inc : ℕ→ℕ→ℕ} {c : ℕ→ℕ} {C : ℕ→Fin 3} {Mg : ℕ→ℕ→Prop}
    (hc : Proper nb ne inc c C)
    (hi : ∀ v i, v < nb → i < 4 → inc v i < ne)
    (ht : ∀ j, j < ne → ((Finset.range nb ×ˢ Finset.range 4).filter (fun p=>inc p.1 p.2=j)).card=2)
    (hn : ∀ u v, u < nb → v < nb → Relation.ReflTransGen (slotRel nb inc) u v)
    (hm : ∀ x y, Mg x y → x < 2*ne ∧ y < 2*ne ∧ x/2≠y/2)
    (merge : ∀ x y, Mg x y → C x=C y) :
    ∃ b : ℕ→ℕ,
      (∀ v, v < nb → (b (inc v 0)+b (inc v 1)+b (inc v 2)+b (inc v 3)+c v)%2=0) ∧
      (∀ x y, Mg x y → (b (x/2)+x%2)%2=(b (y/2)+y%2)%2) := by
  classical
  let T (v : ℕ) : Fin 3 := if hv : v < nb then (block_info hc hi hv).choose else 0
  have has (v : ℕ) (hv : v < nb) :
      (∀ i, i < 4 → ∀ t, lcol C inc v i t ≠ T v) ∧
      (∀ P, P≠T v → (bit P (lcol C inc v 0 0) + bit P (lcol C inc v 1 0) +
        bit P (lcol C inc v 2 0) + bit P (lcol C inc v 3 0) + c v)%2=0) := by
    simpa only [T,dif_pos hv] using (block_info hc hi hv).choose_spec
  have rel {u v} (h : slotRel nb inc u v) : T u=T v := by
    obtain ⟨hu,hv,i,hi',j,hj,e⟩ := h
    have hu₀ := (has u hu).1 i hi' (0:Fin 2)
    have hu₁ := (has u hu).1 i hi' (1:Fin 2)
    have hv₀ := (has v hv).1 j hj (0:Fin 2)
    have hv₁ := (has v hv).1 j hj (1:Fin 2)
    unfold lcol at hu₀ hu₁ hv₀ hv₁
    rw [←e] at hv₀ hv₁
    exact unique_missing _ _ _ _ (hc.sep _ (hi u i hu hi')) hu₀ hu₁ hv₀ hv₁
  have path {u v} (p : Relation.ReflTransGen (slotRel nb inc) u v) : T u=T v := by
    induction p with
    | refl => rfl
    | tail _ e hp => exact hp.trans (rel e)
  have reference {v : ℕ} (hv : v < nb) : T v=T 0 := path (hn v 0 hv (by omega))
  let P := other (T 0)
  let b (e : ℕ) := bit P (C (lit e 0))
  have absent {e : ℕ} (he : e < ne) (t : Fin 2) : C (lit e t)≠T 0 := by
    obtain ⟨v,i,hv,hi,eq⟩ := all_edges_present ht he
    have h := (has v hv).1 i hi t
    rwa [reference hv,lcol,eq] at h
  refine ⟨b,?_,?_⟩
  · intro v hv
    exact (has v hv).2 P (by rw [reference hv]; exact other_ne _)
  · intro x y h
    have ⟨hx,hy,_⟩ := hm x y h
    let s : Fin 2 := ⟨x%2,by omega⟩
    let t : Fin 2 := ⟨y%2,by omega⟩
    have hs : x/2 < ne := by omega
    have ht' : y/2 < ne := by omega
    have xcode : lit (x/2) s=x := by unfold lit s; dsimp; omega
    have ycode : lit (y/2) t=y := by unfold lit t; dsimp; omega
    have h₁ := (lit_decode C (x/2) s).trans (congrArg C xcode)
    have h₂ := (lit_decode C (y/2) t).trans (congrArg C ycode)
    exact predicted_eq (T 0) P _ _ _ _ s t (other_ne _) (absent hs 0) (absent hs 1)
      (absent ht' 0) (absent ht' 1) (hc.sep _ hs) (hc.sep _ ht')
      (h₁.trans ((merge x y h).trans h₂.symm))


def low (u : ℕ) : Fin 3 := ⟨u%2,by omega⟩
def high (u v : ℕ) : Fin 3 := if u%2=v%2 then low (u+1) else 2

lemma high_left (u v : ℕ) : high u v≠low u := by
  unfold high
  split <;> intro e <;> have h := congrArg Fin.val e
  · change (u+1)%2=u%2 at h
    omega
  · change 2=u%2 at h
    omega

lemma high_right (u v : ℕ) : high u v≠low v := by
  unfold high
  split <;> intro e <;> have h := congrArg Fin.val e
  · change (u+1)%2=v%2 at h
    omega
  · change 2=v%2 at h
    omega

lemma high_separated {a b c d : ℕ} (hd : (a+b)%2≠(c+d)%2) :
    high a b≠high c d := by
  unfold high
  by_cases ha : a%2=b%2 <;> by_cases hc : c%2=d%2
  · exfalso; omega
  · rw [if_pos ha,if_neg hc]
    intro e
    have h := congrArg Fin.val e
    change (a+1)%2=2 at h
    omega
  · rw [if_neg ha,if_pos hc]
    intro e
    have h := congrArg Fin.val e
    change 2=(c+1)%2 at h
    omega
  · exfalso; omega

def firstRaw (L : ℕ) (inc : ℕ→ℕ→ℕ) (s : ℕ→ℕ) (x : ℕ) :=
  s (inc ((x-L)/8) (2*((x-L)/4%2))) + (x-L)/2%2

def secondRaw (L : ℕ) (inc : ℕ→ℕ→ℕ) (s : ℕ→ℕ) (x : ℕ) :=
  s (inc ((x-L)/8) (2*((x-L)/4%2)+1)) + (x-L)%2

def makeColor (L : ℕ) (inc : ℕ→ℕ→ℕ) (s : ℕ→ℕ) (x : ℕ) : Fin 3 :=
  if x < L then low (s (x/2)+x%2) else high (firstRaw L inc s x) (secondRaw L inc s x)

lemma cross_bits (a b d e u₀ u₁ v₀ v₁ k : ℕ)
    (h : (a+b+d+e+k)%2=1) (h' : (u₀+u₁+v₀+v₁+k)%2=0) :
    (u₀+a+(u₁+b))%2≠(v₀+d+(v₁+e))%2 := by omega

lemma constructed {nb L : ℕ} {inc : ℕ→ℕ→ℕ} {c s : ℕ→ℕ}
    (hp : ∀ v, v < nb → (s (inc v 0)+s (inc v 1)+s (inc v 2)+s (inc v 3)+c v)%2=0)
    {x y : ℕ} (hxy : adj nb L inc c x y) : makeColor L inc s x≠makeColor L inc s y := by
  unfold adj at hxy
  rcases hxy with ⟨hx,hy,he,hn⟩ | ⟨hx,hy,_,h⟩ | ⟨hy,hx,_,h⟩ | ⟨hx,hy,hv,hb,h⟩
  · rw [makeColor,makeColor,if_pos hx,if_pos hy,he]
    intro e
    have he' := congrArg Fin.val e
    change (s (y/2)+x%2)%2=(s (y/2)+y%2)%2 at he'
    omega
  · rw [makeColor,makeColor,if_pos hx,if_neg (not_lt.mpr hy)]
    rcases h with ⟨he,hd⟩|⟨he,hd⟩
    · unfold firstRaw
      rw [he,←hd]
      exact (high_left _ _).symm
    · unfold secondRaw
      rw [he,←hd]
      exact (high_right _ _).symm
  · rw [makeColor,makeColor,if_neg (not_lt.mpr hx),if_pos hy]
    rcases h with ⟨he,hd⟩|⟨he,hd⟩
    · unfold firstRaw
      rw [he,←hd]
      exact high_left _ _
    · unfold secondRaw
      rw [he,←hd]
      exact high_right _ _
  · rw [makeColor,makeColor,if_neg (not_lt.mpr hx),if_neg (not_lt.mpr hy)]
    apply high_separated
    unfold firstRaw secondRaw
    rcases h with ⟨hh,hs,ha⟩|⟨hh,ha⟩
    · rw [←hv,←hh,←hs]
      have e₁ : (x-L)/2%2 < 2 := by omega
      have e₂ : (y-L)/2%2 < 2 := by omega
      omega
    · let w := (x-L)/8
      let h₁ := (x-L)/4%2
      let h₂ := (y-L)/4%2
      have bounds₁ : h₁ < 2 := by dsimp [h₁]; omega
      have bounds₂ : h₂ < 2 := by dsimp [h₂]; omega
      have hd : h₁≠h₂ := hh
      have opts : (h₁=0 ∧ h₂=1) ∨ (h₁=1 ∧ h₂=0) := by omega
      rw [←hv]
      change (s (inc w (2*h₁))+(x-L)/2%2+(s (inc w (2*h₁+1))+(x-L)%2))%2 ≠
        (s (inc w (2*h₂))+(y-L)/2%2+(s (inc w (2*h₂+1))+(y-L)%2))%2
      rcases opts with ⟨e₁,e₂⟩|⟨e₁,e₂⟩ <;> rw [e₁,e₂]
      · exact cross_bits _ _ _ _ _ _ _ _ (c w) ha (hp w hb)
      · have e := hp w hb
        exact cross_bits _ _ _ _ _ _ _ _ (c w) ha (by simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e)

end PEqualNP.Outside.L_lib_25755_aux

open PEqualNP.Outside.L_lib_25755_aux in
theorem PEqualNP.Outside.L_lib_25755 :
    ∀ (nb ne : ℕ) (inc : ℕ → ℕ → ℕ) (c : ℕ → ℕ) (Mg : ℕ → ℕ → Prop),
  (∀ v i : ℕ, v < nb → i < 4 → inc v i < ne) →
  (∀ j : ℕ, j < ne → ((Finset.range nb ×ˢ Finset.range 4).filter (fun p => inc p.1 p.2 = j)).card = 2) →
  (∀ u v : ℕ, u < nb → v < nb →
    Relation.ReflTransGen (fun a b : ℕ => a < nb ∧ b < nb ∧ ∃ i : ℕ, i < 4 ∧ ∃ i' : ℕ, i' < 4 ∧ inc a i = inc b i') u v) →
  let L := 2 * ne
  (∀ x y : ℕ, Mg x y → x < L ∧ y < L ∧ x / 2 ≠ y / 2) →
  let A : (ℕ → ℕ) → ℕ → ℕ → Prop := fun c x y =>
    (x < L ∧ y < L ∧ x / 2 = y / 2 ∧ x ≠ y) ∨
    (x < L ∧ L ≤ y ∧ (y - L) / 8 < nb ∧ ((inc ((y - L) / 8) (2 * ((y - L) / 4 % 2)) = x / 2 ∧ x % 2 = (y - L) / 2 % 2) ∨ (inc ((y - L) / 8) (2 * ((y - L) / 4 % 2) + 1) = x / 2 ∧ x % 2 = (y - L) % 2))) ∨
    (y < L ∧ L ≤ x ∧ (x - L) / 8 < nb ∧ ((inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) = y / 2 ∧ y % 2 = (x - L) / 2 % 2) ∨ (inc ((x - L) / 8) (2 * ((x - L) / 4 % 2) + 1) = y / 2 ∧ y % 2 = (x - L) % 2))) ∨
    (L ≤ x ∧ L ≤ y ∧ (x - L) / 8 = (y - L) / 8 ∧ (x - L) / 8 < nb ∧
      (((x - L) / 4 % 2 = (y - L) / 4 % 2 ∧ (x - L) % 2 = (y - L) % 2 ∧ (x - L) / 2 % 2 ≠ (y - L) / 2 % 2) ∨
       ((x - L) / 4 % 2 ≠ (y - L) / 4 % 2 ∧ ((x - L) / 2 % 2 + (x - L) % 2 + (y - L) / 2 % 2 + (y - L) % 2 + c ((x - L) / 8)) % 2 = 1)))
  ((∃ col : ℕ → Fin 3,
      (∀ x y : ℕ, x < L + 8 * nb → y < L + 8 * nb → A c x y → col x ≠ col y) ∧
      (∀ x y : ℕ, Mg x y → col x = col y)) ↔
   (∃ b : ℕ → ℕ,
      (∀ v : ℕ, v < nb → (b (inc v 0) + b (inc v 1) + b (inc v 2) + b (inc v 3) + c v) % 2 = 0) ∧
      (∀ x y : ℕ, Mg x y → (b (x / 2) + x % 2) % 2 = (b (y / 2) + y % 2) % 2))) := by
  intro nb ne inc c Mg hi ht hn L hm A
  constructor
  · rintro ⟨C,hC,hM⟩
    exact extract (proper_of hi hC) hi ht hn hm hM
  · rintro ⟨b,hb,hM⟩
    refine ⟨makeColor L inc b,?_,?_⟩
    · intro x y _ _ h
      exact constructed hb h
    · intro x y h
      have ⟨hx,hy,_⟩ := hm x y h
      rw [makeColor,makeColor,if_pos hx,if_pos hy]
      exact Fin.ext (hM x y h)
