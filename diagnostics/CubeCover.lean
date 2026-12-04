import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_181.CubeCover

abbrev X := Fin 8
abbrev M := Fin 256
def shift (x y : X) : X := ⟨(x.val ^^^ y.val) % 8, Nat.mod_lt _ (by decide)⟩
def marked (m : M) (x : X) : Bool := m.val.testBit x.val
def closed (m : M) : Prop := ∀ a b c : X,
  marked m a = true → marked m b = true → marked m c = true →
    marked m (shift (shift a b) c) = true
instance (m : M) : Decidable (closed m) := by unfold closed; infer_instance
def fits (i : X) (m : M) : Prop :=
  marked m 0 = decide (i = 0) ∧ marked m 1 = decide (i = 1) ∧
  marked m 2 = decide (i = 2) ∧ closed m
instance (i : X) (m : M) : Decidable (fits i m) := by unfold fits; infer_instance
def period (d : X) (m : M) : Prop := ∀ x : X, marked m x = marked m (shift x d)
instance (d : X) (m : M) : Decidable (period d m) := by unfold period; infer_instance
def covered (a b c : M) : Prop := ∀ x : X, marked a x = true ∨ marked b x = true ∨ marked c x = true
instance (a b c : M) : Decidable (covered a b c) := by unfold covered; infer_instance
def shares (a b c : M) : Prop := ∃ d : X, d ≠ 0 ∧ period d a ∧ period d b ∧ period d c
instance (a b c : M) : Decidable (shares a b c) := by unfold shares; infer_instance
def modes0 : List M := [1, 9, 17, 33, 65, 105, 129, 153]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem class0 : ∀ m : M, fits 0 m → m ∈ modes0 := by decide
def modes1 : List M := [2, 10, 18, 34, 66, 90, 130, 170]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem class1 : ∀ m : M, fits 1 m → m ∈ modes1 := by decide
def modes2 : List M := [4, 12, 20, 36, 60, 68, 132, 204]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem class2 : ∀ m : M, fits 2 m → m ∈ modes2 := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem table : (modes0.all fun a => modes1.all fun b => modes2.all fun c =>
    decide (covered a b c → shares a b c)) = true := by decide

theorem common_direction {a b c : M} (ha : fits 0 a) (hb : fits 1 b)
    (hc : fits 2 c) (h : covered a b c) : shares a b c := by
  have ta := List.all_eq_true.mp table a (class0 a ha)
  have tb := List.all_eq_true.mp ta b (class1 b hb)
  have tc := List.all_eq_true.mp tb c (class2 c hc)
  exact (of_decide_eq_true tc) h

def pinned {V : Type} (t : X → V → Bool) (m : M) (v : V) : Prop :=
  ∃ b : Bool, ∀ x : X, marked m x = true → t x v = b

private theorem stable {V : Type} {t : X → V → Bool} {m : M} {v : V} {d p : X}
    (h : pinned t m v) (per : period d m) (mp : marked m p = true)
    (aff : ∀ x y : X, (t x v ^^ t (shift x d) v) = (t y v ^^ t (shift y d) v)) :
    t 0 v = t d v := by
  obtain ⟨b,hb⟩ := h
  have mq : marked m (shift p d) = true := (per p).symm.trans mp
  have eqn := aff 0 p
  have hd : shift 0 d = d := by
    apply Fin.ext
    simp [shift, Nat.mod_eq_of_lt d.isLt]
  rw [hd,hb p mp,hb _ mq] at eqn
  cases b <;> cases hv : t 0 v <;> cases hw : t d v <;> simp_all

theorem no_cube {V : Type} (t : X → V → Bool) (inj : Function.Injective t)
    (aff : ∀ (d x y : X) (v : V), (t x v ^^ t (shift x d) v) = (t y v ^^ t (shift y d) v))
    (a b c : M) (ha : fits 0 a) (hb : fits 1 b) (hc : fits 2 c) (cov : covered a b c)
    (pin : ∀ v : V, pinned t a v ∨ pinned t b v ∨ pinned t c v) : False := by
  obtain ⟨d,hd,pa,pb,pc⟩ := common_direction ha hb hc cov
  apply hd
  apply inj
  funext v
  symm
  rcases pin v with h | h | h
  · exact stable h pa ha.1 (fun x y => aff d x y v)
  · exact stable h pb hb.2.1 (fun x y => aff d x y v)
  · exact stable h pc hc.2.2.1 (fun x y => aff d x y v)

end PEqualNP.Outside.L_pcx_181.CubeCover
