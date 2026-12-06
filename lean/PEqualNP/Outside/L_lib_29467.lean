import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29467

abbrev V := Fin 23
def base : List (List ℕ) := [[1, 3], [2, 11], [0, 19], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [1, 2], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 2], [0, 20], [1, 21], [0, 22], [0, 1]]

def Fits (f : V → V) (r : ℕ) := ∀ v : V, r.testBit (23*v.val+(f v).val) = true

def row (v : V) := (2^23-1 : ℕ) <<< (23*v.val)

theorem rowBit (v x w : V) :
    (row v).testBit (23*x.val+w.val) = decide (x = v) := by
  simp only [row, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  have := w.isLt
  by_cases h : x = v
  · subst x; simp
  · have ne : x.val ≠ v.val := fun e => h (Fin.ext e)
    simp [h]
    omega

def join (v : V) (a b : ℕ) := (a &&& b) ||| (row v &&& (a ||| b))

theorem merge {f : V → V} (v : V) {a b : ℕ}
    (ha : ¬ Fits f a) (hb : ¬ Fits f b) : ¬ Fits f (join v a b) := by
  intro h
  have hh (x : V) := h x
  simp only [join, Nat.testBit_or, Nat.testBit_and, rowBit, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at hh
  by_cases hv : a.testBit (23*v.val+(f v).val) = true
  · apply ha; intro x
    rcases hh x with hx | ⟨rfl, _⟩
    · exact hx.1
    · exact hv
  · apply hb; intro x
    rcases hh x with hx | ⟨rfl, hx⟩
    · exact hx.2
    · exact hx.resolve_left hv

def closed (r m : ℕ) (v : V) : Bool :=
  !(m.testBit v) || (base.getD v []).any (fun w => m.testBit w) ||
    decide ((((r >>> (23*v.val)) &&& (2^23-1)) &&& m) =
      ((r >>> (23*v.val)) &&& (2^23-1)))

def valid (a b r : ℕ) : Bool :=
  a.testBit 3 && b.testBit 20 && decide (a &&& b = 0) &&
    (List.finRange 23).all (fun v => closed r a v && closed r b v)

def Walks (M : List (List ℕ)) := ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 20 ∧
  (∀ i, p (i+1) ∈ M.getD (p i) [] ∧ q (i+1) ∈ M.getD (q i) []) ∧
  (∀ i j, p i ≠ q j)

theorem walk {M : List (List ℕ)} {s m : ℕ} (hs : s < 23 ∧ m.testBit s)
    (step : ∀ v : V, m.testBit v → ∃ w ∈ M.getD v [], w < 23 ∧ m.testBit w) :
    ∃ p : ℕ → ℕ, p 0 = s ∧ (∀ i, p (i+1) ∈ M.getD (p i) []) ∧
      ∀ i, m.testBit (p i) := by
  let S := {v : ℕ // v < 23 ∧ m.testBit v}
  have next (x : S) : ∃ y : S, y.val ∈ M.getD x.val [] := by
    obtain ⟨w,hw,hy⟩ := step ⟨x.val,x.property.1⟩ x.property.2
    exact ⟨⟨w,hy⟩,hw⟩
  let p : ℕ → S := Nat.rec ⟨s,hs⟩ (fun _ x => (next x).choose)
  exact ⟨fun i => (p i).val,rfl,fun i => (next (p i)).choose_spec,fun i => (p i).property.2⟩

theorem witness {f : V → V} {M : List (List ℕ)}
    (hN : ∀ v : V, ∀ w ∈ base.getD v [], w ∈ M.getD v [])
    (hlt : ∀ v : V, ∀ w ∈ M.getD v [], w < 23)
    (hf : ∀ v : V, (f v).val ∈ M.getD v [])
    (a b r : ℕ) (ok : valid a b r) (fit : Fits f r) : Walks M := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, forall_const] at ok
  have step (m : ℕ) (cl : ∀ v, closed r m v = true) (v : V) (hv : m.testBit v) :
      ∃ w ∈ M.getD v [], w < 23 ∧ m.testBit w := by
    have h := cl v
    simp only [closed, hv, Bool.not_true, Bool.false_or, Bool.or_eq_true,
      List.any_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨w,hw,hm⟩ | eq
    · exact ⟨w,hN v w hw,hlt v w (hN v w hw),hm⟩
    · refine ⟨(f v).val,hf v,(f v).isLt,?_⟩
      have e := congrArg (fun n : ℕ => n.testBit (f v).val) eq
      have low : (2^23-1 : ℕ).testBit (f v).val = true := by
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (f v).isLt
      simpa only [Nat.testBit_and, Nat.testBit_shiftRight, fit v, low, Bool.true_and,
        Bool.and_true] using e
  obtain ⟨p,hp,ep,mp⟩ := walk ⟨by decide,ok.1.1.1⟩
    (step a (fun v => (ok.2 v).1))
  obtain ⟨q,hq,eq,mq⟩ := walk ⟨by decide,ok.1.1.2⟩
    (step b (fun v => (ok.2 v).2))
  refine ⟨p,q,hp,hq,fun i => ⟨ep i,eq i⟩,?_⟩
  intro i j he
  have h := congrArg (fun n : ℕ => n.testBit (q j)) ok.1.2
  have h' := mp i
  rw [he] at h'
  simp [h',mq j] at h

set_option maxHeartbeats 4000000 in
theorem certificate (f : V → V)
    (legal : ∀ v, f v ≠ v ∧ (f v).val ∉ base.getD v [])
    (leaf : ∀ a b r, valid a b r → ¬ Fits f r) : False := by
  have c3 := leaf 100345 1572870 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe061fe7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c4 := leaf 100363 7876612 0x1e0c013fffffffffffffffffffffffffffffffffffffffffffffffffffffffff031017fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c9 := leaf 1034 3147781 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00205300805 (by decide +kernel)
  have c10 := leaf 1034 7866372 0x1e02013ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc002057fffff (by decide +kernel)
  have c15 := leaf 1044538 3147781 0x1fffffffffffffffff1fe0743fc0ebfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc7f81d300805 (by decide +kernel)
  have c20 := leaf 108555 8015876 0x1e94013ffffffffffffffffffffffffffffffffffffffffe940100d405fa5004035017fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c21 := leaf 108555 8146948 0x1f14013fffffffffffffffffffffffffffffffffffffffff140100d405fc5004035017fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c35 := leaf 11 7876612 0x1e0c013ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00005ffffff (by decide +kernel)
  have c36 := leaf 112650 3162113 0x1ffffffffffffffffffffffffffffffffff81b80afffffffffffc0dc057ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb04001 (by decide +kernel)
  have c40 := leaf 120842 3153925 0x1ffffffffffffffffffffffffffffffffff81d80afffffffffffffffff81d80afffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb02005 (by decide +kernel)
  have c43 := leaf 124 1054723 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0001f3fffffffffff (by decide +kernel)
  have c44 := leaf 124938 3149825 0x1ffffffffffffffffffffffffffffffffff81e80afffffffffffffffffffffff03d015fffffffffffffffffffffffffffffffffffffffffffffffffffffffffb01001 (by decide +kernel)
  have c48 := leaf 129034 3145749 0x1ffffffffffffffffffffffffffffffffff81f80affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb00015 (by decide +kernel)
  have c50 := leaf 129034 3145829 0x1ffffffffffffffffffffffffffffffffff81f80affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb00065 (by decide +kernel)
  have c52 := leaf 129034 3146117 0x1ffffffffffffffffffffffffffffffffff81f80affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb00185 (by decide +kernel)
  have c55 := leaf 129034 3147269 0x1ffffffffffffffffffffffffffffffffff81f80affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb00605 (by decide +kernel)
  have c57 := leaf 129034 3276805 0x1ffffffffffffffffffffffffffffffffff81f80affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb20005 (by decide +kernel)
  have c58 := leaf 129034 3407873 0x1ffffffffffffffffffffffffffffffffff81f80affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb40001 (by decide +kernel)
  have c59 := leaf 129034 3670017 0x1ffffffffffffffffffffffffffffffffff81f80affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb80001 (by decide +kernel)
  have c60 := leaf 129034 7340033 0x1ffffffffffffffffffffffffffffffffff81f80afffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00001 (by decide +kernel)
  have c66 := leaf 131083 7866372 0x1e02013ffffffffffffffffffffffc10005ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc10005ffffff (by decide +kernel)
  have c77 := leaf 133131 7876612 0x1e0c013ffffffffffffffffffffffc10405fffffffffffffffffffffffffffff041017fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c83 := leaf 141323 7917572 0x1e34013ffffffffffffffffffffffc11405fffffffffffffffffc11405f8d004045017fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c115 := leaf 15 7342064 0x1c01fc3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc01fc3fffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c123 := leaf 15 7346160 0x1c05fc3ffffffffffffffffffffffffffffffffffffffffffffffffffff017f0ffffffc05fc3fffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c132 := leaf 15 7354352 0x1c0dfc3ffffffffffffffffffffffffffffffffffffffffffffff81bf87fffffffffffc0dfc3fffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c141 := leaf 15 7370736 0x1c1dfc3ffffffffffffffffffffffffffffffffffffffffc1dfc3fffffffffffffffffc1dfc3fffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c150 := leaf 15 7403504 0x1c3dfc3ffffffffffffffffffffffffffffffffffe1efe1fffffffffffffffffffffffc3dfc3fffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c159 := leaf 15 7469040 0x1c7dfc3fffffffffffffffffffffffffffff1f7f0fffffffffffffffffffffffffffffc7dfc3fffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c167 := leaf 15 7602160 0x1cfffc3fffffffffffffffffffffff9fff87ffffffffffffffffffffffffffffffffffcfffc3fffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c175 := leaf 15 7864304 0x1dfffc3fffffffffffffffffdfffc3ffffffffffffffffffffffffffffffffffffffffdfffc3fffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c178 := leaf 15 7876608 0x1e0c003ffffffffffffffffffffffffffffffffffffffffffffffc18007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c180 := leaf 15 7925760 0x1e3c003fffffffffffffffffffffffffffffffffff1e001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c184 := leaf 1564 1054723 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe001873fffffffffff (by decide +kernel)
  have c204 := leaf 174091 8212484 0x1f54013ffffffffffffffffffffffc15405fd5004055017f5401015405fd5004055017fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c206 := leaf 18443 7876612 0x1e0c013fffffffffffffffffffffffffffffffffffffffffffffffffffffffff009017fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c209 := leaf 196636 1054723 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0c0073fffffffffff (by decide +kernel)
  have c213 := leaf 202 3147781 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00065300805 (by decide +kernel)
  have c214 := leaf 202 7866372 0x1e02013ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000657fffff (by decide +kernel)
  have c233 := leaf 2106 7876612 0x1e0c013fffffffffffffffffffffffffffffffffffffffffffffffffffffffff001075fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c236 := leaf 2250 3149825 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff001195fffffffffffffffffffffffffffffffffffffffffffffffffffffffffb01001 (by decide +kernel)
  have c237 := leaf 2250 7876612 0x1e0c013fffffffffffffffffffffffffffffffffffffffffffffffffffffffff001195fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c238 := leaf 22538 3153925 0x1fffffffffffffffffffffffffffffffffffffffffffffe01602bfffff80580afffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb02005 (by decide +kernel)
  have c250 := leaf 24587 7866372 0x1e02013ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc03005ffffff (by decide +kernel)
  have c290 := leaf 262155 7866372 0x1e02013ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc20005ffffff (by decide +kernel)
  have c293 := leaf 262172 1054723 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe100073fffffffffff (by decide +kernel)
  have c302 := leaf 264203 7876612 0x1e0c013fffffffffffffffffffffffffffffffffffffffffffffffffffffffff081017fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c304 := leaf 26617 1572870 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe019fe7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c305 := leaf 26634 3149825 0x1fffffffffffffffffffffffffffffffffffffffffffffe01a02bfffffffffff00d015fffffffffffffffffffffffffffffffffffffffffffffffffffffffffb01001 (by decide +kernel)
  have c307 := leaf 26635 7901188 0x1e24013ffffffffffffffffffffffffffffffffffffffffffffffffffff8900400d017fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c309 := leaf 26635 8065028 0x1ec4013ffffffffffffffffffffffffffffffffffffffffffffffffffffb100400d017fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c310 := leaf 26635 8130564 0x1f04013ffffffffffffffffffffffffffffffffffffffffffffffffffffc100400d017fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c313 := leaf 272395 7917572 0x1e34013fffffffffffffffffffffffffffffffffffffffffffffc21405f8d004085017fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c315 := leaf 2826 3149825 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff001615fffffffffffffffffffffffffffffffffffffffffffffffffffffffffb01001 (by decide +kernel)
  have c316 := leaf 2826 7876612 0x1e0c013fffffffffffffffffffffffffffffffffffffffffffffffffffffffff001615fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c334 := leaf 29 1571010 0x1ffffffffffffffffffffffe5fe30bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c336 := leaf 29 1571586 0x1ffffffffffffffffffffffe5fec0bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c337 := leaf 29 1571842 0x1ffffffffffffffffffffffe5ff00bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c338 := leaf 29 1572866 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcc00017fffff (by decide +kernel)
  have c339 := leaf 29 1574914 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff301005fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c340 := leaf 29 1832962 0x1ffffffffffffffffffffffffffffcdfc017fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c341 := leaf 29 2095106 0x1ffffffffffffffffffffffe7fe00bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c350 := leaf 29 7340034 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800017fffff (by decide +kernel)
  have c351 := leaf 29 7342082 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe01005fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c352 := leaf 29 7346178 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff01802fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c354 := leaf 29 7862274 0x1fffffffffffffffffffffffdfe00bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c357 := leaf 305163 8081412 0x1ed4013ffffffffffffffffffffffffffffffffff095017ed401025405fb5004095017fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c360 := leaf 30730 3145749 0x1fffffffffffffffffffffffffffffffffffffffffffffe01e02bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb00015 (by decide +kernel)
  have c362 := leaf 30730 3145829 0x1fffffffffffffffffffffffffffffffffffffffffffffe01e02bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb00065 (by decide +kernel)
  have c364 := leaf 30730 3146117 0x1fffffffffffffffffffffffffffffffffffffffffffffe01e02bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb00185 (by decide +kernel)
  have c367 := leaf 30730 3147269 0x1fffffffffffffffffffffffffffffffffffffffffffffe01e02bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb00605 (by decide +kernel)
  have c368 := leaf 30730 3178501 0x1fffffffffffffffffffffffffffffffffffffffffffffe01e02bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb08005 (by decide +kernel)
  have c369 := leaf 30730 3211265 0x1fffffffffffffffffffffffffffffffffffffffffffffe01e02bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb10001 (by decide +kernel)
  have c371 := leaf 30730 3276805 0x1fffffffffffffffffffffffffffffffffffffffffffffe01e02bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb20005 (by decide +kernel)
  have c372 := leaf 30730 3407873 0x1fffffffffffffffffffffffffffffffffffffffffffffe01e02bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb40001 (by decide +kernel)
  have c373 := leaf 30730 3670017 0x1fffffffffffffffffffffffffffffffffffffffffffffe01e02bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb80001 (by decide +kernel)
  have c374 := leaf 30730 7340033 0x1fffffffffffffffffffffffffffffffffffffffffffffe01e02bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00001 (by decide +kernel)
  have c375 := leaf 3082 3149825 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff001815fffffffffffffffffffffffffffffffffffffffffffffffffffffffffb01001 (by decide +kernel)
  have c376 := leaf 3082 7876612 0x1e0c013fffffffffffffffffffffffffffffffffffffffffffffffffffffffff001815fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c388 := leaf 395257 1572870 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe181fe7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c395 := leaf 4107 7866372 0x1e02013ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00805ffffff (by decide +kernel)
  have c396 := leaf 412 1054723 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000673fffffffffff (by decide +kernel)
  have c408 := leaf 4196345 1572870 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff001fe7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c427 := leaf 456714 3211265 0x1ffffffffffffffffffffffe1be02bfffffffffff0df015ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb10001 (by decide +kernel)
  have c437 := leaf 49180 1054723 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe030073fffffffffff (by decide +kernel)
  have c442 := leaf 505866 3162113 0x1ffffffffffffffffffffffe1ee02bffffffffffffffffffffffc3dc057ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb04001 (by decide +kernel)
  have c449 := leaf 514106 3153925 0x1ffffffffffffffffffffffe1f60ebffffffffffffffffffffffffffff87d83afffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb02005 (by decide +kernel)
  have c453 := leaf 518202 3149825 0x1ffffffffffffffffffffffe1fa0ebffffffffffffffffffffffffffffffffff0fd075fffffffffffffffffffffffffffffffffffffffffffffffffffffffffb01001 (by decide +kernel)
  have c455 := leaf 520250 3147781 0x1ffffffffffffffffffffffe1fc0ebfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc3f81d300805 (by decide +kernel)
  have c461 := leaf 522298 3145733 0x1ffffffffffffffffffffffe1fe0ebfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb00005 (by decide +kernel)
  have c462 := leaf 522298 3670017 0x1ffffffffffffffffffffffe1fe0ebfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb80001 (by decide +kernel)
  have c474 := leaf 524302 3151873 0x1fffffffffffffffff10001dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb01801 (by decide +kernel)
  have c476 := leaf 524302 3170305 0x1fffffffffffffffff10001dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb06001 (by decide +kernel)
  have c483 := leaf 524302 7340033 0x1fffffffffffffffff10001dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00001 (by decide +kernel)
  have c488 := leaf 524412 1054723 0x1fffffffffffffffff1000f9fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c492 := leaf 524700 1054723 0x1fffffffffffffffff100339fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c502 := leaf 525852 1054723 0x1fffffffffffffffff100c39fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c504 := leaf 526329 1050630 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe201fe7fffffffffffffffffffffffffffffffffffffffe40201bfffffffffff (by decide +kernel)
  have c505 := leaf 526329 1060870 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe201fe7fffffffffffffffffffffffffffffffffffffffe40c01bfffffffffff (by decide +kernel)
  have c507 := leaf 526329 7340038 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe201fe7ffffffffffffffffffffffffffffffffffffffffc0001bfffffffffff (by decide +kernel)
  have c515 := leaf 526350 3147761 0x1fffffffffffffffff10101dfffffffffffffffffffffffffffffffffffffffffffffec01fc7fffffffffffffffffffffffffffffffffffffffffffffffffffb007f1 (by decide +kernel)
  have c516 := leaf 526350 3149825 0x1fffffffffffffffff10101dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb01001 (by decide +kernel)
  have c518 := leaf 526350 3170305 0x1fffffffffffffffff10101dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb06001 (by decide +kernel)
  have c520 := leaf 526350 3244033 0x1fffffffffffffffff10101dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb18001 (by decide +kernel)
  have c524 := leaf 526350 3538945 0x1fffffffffffffffff10101dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb60001 (by decide +kernel)
  have c525 := leaf 526350 7340033 0x1fffffffffffffffff10101dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00001 (by decide +kernel)
  have c526 := leaf 526364 1048579 0x1fffffffffffffffff101039fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc80001ffffff (by decide +kernel)
  have c530 := leaf 528462 3170305 0x1fffffffffffffffff10209dffffffffffffffffffffffffffffffffff88104efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb06001 (by decide +kernel)
  have c531 := leaf 528526 3170305 0x1fffffffffffffffff10211dffffffffffffffffffffffffffffffffff88108efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb06001 (by decide +kernel)
  have c532 := leaf 528654 3170305 0x1fffffffffffffffff10221dffffffffffffffffffffffffffffffffff88110efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb06001 (by decide +kernel)
  have c533 := leaf 528910 3170305 0x1fffffffffffffffff10241dffffffffffffffffffffffffffffffffff88120efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb06001 (by decide +kernel)
  have c534 := leaf 529422 3170305 0x1fffffffffffffffff10281dffffffffffffffffffffffffffffffffff88140efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb06001 (by decide +kernel)
  have c536 := leaf 532508 1054723 0x1fffffffffffffffff104039fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c544 := leaf 536590 3147761 0x1fffffffffffffffff10601dfffffffffffffffffffffffffffffffffffffffffffffec01fc7fffffffffffffffffffffffffffffffffffffffffffffffffffb007f1 (by decide +kernel)
  have c545 := leaf 536590 3162113 0x1fffffffffffffffff10601dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb04001 (by decide +kernel)
  have c547 := leaf 536590 3244033 0x1fffffffffffffffff10601dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb18001 (by decide +kernel)
  have c551 := leaf 536590 3538945 0x1fffffffffffffffff10601dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb60001 (by decide +kernel)
  have c552 := leaf 536590 7340033 0x1fffffffffffffffff10601dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00001 (by decide +kernel)
  have c553 := leaf 536604 1048579 0x1fffffffffffffffff106039fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc80001ffffff (by decide +kernel)
  have c554 := leaf 536604 1050627 0x1fffffffffffffffff106039ffffffffffffffffffffffffffffffffffffffff201007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c560 := leaf 573468 1054723 0x1fffffffffffffffff118039fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c562 := leaf 58 7866372 0x1e02013ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0001d7fffff (by decide +kernel)
  have c568 := leaf 6154 3145749 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffff80180afffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb00015 (by decide +kernel)
  have c570 := leaf 6154 3145829 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffff80180afffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb00065 (by decide +kernel)
  have c572 := leaf 6154 3146117 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffff80180afffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb00185 (by decide +kernel)
  have c575 := leaf 6154 3147269 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffff80180afffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb00605 (by decide +kernel)
  have c576 := leaf 6154 3153925 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffff80180afffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb02005 (by decide +kernel)
  have c577 := leaf 6154 3162113 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffff80180afffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb04001 (by decide +kernel)
  have c578 := leaf 6154 3178501 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffff80180afffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb08005 (by decide +kernel)
  have c579 := leaf 6154 3211265 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffff80180afffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb10001 (by decide +kernel)
  have c581 := leaf 6154 3276805 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffff80180afffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb20005 (by decide +kernel)
  have c582 := leaf 6154 3407873 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffff80180afffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb40001 (by decide +kernel)
  have c583 := leaf 6154 3670017 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffff80180afffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb80001 (by decide +kernel)
  have c584 := leaf 6154 7340033 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffff80180affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00001 (by decide +kernel)
  have c588 := leaf 6155 7872516 0x1e08013ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c590 := leaf 6155 7913476 0x1e30013ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c592 := leaf 6155 8060932 0x1ec0013ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c593 := leaf 6155 8126468 0x1f00013ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c613 := leaf 6815772 1054723 0x1a00073fffffffffffd00039fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c619 := leaf 720924 1054723 0x1fffffffffffffffff160039fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c621 := leaf 75787 7917572 0x1e34013fffffffffffffffffffffffffffffffffffffffffffffc09405f8d004025017fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c624 := leaf 778 3147781 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00185300805 (by decide +kernel)
  have c625 := leaf 778 7866372 0x1e02013ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc001857fffff (by decide +kernel)
  have c629 := leaf 786460 1054723 0x1fffffffffffffffff180039fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c631 := leaf 8185 1572870 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe007fe7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff (by decide +kernel)
  have c635 := leaf 96266 3178501 0x1ffffffffffffffffffffffffffffffffff81780afffffe05e02bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb08005 (by decide +kernel)
  have c637 := leaf 98315 7866372 0x1e02013ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0c005ffffff (by decide +kernel)
  have c645 : ¬ Fits f 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe201fe7ffffffffffffffffffffffffffffffffffffffffdffffbfffffffffff := (merge 2 (merge 2 (merge 2 (merge 2 (merge 2 (merge 2 (merge 2 (merge 2 c43 c505) c184) c209) c396) c437) c507) c293) c504)
  have c646 : ¬ Fits f 0x1fffffffffffffffff10001c1fe0ebfffffffffffffffffffffffffffffffffffffffec01fc7ffffffffffffffffffffffffffffffffffffffffffffffffffffffff5 := (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 c544 c547) c551) c474) c476) c483) c461) c462)
  have c647 : ¬ Fits f 0x1fffffffffffffffff1010381fc0ebffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfdb00805 := (merge 1 (merge 1 (merge 1 (merge 1 (merge 1 (merge 1 c455 c350) c213) c624) c9) c338) c526)
  have c648 : ¬ Fits f 0x1fffffffffffffffff1010181fc0ebfffffffffffffffffffffffffffffffffffffffec01fc7ffffffffffffffffffffffffffffffffffffffffffffffffbfdfffff5 := (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 c515 c518) c520) c524) c647) c462) c516) c525)
  have c649 : ¬ Fits f 0x1fffffffffffffffff1060303fc0ebffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfdb00805 := (merge 1 (merge 1 (merge 1 (merge 1 (merge 1 c15 c350) c213) c624) c9) c553)
  have c650 : ¬ Fits f 0x1fffffffffffffffff1060381fa0ebffffffffffffffffffffffffffffffffffffdff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffb01001 := (merge 11 (merge 11 (merge 11 (merge 11 (merge 11 (merge 11 c453 c351) c236) c315) c339) c375) c554)
  have c651 : ¬ Fits f 0x1fffffffffffffffff10201c1f60ebffffffffffffffffffffffffffffffdffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb02001 := (merge 12 (merge 12 (merge 12 (merge 12 (merge 12 (merge 12 c449 c352) c530) c531) c532) c533) c534)
  have c652 : ¬ Fits f 0x1fffffffffffffffff1020101f00ebffffffffffffffffffffffffffffffdffeffdff6c01fc7ffffffffffffffffffffffffffffffffffffffffffffffffbfdfffff5 := (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 c544 c547) c551) c649) c545) c552) c462) c650) c651)
  have c653 : ¬ Fits f 0x1a00073fffffffffffdffffc1f00ebffffffffffffffffffffffffffffffdffeffdff6c01fc7ffffffffffffffffffffffffffffffffffffffffffffffffbfdfffff5 := (merge 19 (merge 19 (merge 19 (merge 19 (merge 19 (merge 19 (merge 19 (merge 19 (merge 19 (merge 19 c488 c492) c502) c560) c619) c613) c536) c629) c646) c648) c652)
  have c654 : ¬ Fits f 0x1c02003fffffffffffffffffffffffdfffdfffffffffffffffffffffffffffffffffffcfffc3fffffffffffffffffffffffffffffffffffffffffffffc10005ffffff := (merge 17 (merge 17 c167 c66) c340)
  have c655 : ¬ Fits f 0x1c02003fffffffffffffffffffffffdfffdfffffffffffffffffffffffffffffffffffcfffc3ffffffffffffffffffffffffffffffffffffffffffffffffbfdffffff := (merge 1 (merge 1 (merge 1 (merge 1 (merge 1 (merge 1 (merge 1 (merge 1 (merge 1 (merge 1 c250 c350) c214) c562) c625) c637) c10) c290) c338) c395) c654)
  have c656 : ¬ Fits f 0x1e0c013ffffffffffffffffe1fc0ebffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfdb00805 := (merge 1 (merge 1 (merge 1 (merge 1 (merge 1 (merge 1 c455 c350) c213) c624) c9) c338) c35)
  have c657 : ¬ Fits f 0x1e0c013ffffffffffffffffe1f80ebffffffffffffffffffffffffffff80180a0fd075ffffffffffffffffffffffffffffffffffffffffffffffffffffffbfdfffff5 := (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 c570 c572) c575) c568) c576) c577) c578) c579) c581) c582) c583) c584) c453) c656)
  have c658 : ¬ Fits f 0x1e0c013ffffffffffffffffe1ec02bffffffffffffffffe0120283dc0500580a00d015ffffffffffffffffffffffffffffffffffffffffffffffffffffffbfdfffff5 := (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 c362 c364) c367) c360) c368) c369) c371) c372) c373) c374) c238) c305) c442) c656)
  have c659 : ¬ Fits f 0x1e0c013ffffffffffffffffe1bc02bfffff81080a0df01405e0280dc0501d80a03d015ffffffffffffffffffffffffffffffffffffffffffffffffffffffbfdfffff5 := (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 (merge 0 c50 c52) c55) c48) c57) c58) c59) c60) c36) c40) c44) c635) c427) c656)
  have c660 : ¬ Fits f 0x1c04003ffffffffffffffffe1bc02815405fdfffe05501405400005405015000015015c7dfc3ffffffffffffffffffffffffffffffffffffffffffffffffbfdfffff5 := (merge 16 (merge 16 c159 c204) c659)
  have c661 : ¬ Fits f 0x1c04003ffffffffffffffffe1bc02bdfffdfdfffe05501405400005405015000015015c7dfc3ffffffffffffffffffffffffffffffffffffffffffffffffbfdfffff5 := (merge 17 (merge 17 c167 c660) c340)
  have c662 : ¬ Fits f 0x1c04003ffffffffffffffffe1bc02bdfffdfdfffefdfff605400005405015000015015c3dfc3ffffffffffffffffffffffffffffffffffffffffffffffffbfdfffff5 := (merge 15 (merge 15 (merge 15 c150 c357) c180) c661)
  have c663 : ¬ Fits f 0x1c04003ffffffffffffffffe1ac02bdfffdfdfffefdfff7fdfff805405005000005015c1dfc3ffffffffffffffffffffffffffffffffffffffffffffffffbfdfffff5 := (merge 14 (merge 14 (merge 14 (merge 14 c141 c20) c658) c21) c662)
  have c664 : ¬ Fits f 0x1c34003fffffffffffffffffffffffdfffdfffffffffffffffffc11405f8d004045017cfffc3fffffffffffffffffffffffffffffffffffffffffffffffffffffffff := (merge 17 (merge 17 c167 c83) c340)
  have c665 : ¬ Fits f 0x1c04003ffffffffffffffffe1ac02bdfffdfdfffefdfff7fdfffbfdffd805000005015c0dfc3ffffffffffffffffffffffffffffffffffffffffffffffffbfdfffff5 := (merge 13 (merge 13 (merge 13 (merge 13 (merge 13 c132 c313) c178) c621) c664) c663)
  have c666 : ¬ Fits f 0x1c04003ffffffffffffffffe1a802bdfffdfdfffefdfff7fdfffbfdffdffdffe005015c05fc3ffffffffffffffffffffffffffffffffffffffffffffffffbfdfffff5 := (merge 12 (merge 12 (merge 12 (merge 12 (merge 12 c123 c309) c657) c307) c310) c665)
  have c667 : ¬ Fits f 0x1c0c003fffffffffffffffffffffffdfffdfffffffffffffffffffffffffffff041017cfffc3fffffffffffffffffffffffffffffffffffffffffffffffffffffffff := (merge 17 (merge 17 c167 c77) c340)
  have c668 : ¬ Fits f 0x1c04003ffffffffffffffffe1a802bdfffdfdfffefdfff7fdfffbfdffdffdffeffdff7c05fc3ffffffffffffffffffffffffffffffffffffffffffffffffbfdfffff5 := (merge 11 (merge 11 (merge 11 (merge 11 (merge 11 (merge 11 (merge 11 (merge 11 (merge 11 (merge 11 c4 c351) c233) c237) c316) c206) c302) c339) c376) c667) c666)
  have c669 : ¬ Fits f 0x1fffff3fffffffffffdffffc1a002bdfffdfdfffefdfff7fdfffbfdffdffdffeffdff6c01fc3ffffffffffffffffffffffffffffffffffffffffffffffffbfdfffff5 := (merge 22 (merge 22 (merge 22 (merge 22 (merge 22 (merge 22 (merge 22 c115 c590) c592) c588) c593) c655) c653) c668)
  have c670 : ¬ Fits f 0x1fffff3fffffffffffdffffc1f00c3ffffffffffffffffffffffffffffffdffeffdff6c01fc3ffffffffffffffffffffffffffffffffffffffffffffffffbfdfffff5 := (merge 22 c175 c653)
  have c671 : ¬ Fits f 0x1fffff3fffffffffffdffffdffffebdfffdfdfffefdfff7fdfffbfdffdffdffeffdff6c01fc3ffffffffffffffffffffffffffffffffffffffffffffffffbfdfffff5 := (merge 18 (merge 18 (merge 18 (merge 18 (merge 18 (merge 18 c334 c336) c354) c670) c337) c341) c669)
  have c672 : ¬ Fits f 0x1fffff3fffffffffffdffffdffffebdfffdfdfffefdfff7fdfffbfdffdffdffeffdff7ffffe7ffffffffffffffffffffffffffffffffffffffffdffffbffbfdfffff5 := (merge 10 (merge 10 (merge 10 (merge 10 (merge 10 (merge 10 c3 c304) c388) c631) c671) c408) c645)
  apply c672
  have h : ∀ v w : V, w ≠ v → w.val ∉ base.getD v [] →
      (0x1fffff3fffffffffffdffffdffffebdfffdfdfffefdfff7fdfffbfdffdffdffeffdff7ffffe7ffffffffffffffffffffffffffffffffffffffffdffffbffbfdfffff5 : ℕ).testBit (23*v.val+w.val) = true := by decide +kernel
  exact fun v => h v (f v) (legal v).1 (legal v).2

end PEqualNP.Outside.L_lib_29467

open PEqualNP.Outside.L_lib_29467

theorem PEqualNP.Outside.L_lib_29467 : (let N : List (List ℕ) := [[1, 3], [2, 11], [0, 19], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [1, 2], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 2], [0, 20], [1, 21], [0, 22], [0, 1]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 20 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  intro N M _ h
  have hN (v : V) := (h v v.isLt).1
  have bound (v : V) := (h v v.isLt).2.1
  have extra (v : V) : ∃ w : V, w.val ∈ M.getD v [] ∧ w ≠ v ∧ w.val ∉ base.getD v [] := by
    have len : ∀ u : V, (base.getD u []).length = 2 := by decide +kernel
    by_contra! hn
    have sub : (M.getD v []).toFinset ⊆ (base.getD v []).toFinset := by
      intro w hw
      have hm := List.mem_toFinset.mp hw
      obtain ⟨lt,ne⟩ := bound v w hm
      exact List.mem_toFinset.mpr (hn ⟨w,lt⟩ hm (fun e => ne (congrArg Fin.val e)))
    have := Finset.card_le_card sub
    have := (base.getD v []).toFinset_card_le
    have := len v
    have := (h v v.isLt).2.2
    omega
  let f := fun v => (extra v).choose
  by_contra hn
  apply certificate f (fun v => (extra v).choose_spec.2)
  intro a b r ok fit
  exact hn (witness hN (fun v w hw => (bound v w hw).1)
    (fun v => (extra v).choose_spec.1) a b r ok fit)
