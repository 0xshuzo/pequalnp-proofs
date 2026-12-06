theorem PEqualNP.Outside.L_lib_28332 : (let N : List (List Nat) := [[11, 12], [13, 14], [3, 4], [4, 5], [5, 6], [6, 7], [15, 16], [8, 9], [9, 10], [17, 18], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [7, 8, 16], [7, 8], [0, 10, 18], [0, 10]]
¬ (∃ p q : Nat → Nat, p 0 = 14 ∧ q 0 = 15 ∧
      (∀ i : Nat, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : Nat, p i ≠ q j))) := by
  dsimp only
  rintro ⟨p, q, hp0, hq0, hstep, hpq⟩
  let P : Nat → Prop := fun x => ∃ i, p i = x
  let Q : Nat → Prop := fun x => ∃ j, q j = x
  let NP : Nat → Prop := fun x => ¬ P x
  let NQ : Nat → Prop := fun x => ¬ Q x
  have dne : ∀ {A : Prop}, ((A → False) → False) → A := fun h => Classical.byContradiction h
  have hD : ∀ x : Nat, P x → Q x → False :=
    fun x ⟨i, hi⟩ ⟨j, hj⟩ => hpq i j (hi.trans hj.symm)
  have sP : ∀ {x : Nat} {R : Prop}, P x →
      (∀ y, y ∈ ([[11, 12], [13, 14], [3, 4], [4, 5], [5, 6], [6, 7], [15, 16], [8, 9], [9, 10], [17, 18], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [7, 8, 16], [7, 8], [0, 10, 18], [0, 10]] : List (List Nat)).getD x [] → P y → R) → R :=
    fun ⟨i, hi⟩ k => k (p (i + 1)) (hi ▸ (hstep i).1) ⟨i + 1, rfl⟩
  have sQ : ∀ {x : Nat} {R : Prop}, Q x →
      (∀ y, y ∈ ([[11, 12], [13, 14], [3, 4], [4, 5], [5, 6], [6, 7], [15, 16], [8, 9], [9, 10], [17, 18], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [7, 8, 16], [7, 8], [0, 10, 18], [0, 10]] : List (List Nat)).getD x [] → Q y → R) → R :=
    fun ⟨j, hj⟩ k => k (q (j + 1)) (hj ▸ (hstep j).2) ⟨j + 1, rfl⟩
  have m0 : ∀ {y : Nat}, y ∈ ([] : List Nat) → False := fun h => nomatch h
  have mSP : ∀ {y a : Nat} {l : List Nat} {R : Prop},
      y ∈ a :: l → P y → (P a → R) → (y ∈ l → P y → R) → R :=
    fun h hz f g => match h with | List.Mem.head _ => f hz | List.Mem.tail _ t => g t hz
  have mSQ : ∀ {y a : Nat} {l : List Nat} {R : Prop},
      y ∈ a :: l → Q y → (Q a → R) → (y ∈ l → Q y → R) → R :=
    fun h hz f g => match h with | List.Mem.head _ => f hz | List.Mem.tail _ t => g t hz
  have k0:NP 14→False:=fun h=>h ⟨0,hp0⟩
  have k1:NQ 15→False:=fun h=>h ⟨0,hq0⟩
  have k2:P 0→Q 0→False:=hD 0
  have k3:P 0→NP 11→NP 12→False:=fun px b0 b1=>sP px (fun _ hy hz=>(fun hy hz=>mSP hy hz b0 (fun hy hz=>mSP hy hz b1 (fun h _=>m0 h))) hy hz)
  have k4:Q 0→NQ 11→NQ 12→False:=fun px b0 b1=>sQ px (fun _ hy hz=>(fun hy hz=>mSQ hy hz b0 (fun hy hz=>mSQ hy hz b1 (fun h _=>m0 h))) hy hz)
  have k5:P 1→Q 1→False:=hD 1
  have k6:Q 1→NQ 13→NQ 14→False:=fun px b0 b1=>sQ px (fun _ hy hz=>(fun hy hz=>mSQ hy hz b0 (fun hy hz=>mSQ hy hz b1 (fun h _=>m0 h))) hy hz)
  have k7:P 2→Q 2→False:=hD 2
  have k8:P 2→NP 3→NP 4→False:=fun px b0 b1=>sP px (fun _ hy hz=>(fun hy hz=>mSP hy hz b0 (fun hy hz=>mSP hy hz b1 (fun h _=>m0 h))) hy hz)
  have k9:Q 2→NQ 3→NQ 4→False:=fun px b0 b1=>sQ px (fun _ hy hz=>(fun hy hz=>mSQ hy hz b0 (fun hy hz=>mSQ hy hz b1 (fun h _=>m0 h))) hy hz)
  have k10:P 3→Q 3→False:=hD 3
  have k11:P 3→NP 4→NP 5→False:=fun px b0 b1=>sP px (fun _ hy hz=>(fun hy hz=>mSP hy hz b0 (fun hy hz=>mSP hy hz b1 (fun h _=>m0 h))) hy hz)
  have k12:Q 3→NQ 4→NQ 5→False:=fun px b0 b1=>sQ px (fun _ hy hz=>(fun hy hz=>mSQ hy hz b0 (fun hy hz=>mSQ hy hz b1 (fun h _=>m0 h))) hy hz)
  have k13:P 4→Q 4→False:=hD 4
  have k14:P 4→NP 5→NP 6→False:=fun px b0 b1=>sP px (fun _ hy hz=>(fun hy hz=>mSP hy hz b0 (fun hy hz=>mSP hy hz b1 (fun h _=>m0 h))) hy hz)
  have k15:Q 4→NQ 5→NQ 6→False:=fun px b0 b1=>sQ px (fun _ hy hz=>(fun hy hz=>mSQ hy hz b0 (fun hy hz=>mSQ hy hz b1 (fun h _=>m0 h))) hy hz)
  have k16:P 5→Q 5→False:=hD 5
  have k17:P 5→NP 6→NP 7→False:=fun px b0 b1=>sP px (fun _ hy hz=>(fun hy hz=>mSP hy hz b0 (fun hy hz=>mSP hy hz b1 (fun h _=>m0 h))) hy hz)
  have k18:Q 5→NQ 6→NQ 7→False:=fun px b0 b1=>sQ px (fun _ hy hz=>(fun hy hz=>mSQ hy hz b0 (fun hy hz=>mSQ hy hz b1 (fun h _=>m0 h))) hy hz)
  have k19:P 6→Q 6→False:=hD 6
  have k20:P 6→NP 15→NP 16→False:=fun px b0 b1=>sP px (fun _ hy hz=>(fun hy hz=>mSP hy hz b0 (fun hy hz=>mSP hy hz b1 (fun h _=>m0 h))) hy hz)
  have k21:P 7→Q 7→False:=hD 7
  have k22:P 7→NP 8→NP 9→False:=fun px b0 b1=>sP px (fun _ hy hz=>(fun hy hz=>mSP hy hz b0 (fun hy hz=>mSP hy hz b1 (fun h _=>m0 h))) hy hz)
  have k23:Q 7→NQ 8→NQ 9→False:=fun px b0 b1=>sQ px (fun _ hy hz=>(fun hy hz=>mSQ hy hz b0 (fun hy hz=>mSQ hy hz b1 (fun h _=>m0 h))) hy hz)
  have k24:P 8→Q 8→False:=hD 8
  have k25:P 8→NP 9→NP 10→False:=fun px b0 b1=>sP px (fun _ hy hz=>(fun hy hz=>mSP hy hz b0 (fun hy hz=>mSP hy hz b1 (fun h _=>m0 h))) hy hz)
  have k26:Q 8→NQ 9→NQ 10→False:=fun px b0 b1=>sQ px (fun _ hy hz=>(fun hy hz=>mSQ hy hz b0 (fun hy hz=>mSQ hy hz b1 (fun h _=>m0 h))) hy hz)
  have k27:P 9→Q 9→False:=hD 9
  have k28:P 9→NP 17→NP 18→False:=fun px b0 b1=>sP px (fun _ hy hz=>(fun hy hz=>mSP hy hz b0 (fun hy hz=>mSP hy hz b1 (fun h _=>m0 h))) hy hz)
  have k29:Q 9→NQ 17→NQ 18→False:=fun px b0 b1=>sQ px (fun _ hy hz=>(fun hy hz=>mSQ hy hz b0 (fun hy hz=>mSQ hy hz b1 (fun h _=>m0 h))) hy hz)
  have k30:P 10→Q 10→False:=hD 10
  have k31:P 10→NP 0→NP 1→False:=fun px b0 b1=>sP px (fun _ hy hz=>(fun hy hz=>mSP hy hz b0 (fun hy hz=>mSP hy hz b1 (fun h _=>m0 h))) hy hz)
  have k32:Q 10→NQ 0→NQ 1→False:=fun px b0 b1=>sQ px (fun _ hy hz=>(fun hy hz=>mSQ hy hz b0 (fun hy hz=>mSQ hy hz b1 (fun h _=>m0 h))) hy hz)
  have k33:P 11→NP 1→NP 2→NP 12→False:=fun px b0 b1 b2=>sP px (fun _ hy hz=>(fun hy hz=>mSP hy hz b0 (fun hy hz=>mSP hy hz b1 (fun hy hz=>mSP hy hz b2 (fun h _=>m0 h)))) hy hz)
  have k34:Q 11→NQ 1→NQ 2→NQ 12→False:=fun px b0 b1 b2=>sQ px (fun _ hy hz=>(fun hy hz=>mSQ hy hz b0 (fun hy hz=>mSQ hy hz b1 (fun hy hz=>mSQ hy hz b2 (fun h _=>m0 h)))) hy hz)
  have k35:P 12→NP 1→NP 2→False:=fun px b0 b1=>sP px (fun _ hy hz=>(fun hy hz=>mSP hy hz b0 (fun hy hz=>mSP hy hz b1 (fun h _=>m0 h))) hy hz)
  have k36:Q 12→NQ 1→NQ 2→False:=fun px b0 b1=>sQ px (fun _ hy hz=>(fun hy hz=>mSQ hy hz b0 (fun hy hz=>mSQ hy hz b1 (fun h _=>m0 h))) hy hz)
  have k37:Q 13→NQ 2→NQ 3→NQ 14→False:=fun px b0 b1 b2=>sQ px (fun _ hy hz=>(fun hy hz=>mSQ hy hz b0 (fun hy hz=>mSQ hy hz b1 (fun hy hz=>mSQ hy hz b2 (fun h _=>m0 h)))) hy hz)
  have k38:P 14→Q 14→False:=hD 14
  have k39:P 14→NP 2→NP 3→False:=fun px b0 b1=>sP px (fun _ hy hz=>(fun hy hz=>mSP hy hz b0 (fun hy hz=>mSP hy hz b1 (fun h _=>m0 h))) hy hz)
  have k40:P 15→Q 15→False:=hD 15
  have k41:Q 15→NQ 7→NQ 8→NQ 16→False:=fun px b0 b1 b2=>sQ px (fun _ hy hz=>(fun hy hz=>mSQ hy hz b0 (fun hy hz=>mSQ hy hz b1 (fun hy hz=>mSQ hy hz b2 (fun h _=>m0 h)))) hy hz)
  have k42:P 16→NP 7→NP 8→False:=fun px b0 b1=>sP px (fun _ hy hz=>(fun hy hz=>mSP hy hz b0 (fun hy hz=>mSP hy hz b1 (fun h _=>m0 h))) hy hz)
  have k43:Q 16→NQ 7→NQ 8→False:=fun px b0 b1=>sQ px (fun _ hy hz=>(fun hy hz=>mSQ hy hz b0 (fun hy hz=>mSQ hy hz b1 (fun h _=>m0 h))) hy hz)
  have k44:P 17→NP 0→NP 10→NP 18→False:=fun px b0 b1 b2=>sP px (fun _ hy hz=>(fun hy hz=>mSP hy hz b0 (fun hy hz=>mSP hy hz b1 (fun hy hz=>mSP hy hz b2 (fun h _=>m0 h)))) hy hz)
  have k45:Q 17→NQ 0→NQ 10→NQ 18→False:=fun px b0 b1 b2=>sQ px (fun _ hy hz=>(fun hy hz=>mSQ hy hz b0 (fun hy hz=>mSQ hy hz b1 (fun hy hz=>mSQ hy hz b2 (fun h _=>m0 h)))) hy hz)
  have k46:P 18→Q 18→False:=hD 18
  have k47:P 18→NP 0→NP 10→False:=fun px b0 b1=>sP px (fun _ hy hz=>(fun hy hz=>mSP hy hz b0 (fun hy hz=>mSP hy hz b1 (fun h _=>m0 h))) hy hz)
  have k48:Q 18→NQ 0→NQ 10→False:=fun px b0 b1=>sQ px (fun _ hy hz=>(fun hy hz=>mSQ hy hz b0 (fun hy hz=>mSQ hy hz b1 (fun h _=>m0 h))) hy hz)
  have k49:Q 14→False:=fun a0=>let u0:=dne (fun f=>k0 f);k38 u0 a0
  have k50:NP 2→NP 3→False:=fun a0 a1=>let u0:=dne (fun f=>k0 f);k39 u0 a0 a1
  have k51:P 15→False:=fun a0=>let u0:=dne (fun f=>k1 f);k40 a0 u0
  have k52:NQ 7→NQ 8→NQ 16→False:=fun a0 a1 a2=>let u0:=dne (fun f=>k1 f);k41 u0 a0 a1 a2
  have k53:NP 5→NP 6→False:=fun a0 a1=>let u0:=fun f=>k14 f a0 a1;let u1:=fun f=>k11 f u0 a0;let u2:=dne (fun f=>k50 f u1);k8 u2 u1 u0
  have k54:P 7→NP 9→False:=fun a0 a1=>let u0:=fun f=>k21 a0 f;let u1:=dne (fun f=>k22 a0 f a1);let u2:=fun f=>k24 u1 f;let u3:=fun f=>k43 f u0 u2;k52 u0 u2 u3
  have k55:NP 6→NP 7→False:=fun a0 a1=>let u0:=fun f=>k17 f a0 a1;k53 u0 a0
  have k56:NQ 2→NQ 1→Q 0→False:=fun a0 a1 a2=>let u0:=fun f=>k36 f a1 a0;let u1:=dne (fun f=>k4 a2 f u0);k34 u1 a1 a0 u0
  have k57:NP 9→Q 18→False:=fun a0 a1=>let u0:=fun f=>k51 f;let u1:=fun f=>k54 f a0;let u2:=dne (fun f=>k55 f u1);let u3:=fun f=>k19 u2 f;let u4:=dne (fun f=>k20 u2 u0 f);let u5:=dne (fun f=>k42 u4 u1 f);let u6:=dne (fun f=>k25 u5 a0 f);let u7:=fun f=>k30 u6 f;let u8:=dne (fun f=>k48 a1 f u7);let u9:=fun f=>k2 f u8;let u10:=dne (fun f=>k31 u6 u9 f);let u11:=fun f=>k5 u10 f;let u12:=dne (fun f=>k56 f u11 u8);let u13:=fun f=>k7 f u12;let u14:=dne (fun f=>k50 u13 f);let u15:=fun f=>k10 u14 f;let u16:=dne (fun f=>k9 u12 u15 f);let u17:=fun f=>k13 f u16;let u18:=dne (fun f=>k15 u16 f u3);let u19:=fun f=>k16 f u18;k11 u14 u17 u19
  have k58:NQ 8→NQ 9→False:=fun a0 a1=>let u0:=fun f=>k23 f a0 a1;let u1:=fun f=>k43 f u0 a0;k52 u0 a0 u1
  have k59:NP 2→Q 18→False:=fun a0 a1=>let u0:=fun f=>k46 f a1;let u1:=dne (fun f=>k57 f a1);let u2:=fun f=>k27 u1 f;let u3:=dne (fun f=>k28 u1 f u0);let u4:=dne (fun f=>k58 f u2);let u5:=dne (fun f=>k26 u4 u2 f);let u6:=fun f=>k30 f u5;let u7:=dne (fun f=>k44 u3 f u6 u0);let u8:=fun f=>k2 u7 f;let u9:=dne (fun f=>k32 u5 u8 f);let u10:=fun f=>k5 f u9;let u11:=fun f=>k35 f u10 a0;let u12:=dne (fun f=>k3 u7 f u11);k33 u12 u10 a0 u11
  have k60:Q 18→False:=fun a0=>let u0:=fun f=>k46 f a0;let u1:=fun f=>k49 f;let u2:=fun f=>k51 f;let u3:=dne (fun f=>k57 f a0);let u4:=dne (fun f=>k59 f a0);let u5:=fun f=>k7 u4 f;let u6:=fun f=>k27 u3 f;let u7:=dne (fun f=>k28 u3 f u0);let u8:=dne (fun f=>k58 f u6);let u9:=fun f=>k24 f u8;let u10:=dne (fun f=>k26 u8 u6 f);let u11:=fun f=>k30 f u10;let u12:=dne (fun f=>k44 u7 f u11 u0);let u13:=fun f=>k2 u12 f;let u14:=dne (fun f=>k32 u10 u13 f);let u15:=dne (fun f=>k6 u14 f u1);let u16:=dne (fun f=>k37 u15 u5 f u1);let u17:=fun f=>k10 f u16;let u18:=dne (fun f=>k8 u4 u17 f);let u19:=fun f=>k13 u18 f;let u20:=dne (fun f=>k12 u16 u19 f);let u21:=fun f=>k16 f u20;let u22:=dne (fun f=>k53 u21 f);let u23:=fun f=>k19 u22 f;let u24:=dne (fun f=>k20 u22 u2 f);let u25:=dne (fun f=>k42 u24 f u9);let u26:=dne (fun f=>k18 u20 u23 f);k21 u25 u26
  have k61:Q 10→NQ 0→P 2→NQ 2→False:=fun a0 a1 a2 a3=>let u0:=fun f=>k30 f a0;let u1:=dne (fun f=>k32 a0 a1 f);let u2:=fun f=>k49 f;let u3:=fun f=>k51 f;let u4:=dne (fun f=>k6 u1 f u2);let u5:=dne (fun f=>k37 u4 a3 f u2);let u6:=fun f=>k10 f u5;let u7:=dne (fun f=>k8 a2 u6 f);let u8:=fun f=>k13 u7 f;let u9:=dne (fun f=>k12 u5 u8 f);let u10:=fun f=>k16 f u9;let u11:=dne (fun f=>k53 u10 f);let u12:=fun f=>k19 u11 f;let u13:=dne (fun f=>k20 u11 u3 f);let u14:=dne (fun f=>k18 u9 u12 f);let u15:=fun f=>k21 f u14;let u16:=dne (fun f=>k42 u13 u15 f);let u17:=fun f=>k24 u16 f;let u18:=dne (fun f=>k25 u16 f u0);let u19:=fun f=>k27 u18 f;k58 u17 u19
  have k62:NQ 0→P 2→NQ 2→False:=fun a0 a1 a2=>let u0:=fun f=>k60 f;let u1:=fun f=>k61 f a0 a1 a2;let u2:=fun f=>k45 f a0 u1 u0;let u3:=fun f=>k29 f u2 u0;let u4:=dne (fun f=>k58 f u3);k26 u4 u3 u1
  have k63:NP 0→NP 1→False:=fun a0 a1=>let u0:=fun f=>k31 f a0 a1;let u1:=fun f=>k47 f a0 u0;let u2:=fun f=>k51 f;let u3:=fun f=>k44 f a0 u0 u1;let u4:=fun f=>k28 f u3 u1;let u5:=fun f=>k54 f u4;let u6:=dne (fun f=>k55 f u5);let u7:=dne (fun f=>k20 u6 u2 f);let u8:=fun f=>k25 f u4 u0;k42 u7 u5 u8
  have k64:NP 1→NQ 2→False:=fun a0 a1=>let u0:=dne (fun f=>k63 f a0);let u1:=fun f=>k2 u0 f;let u2:=fun f=>k62 u1 f a1;let u3:=fun f=>k35 f a0 u2;let u4:=dne (fun f=>k3 u0 f u3);k33 u4 a0 u2 u3
  have k65:NQ 2→False:=fun a0=>let u0:=fun f=>k60 f;let u1:=dne (fun f=>k64 f a0);let u2:=fun f=>k5 u1 f;let u3:=fun f=>k56 a0 u2 f;let u4:=fun f=>k32 f u3 u2;let u5:=fun f=>k45 f u3 u4 u0;let u6:=fun f=>k29 f u5 u0;let u7:=dne (fun f=>k58 f u6);k26 u7 u6 u4
  have k66:P 2→False:=fun a0=>let u0:=fun f=>k7 a0 f;k65 u0
  have k67:NP 3→False:=fun a0=>let u0:=dne (fun f=>k50 f a0);k66 u0
  have k68:Q 3→False:=fun a0=>let u0:=fun f=>k10 f a0;let u1:=dne (fun f=>k50 f u0);k66 u1
  have k69:NQ 4→False:=fun a0=>let u0:=dne (fun f=>k65 f);let u1:=fun f=>k68 f;k9 u0 u1 a0
  have k70:P 4→False:=fun a0=>let u0:=fun f=>k13 a0 f;k69 u0
  have k71:NP 5→False:=fun a0=>let u0:=dne (fun f=>k67 f);let u1:=fun f=>k70 f;k11 u0 u1 a0
  have k72:Q 5→False:=fun a0=>let u0:=fun f=>k16 f a0;k71 u0
  have k73:NQ 6→False:=fun a0=>let u0:=dne (fun f=>k69 f);let u1:=fun f=>k72 f;k15 u0 u1 a0
  have k74:P 6→False:=fun a0=>let u0:=fun f=>k19 a0 f;k73 u0
  have k75:NP 9→False:=fun a0=>let u0:=fun f=>k54 f a0;let u1:=dne (fun f=>k55 f u0);k74 u1
  have k76:Q 9→False:=fun a0=>let u0:=fun f=>k27 f a0;let u1:=fun f=>k54 f u0;let u2:=dne (fun f=>k55 f u1);k74 u2
  have k77:NQ 8→False:=fun a0=>let u0:=dne (fun f=>k58 a0 f);k76 u0
  have k78:NQ 10→False:=fun a0=>let u0:=fun f=>k76 f;let u1:=dne (fun f=>k77 f);k26 u1 u0 a0
  have k79:P 10→False:=fun a0=>let u0:=fun f=>k30 a0 f;k78 u0
  have k80:P 0→False:=fun a0=>let u0:=fun f=>k2 a0 f;let u1:=fun f=>k66 f;let u2:=dne (fun f=>k78 f);let u3:=dne (fun f=>k32 u2 u0 f);let u4:=fun f=>k5 f u3;let u5:=fun f=>k35 f u4 u1;let u6:=dne (fun f=>k3 a0 f u5);k33 u6 u4 u1 u5
  have k81:P 18→False:=fun a0=>let u0:=fun f=>k79 f;let u1:=fun f=>k80 f;k47 a0 u1 u0
  have k82:P 17→False:=fun a0=>let u0:=fun f=>k79 f;let u1:=fun f=>k80 f;let u2:=fun f=>k81 f;k44 a0 u1 u0 u2
  have k83:False:=let u0:=dne (fun f=>k75 f);let u1:=fun f=>k81 f;let u2:=fun f=>k82 f;k28 u0 u2 u1
  exact k83
