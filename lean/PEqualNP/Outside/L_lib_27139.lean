import Mathlib.Data.Nat.Notation

theorem PEqualNP.Outside.L_lib_27139 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 10), (0, 11), (0, 12), (0, 14), (1, 4), (1, 6), (1, 10), (1, 15), (2, 10), (2, 13), (2, 15), (3, 10), (3, 13), (3, 14), (3, 15), (4, 5), (4, 11), (4, 12), (4, 14), (5, 6), (5, 10), (6, 7), (6, 8), (6, 13), (6, 14), (7, 9), (7, 10), (8, 9), (8, 10), (8, 11), (8, 12), (9, 13), (9, 14), (9, 15), (11, 15), (12, 15)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE ⟨col, h⟩
  subst hE
  have e0 : col 0 ≠ col 10 := h (0, 10) (by decide)
  have e1 : col 0 ≠ col 11 := h (0, 11) (by decide)
  have e3 : col 0 ≠ col 14 := h (0, 14) (by decide)
  have e4 : col 1 ≠ col 4 := h (1, 4) (by decide)
  have e5 : col 1 ≠ col 6 := h (1, 6) (by decide)
  have e6 : col 1 ≠ col 10 := h (1, 10) (by decide)
  have e7 : col 1 ≠ col 15 := h (1, 15) (by decide)
  have e11 : col 3 ≠ col 10 := h (3, 10) (by decide)
  have e13 : col 3 ≠ col 14 := h (3, 14) (by decide)
  have e14 : col 3 ≠ col 15 := h (3, 15) (by decide)
  have e16 : col 4 ≠ col 11 := h (4, 11) (by decide)
  have e18 : col 4 ≠ col 14 := h (4, 14) (by decide)
  have e19 : col 5 ≠ col 6 := h (5, 6) (by decide)
  have e20 : col 5 ≠ col 10 := h (5, 10) (by decide)
  have e21 : col 6 ≠ col 7 := h (6, 7) (by decide)
  have e22 : col 6 ≠ col 8 := h (6, 8) (by decide)
  have e24 : col 6 ≠ col 14 := h (6, 14) (by decide)
  have e26 : col 7 ≠ col 10 := h (7, 10) (by decide)
  have e27 : col 8 ≠ col 9 := h (8, 9) (by decide)
  have e28 : col 8 ≠ col 10 := h (8, 10) (by decide)
  have e29 : col 8 ≠ col 11 := h (8, 11) (by decide)
  have e30 : col 8 ≠ col 12 := h (8, 12) (by decide)
  have e32 : col 9 ≠ col 14 := h (9, 14) (by decide)
  have e33 : col 9 ≠ col 15 := h (9, 15) (by decide)
  have e34 : col 11 ≠ col 15 := h (11, 15) (by decide)
  have e35 : col 12 ≠ col 15 := h (12, 15) (by decide)
  match c10 : col 10 with
  | ⟨0, _⟩ =>
    match c8 : col 8 with
    | ⟨0, _⟩ => exact e28 (c8.trans c10.symm)
    | ⟨1, _⟩ =>
      match c6 : col 6 with
      | ⟨0, _⟩ =>
        match c9 : col 9 with
        | ⟨0, _⟩ =>
          match c15 : col 15 with
          | ⟨0, _⟩ => exact e33 (c9.trans c15.symm)
          | ⟨1, _⟩ =>
            match c3 : col 3 with
            | ⟨0, _⟩ => exact e11 (c3.trans c10.symm)
            | ⟨1, _⟩ => exact e14 (c3.trans c15.symm)
            | ⟨2, _⟩ =>
              match c14 : col 14 with
              | ⟨0, _⟩ => exact e24 (c6.trans c14.symm)
              | ⟨1, _⟩ =>
                match c0 : col 0 with
                | ⟨0, _⟩ => exact e0 (c0.trans c10.symm)
                | ⟨1, _⟩ => exact e3 (c0.trans c14.symm)
                | ⟨2, _⟩ =>
                  match c1 : col 1 with
                  | ⟨0, _⟩ => exact e6 (c1.trans c10.symm)
                  | ⟨1, _⟩ => exact e7 (c1.trans c15.symm)
                  | ⟨2, _⟩ =>
                    match c4 : col 4 with
                    | ⟨0, _⟩ =>
                      match c11 : col 11 with
                      | ⟨0, _⟩ => exact e16 (c4.trans c11.symm)
                      | ⟨1, _⟩ => exact e29 (c8.trans c11.symm)
                      | ⟨2, _⟩ => exact e1 (c0.trans c11.symm)
                    | ⟨1, _⟩ => exact e18 (c4.trans c14.symm)
                    | ⟨2, _⟩ => exact e4 (c1.trans c4.symm)
              | ⟨2, _⟩ => exact e13 (c3.trans c14.symm)
          | ⟨2, _⟩ =>
            match c3 : col 3 with
            | ⟨0, _⟩ => exact e11 (c3.trans c10.symm)
            | ⟨1, _⟩ =>
              match c11 : col 11 with
              | ⟨0, _⟩ =>
                match c12 : col 12 with
                | ⟨0, _⟩ =>
                  match c14 : col 14 with
                  | ⟨0, _⟩ => exact e24 (c6.trans c14.symm)
                  | ⟨1, _⟩ => exact e13 (c3.trans c14.symm)
                  | ⟨2, _⟩ =>
                    match c4 : col 4 with
                    | ⟨0, _⟩ => exact e16 (c4.trans c11.symm)
                    | ⟨1, _⟩ =>
                      match c1 : col 1 with
                      | ⟨0, _⟩ => exact e6 (c1.trans c10.symm)
                      | ⟨1, _⟩ => exact e4 (c1.trans c4.symm)
                      | ⟨2, _⟩ => exact e7 (c1.trans c15.symm)
                    | ⟨2, _⟩ => exact e18 (c4.trans c14.symm)
                | ⟨1, _⟩ => exact e30 (c8.trans c12.symm)
                | ⟨2, _⟩ => exact e35 (c12.trans c15.symm)
              | ⟨1, _⟩ => exact e29 (c8.trans c11.symm)
              | ⟨2, _⟩ => exact e34 (c11.trans c15.symm)
            | ⟨2, _⟩ => exact e14 (c3.trans c15.symm)
        | ⟨1, _⟩ => exact e27 (c8.trans c9.symm)
        | ⟨2, _⟩ =>
          match c14 : col 14 with
          | ⟨0, _⟩ => exact e24 (c6.trans c14.symm)
          | ⟨1, _⟩ =>
            match c0 : col 0 with
            | ⟨0, _⟩ => exact e0 (c0.trans c10.symm)
            | ⟨1, _⟩ => exact e3 (c0.trans c14.symm)
            | ⟨2, _⟩ =>
              match c3 : col 3 with
              | ⟨0, _⟩ => exact e11 (c3.trans c10.symm)
              | ⟨1, _⟩ => exact e13 (c3.trans c14.symm)
              | ⟨2, _⟩ =>
                match c11 : col 11 with
                | ⟨0, _⟩ =>
                  match c4 : col 4 with
                  | ⟨0, _⟩ => exact e16 (c4.trans c11.symm)
                  | ⟨1, _⟩ => exact e18 (c4.trans c14.symm)
                  | ⟨2, _⟩ =>
                    match c15 : col 15 with
                    | ⟨0, _⟩ => exact e34 (c11.trans c15.symm)
                    | ⟨1, _⟩ =>
                      match c1 : col 1 with
                      | ⟨0, _⟩ => exact e6 (c1.trans c10.symm)
                      | ⟨1, _⟩ => exact e7 (c1.trans c15.symm)
                      | ⟨2, _⟩ => exact e4 (c1.trans c4.symm)
                    | ⟨2, _⟩ => exact e33 (c9.trans c15.symm)
                | ⟨1, _⟩ => exact e29 (c8.trans c11.symm)
                | ⟨2, _⟩ => exact e1 (c0.trans c11.symm)
          | ⟨2, _⟩ => exact e32 (c9.trans c14.symm)
      | ⟨1, _⟩ => exact e22 (c6.trans c8.symm)
      | ⟨2, _⟩ =>
        match c1 : col 1 with
        | ⟨0, _⟩ => exact e6 (c1.trans c10.symm)
        | ⟨1, _⟩ =>
          match c5 : col 5 with
          | ⟨0, _⟩ => exact e20 (c5.trans c10.symm)
          | ⟨1, _⟩ =>
            match c7 : col 7 with
            | ⟨0, _⟩ => exact e26 (c7.trans c10.symm)
            | ⟨1, _⟩ =>
              match c15 : col 15 with
              | ⟨0, _⟩ =>
                match c9 : col 9 with
                | ⟨0, _⟩ => exact e33 (c9.trans c15.symm)
                | ⟨1, _⟩ => exact e27 (c8.trans c9.symm)
                | ⟨2, _⟩ =>
                  match c11 : col 11 with
                  | ⟨0, _⟩ => exact e34 (c11.trans c15.symm)
                  | ⟨1, _⟩ => exact e29 (c8.trans c11.symm)
                  | ⟨2, _⟩ =>
                    match c0 : col 0 with
                    | ⟨0, _⟩ => exact e0 (c0.trans c10.symm)
                    | ⟨1, _⟩ =>
                      match c4 : col 4 with
                      | ⟨0, _⟩ =>
                        match c14 : col 14 with
                        | ⟨0, _⟩ => exact e18 (c4.trans c14.symm)
                        | ⟨1, _⟩ => exact e3 (c0.trans c14.symm)
                        | ⟨2, _⟩ => exact e24 (c6.trans c14.symm)
                      | ⟨1, _⟩ => exact e4 (c1.trans c4.symm)
                      | ⟨2, _⟩ => exact e16 (c4.trans c11.symm)
                    | ⟨2, _⟩ => exact e1 (c0.trans c11.symm)
              | ⟨1, _⟩ => exact e7 (c1.trans c15.symm)
              | ⟨2, _⟩ =>
                match c3 : col 3 with
                | ⟨0, _⟩ => exact e11 (c3.trans c10.symm)
                | ⟨1, _⟩ =>
                  match c14 : col 14 with
                  | ⟨0, _⟩ =>
                    match c9 : col 9 with
                    | ⟨0, _⟩ => exact e32 (c9.trans c14.symm)
                    | ⟨1, _⟩ => exact e27 (c8.trans c9.symm)
                    | ⟨2, _⟩ => exact e33 (c9.trans c15.symm)
                  | ⟨1, _⟩ => exact e13 (c3.trans c14.symm)
                  | ⟨2, _⟩ => exact e24 (c6.trans c14.symm)
                | ⟨2, _⟩ => exact e14 (c3.trans c15.symm)
            | ⟨2, _⟩ => exact e21 (c6.trans c7.symm)
          | ⟨2, _⟩ => exact e19 (c5.trans c6.symm)
        | ⟨2, _⟩ => exact e5 (c1.trans c6.symm)
    | ⟨2, _⟩ =>
      match c6 : col 6 with
      | ⟨0, _⟩ =>
        match c9 : col 9 with
        | ⟨0, _⟩ =>
          match c15 : col 15 with
          | ⟨0, _⟩ => exact e33 (c9.trans c15.symm)
          | ⟨1, _⟩ =>
            match c3 : col 3 with
            | ⟨0, _⟩ => exact e11 (c3.trans c10.symm)
            | ⟨1, _⟩ => exact e14 (c3.trans c15.symm)
            | ⟨2, _⟩ =>
              match c11 : col 11 with
              | ⟨0, _⟩ =>
                match c12 : col 12 with
                | ⟨0, _⟩ =>
                  match c14 : col 14 with
                  | ⟨0, _⟩ => exact e24 (c6.trans c14.symm)
                  | ⟨1, _⟩ =>
                    match c4 : col 4 with
                    | ⟨0, _⟩ => exact e16 (c4.trans c11.symm)
                    | ⟨1, _⟩ => exact e18 (c4.trans c14.symm)
                    | ⟨2, _⟩ =>
                      match c1 : col 1 with
                      | ⟨0, _⟩ => exact e6 (c1.trans c10.symm)
                      | ⟨1, _⟩ => exact e7 (c1.trans c15.symm)
                      | ⟨2, _⟩ => exact e4 (c1.trans c4.symm)
                  | ⟨2, _⟩ => exact e13 (c3.trans c14.symm)
                | ⟨1, _⟩ => exact e35 (c12.trans c15.symm)
                | ⟨2, _⟩ => exact e30 (c8.trans c12.symm)
              | ⟨1, _⟩ => exact e34 (c11.trans c15.symm)
              | ⟨2, _⟩ => exact e29 (c8.trans c11.symm)
          | ⟨2, _⟩ =>
            match c3 : col 3 with
            | ⟨0, _⟩ => exact e11 (c3.trans c10.symm)
            | ⟨1, _⟩ =>
              match c14 : col 14 with
              | ⟨0, _⟩ => exact e24 (c6.trans c14.symm)
              | ⟨1, _⟩ => exact e13 (c3.trans c14.symm)
              | ⟨2, _⟩ =>
                match c0 : col 0 with
                | ⟨0, _⟩ => exact e0 (c0.trans c10.symm)
                | ⟨1, _⟩ =>
                  match c1 : col 1 with
                  | ⟨0, _⟩ => exact e6 (c1.trans c10.symm)
                  | ⟨1, _⟩ =>
                    match c4 : col 4 with
                    | ⟨0, _⟩ =>
                      match c11 : col 11 with
                      | ⟨0, _⟩ => exact e16 (c4.trans c11.symm)
                      | ⟨1, _⟩ => exact e1 (c0.trans c11.symm)
                      | ⟨2, _⟩ => exact e29 (c8.trans c11.symm)
                    | ⟨1, _⟩ => exact e4 (c1.trans c4.symm)
                    | ⟨2, _⟩ => exact e18 (c4.trans c14.symm)
                  | ⟨2, _⟩ => exact e7 (c1.trans c15.symm)
                | ⟨2, _⟩ => exact e3 (c0.trans c14.symm)
            | ⟨2, _⟩ => exact e14 (c3.trans c15.symm)
        | ⟨1, _⟩ =>
          match c14 : col 14 with
          | ⟨0, _⟩ => exact e24 (c6.trans c14.symm)
          | ⟨1, _⟩ => exact e32 (c9.trans c14.symm)
          | ⟨2, _⟩ =>
            match c0 : col 0 with
            | ⟨0, _⟩ => exact e0 (c0.trans c10.symm)
            | ⟨1, _⟩ =>
              match c3 : col 3 with
              | ⟨0, _⟩ => exact e11 (c3.trans c10.symm)
              | ⟨1, _⟩ =>
                match c11 : col 11 with
                | ⟨0, _⟩ =>
                  match c4 : col 4 with
                  | ⟨0, _⟩ => exact e16 (c4.trans c11.symm)
                  | ⟨1, _⟩ =>
                    match c15 : col 15 with
                    | ⟨0, _⟩ => exact e34 (c11.trans c15.symm)
                    | ⟨1, _⟩ => exact e33 (c9.trans c15.symm)
                    | ⟨2, _⟩ =>
                      match c1 : col 1 with
                      | ⟨0, _⟩ => exact e6 (c1.trans c10.symm)
                      | ⟨1, _⟩ => exact e4 (c1.trans c4.symm)
                      | ⟨2, _⟩ => exact e7 (c1.trans c15.symm)
                  | ⟨2, _⟩ => exact e18 (c4.trans c14.symm)
                | ⟨1, _⟩ => exact e1 (c0.trans c11.symm)
                | ⟨2, _⟩ => exact e29 (c8.trans c11.symm)
              | ⟨2, _⟩ => exact e13 (c3.trans c14.symm)
            | ⟨2, _⟩ => exact e3 (c0.trans c14.symm)
        | ⟨2, _⟩ => exact e27 (c8.trans c9.symm)
      | ⟨1, _⟩ =>
        match c1 : col 1 with
        | ⟨0, _⟩ => exact e6 (c1.trans c10.symm)
        | ⟨1, _⟩ => exact e5 (c1.trans c6.symm)
        | ⟨2, _⟩ =>
          match c5 : col 5 with
          | ⟨0, _⟩ => exact e20 (c5.trans c10.symm)
          | ⟨1, _⟩ => exact e19 (c5.trans c6.symm)
          | ⟨2, _⟩ =>
            match c7 : col 7 with
            | ⟨0, _⟩ => exact e26 (c7.trans c10.symm)
            | ⟨1, _⟩ => exact e21 (c6.trans c7.symm)
            | ⟨2, _⟩ =>
              match c15 : col 15 with
              | ⟨0, _⟩ =>
                match c9 : col 9 with
                | ⟨0, _⟩ => exact e33 (c9.trans c15.symm)
                | ⟨1, _⟩ =>
                  match c11 : col 11 with
                  | ⟨0, _⟩ => exact e34 (c11.trans c15.symm)
                  | ⟨1, _⟩ =>
                    match c0 : col 0 with
                    | ⟨0, _⟩ => exact e0 (c0.trans c10.symm)
                    | ⟨1, _⟩ => exact e1 (c0.trans c11.symm)
                    | ⟨2, _⟩ =>
                      match c4 : col 4 with
                      | ⟨0, _⟩ =>
                        match c14 : col 14 with
                        | ⟨0, _⟩ => exact e18 (c4.trans c14.symm)
                        | ⟨1, _⟩ => exact e24 (c6.trans c14.symm)
                        | ⟨2, _⟩ => exact e3 (c0.trans c14.symm)
                      | ⟨1, _⟩ => exact e16 (c4.trans c11.symm)
                      | ⟨2, _⟩ => exact e4 (c1.trans c4.symm)
                  | ⟨2, _⟩ => exact e29 (c8.trans c11.symm)
                | ⟨2, _⟩ => exact e27 (c8.trans c9.symm)
              | ⟨1, _⟩ =>
                match c3 : col 3 with
                | ⟨0, _⟩ => exact e11 (c3.trans c10.symm)
                | ⟨1, _⟩ => exact e14 (c3.trans c15.symm)
                | ⟨2, _⟩ =>
                  match c14 : col 14 with
                  | ⟨0, _⟩ =>
                    match c9 : col 9 with
                    | ⟨0, _⟩ => exact e32 (c9.trans c14.symm)
                    | ⟨1, _⟩ => exact e33 (c9.trans c15.symm)
                    | ⟨2, _⟩ => exact e27 (c8.trans c9.symm)
                  | ⟨1, _⟩ => exact e24 (c6.trans c14.symm)
                  | ⟨2, _⟩ => exact e13 (c3.trans c14.symm)
              | ⟨2, _⟩ => exact e7 (c1.trans c15.symm)
      | ⟨2, _⟩ => exact e22 (c6.trans c8.symm)
  | ⟨1, _⟩ =>
    match c8 : col 8 with
    | ⟨0, _⟩ =>
      match c6 : col 6 with
      | ⟨0, _⟩ => exact e22 (c6.trans c8.symm)
      | ⟨1, _⟩ =>
        match c9 : col 9 with
        | ⟨0, _⟩ => exact e27 (c8.trans c9.symm)
        | ⟨1, _⟩ =>
          match c15 : col 15 with
          | ⟨0, _⟩ =>
            match c3 : col 3 with
            | ⟨0, _⟩ => exact e14 (c3.trans c15.symm)
            | ⟨1, _⟩ => exact e11 (c3.trans c10.symm)
            | ⟨2, _⟩ =>
              match c14 : col 14 with
              | ⟨0, _⟩ =>
                match c0 : col 0 with
                | ⟨0, _⟩ => exact e3 (c0.trans c14.symm)
                | ⟨1, _⟩ => exact e0 (c0.trans c10.symm)
                | ⟨2, _⟩ =>
                  match c1 : col 1 with
                  | ⟨0, _⟩ => exact e7 (c1.trans c15.symm)
                  | ⟨1, _⟩ => exact e6 (c1.trans c10.symm)
                  | ⟨2, _⟩ =>
                    match c4 : col 4 with
                    | ⟨0, _⟩ => exact e18 (c4.trans c14.symm)
                    | ⟨1, _⟩ =>
                      match c11 : col 11 with
                      | ⟨0, _⟩ => exact e29 (c8.trans c11.symm)
                      | ⟨1, _⟩ => exact e16 (c4.trans c11.symm)
                      | ⟨2, _⟩ => exact e1 (c0.trans c11.symm)
                    | ⟨2, _⟩ => exact e4 (c1.trans c4.symm)
              | ⟨1, _⟩ => exact e24 (c6.trans c14.symm)
              | ⟨2, _⟩ => exact e13 (c3.trans c14.symm)
          | ⟨1, _⟩ => exact e33 (c9.trans c15.symm)
          | ⟨2, _⟩ =>
            match c3 : col 3 with
            | ⟨0, _⟩ =>
              match c11 : col 11 with
              | ⟨0, _⟩ => exact e29 (c8.trans c11.symm)
              | ⟨1, _⟩ =>
                match c12 : col 12 with
                | ⟨0, _⟩ => exact e30 (c8.trans c12.symm)
                | ⟨1, _⟩ =>
                  match c14 : col 14 with
                  | ⟨0, _⟩ => exact e13 (c3.trans c14.symm)
                  | ⟨1, _⟩ => exact e24 (c6.trans c14.symm)
                  | ⟨2, _⟩ =>
                    match c4 : col 4 with
                    | ⟨0, _⟩ =>
                      match c1 : col 1 with
                      | ⟨0, _⟩ => exact e4 (c1.trans c4.symm)
                      | ⟨1, _⟩ => exact e6 (c1.trans c10.symm)
                      | ⟨2, _⟩ => exact e7 (c1.trans c15.symm)
                    | ⟨1, _⟩ => exact e16 (c4.trans c11.symm)
                    | ⟨2, _⟩ => exact e18 (c4.trans c14.symm)
                | ⟨2, _⟩ => exact e35 (c12.trans c15.symm)
              | ⟨2, _⟩ => exact e34 (c11.trans c15.symm)
            | ⟨1, _⟩ => exact e11 (c3.trans c10.symm)
            | ⟨2, _⟩ => exact e14 (c3.trans c15.symm)
        | ⟨2, _⟩ =>
          match c14 : col 14 with
          | ⟨0, _⟩ =>
            match c0 : col 0 with
            | ⟨0, _⟩ => exact e3 (c0.trans c14.symm)
            | ⟨1, _⟩ => exact e0 (c0.trans c10.symm)
            | ⟨2, _⟩ =>
              match c3 : col 3 with
              | ⟨0, _⟩ => exact e13 (c3.trans c14.symm)
              | ⟨1, _⟩ => exact e11 (c3.trans c10.symm)
              | ⟨2, _⟩ =>
                match c11 : col 11 with
                | ⟨0, _⟩ => exact e29 (c8.trans c11.symm)
                | ⟨1, _⟩ =>
                  match c4 : col 4 with
                  | ⟨0, _⟩ => exact e18 (c4.trans c14.symm)
                  | ⟨1, _⟩ => exact e16 (c4.trans c11.symm)
                  | ⟨2, _⟩ =>
                    match c15 : col 15 with
                    | ⟨0, _⟩ =>
                      match c1 : col 1 with
                      | ⟨0, _⟩ => exact e7 (c1.trans c15.symm)
                      | ⟨1, _⟩ => exact e6 (c1.trans c10.symm)
                      | ⟨2, _⟩ => exact e4 (c1.trans c4.symm)
                    | ⟨1, _⟩ => exact e34 (c11.trans c15.symm)
                    | ⟨2, _⟩ => exact e33 (c9.trans c15.symm)
                | ⟨2, _⟩ => exact e1 (c0.trans c11.symm)
          | ⟨1, _⟩ => exact e24 (c6.trans c14.symm)
          | ⟨2, _⟩ => exact e32 (c9.trans c14.symm)
      | ⟨2, _⟩ =>
        match c1 : col 1 with
        | ⟨0, _⟩ =>
          match c5 : col 5 with
          | ⟨0, _⟩ =>
            match c7 : col 7 with
            | ⟨0, _⟩ =>
              match c15 : col 15 with
              | ⟨0, _⟩ => exact e7 (c1.trans c15.symm)
              | ⟨1, _⟩ =>
                match c9 : col 9 with
                | ⟨0, _⟩ => exact e27 (c8.trans c9.symm)
                | ⟨1, _⟩ => exact e33 (c9.trans c15.symm)
                | ⟨2, _⟩ =>
                  match c11 : col 11 with
                  | ⟨0, _⟩ => exact e29 (c8.trans c11.symm)
                  | ⟨1, _⟩ => exact e34 (c11.trans c15.symm)
                  | ⟨2, _⟩ =>
                    match c0 : col 0 with
                    | ⟨0, _⟩ =>
                      match c4 : col 4 with
                      | ⟨0, _⟩ => exact e4 (c1.trans c4.symm)
                      | ⟨1, _⟩ =>
                        match c14 : col 14 with
                        | ⟨0, _⟩ => exact e3 (c0.trans c14.symm)
                        | ⟨1, _⟩ => exact e18 (c4.trans c14.symm)
                        | ⟨2, _⟩ => exact e24 (c6.trans c14.symm)
                      | ⟨2, _⟩ => exact e16 (c4.trans c11.symm)
                    | ⟨1, _⟩ => exact e0 (c0.trans c10.symm)
                    | ⟨2, _⟩ => exact e1 (c0.trans c11.symm)
              | ⟨2, _⟩ =>
                match c3 : col 3 with
                | ⟨0, _⟩ =>
                  match c14 : col 14 with
                  | ⟨0, _⟩ => exact e13 (c3.trans c14.symm)
                  | ⟨1, _⟩ =>
                    match c9 : col 9 with
                    | ⟨0, _⟩ => exact e27 (c8.trans c9.symm)
                    | ⟨1, _⟩ => exact e32 (c9.trans c14.symm)
                    | ⟨2, _⟩ => exact e33 (c9.trans c15.symm)
                  | ⟨2, _⟩ => exact e24 (c6.trans c14.symm)
                | ⟨1, _⟩ => exact e11 (c3.trans c10.symm)
                | ⟨2, _⟩ => exact e14 (c3.trans c15.symm)
            | ⟨1, _⟩ => exact e26 (c7.trans c10.symm)
            | ⟨2, _⟩ => exact e21 (c6.trans c7.symm)
          | ⟨1, _⟩ => exact e20 (c5.trans c10.symm)
          | ⟨2, _⟩ => exact e19 (c5.trans c6.symm)
        | ⟨1, _⟩ => exact e6 (c1.trans c10.symm)
        | ⟨2, _⟩ => exact e5 (c1.trans c6.symm)
    | ⟨1, _⟩ => exact e28 (c8.trans c10.symm)
    | ⟨2, _⟩ =>
      match c6 : col 6 with
      | ⟨0, _⟩ =>
        match c1 : col 1 with
        | ⟨0, _⟩ => exact e5 (c1.trans c6.symm)
        | ⟨1, _⟩ => exact e6 (c1.trans c10.symm)
        | ⟨2, _⟩ =>
          match c5 : col 5 with
          | ⟨0, _⟩ => exact e19 (c5.trans c6.symm)
          | ⟨1, _⟩ => exact e20 (c5.trans c10.symm)
          | ⟨2, _⟩ =>
            match c7 : col 7 with
            | ⟨0, _⟩ => exact e21 (c6.trans c7.symm)
            | ⟨1, _⟩ => exact e26 (c7.trans c10.symm)
            | ⟨2, _⟩ =>
              match c15 : col 15 with
              | ⟨0, _⟩ =>
                match c3 : col 3 with
                | ⟨0, _⟩ => exact e14 (c3.trans c15.symm)
                | ⟨1, _⟩ => exact e11 (c3.trans c10.symm)
                | ⟨2, _⟩ =>
                  match c14 : col 14 with
                  | ⟨0, _⟩ => exact e24 (c6.trans c14.symm)
                  | ⟨1, _⟩ =>
                    match c9 : col 9 with
                    | ⟨0, _⟩ => exact e33 (c9.trans c15.symm)
                    | ⟨1, _⟩ => exact e32 (c9.trans c14.symm)
                    | ⟨2, _⟩ => exact e27 (c8.trans c9.symm)
                  | ⟨2, _⟩ => exact e13 (c3.trans c14.symm)
              | ⟨1, _⟩ =>
                match c9 : col 9 with
                | ⟨0, _⟩ =>
                  match c11 : col 11 with
                  | ⟨0, _⟩ =>
                    match c0 : col 0 with
                    | ⟨0, _⟩ => exact e1 (c0.trans c11.symm)
                    | ⟨1, _⟩ => exact e0 (c0.trans c10.symm)
                    | ⟨2, _⟩ =>
                      match c4 : col 4 with
                      | ⟨0, _⟩ => exact e16 (c4.trans c11.symm)
                      | ⟨1, _⟩ =>
                        match c14 : col 14 with
                        | ⟨0, _⟩ => exact e24 (c6.trans c14.symm)
                        | ⟨1, _⟩ => exact e18 (c4.trans c14.symm)
                        | ⟨2, _⟩ => exact e3 (c0.trans c14.symm)
                      | ⟨2, _⟩ => exact e4 (c1.trans c4.symm)
                  | ⟨1, _⟩ => exact e34 (c11.trans c15.symm)
                  | ⟨2, _⟩ => exact e29 (c8.trans c11.symm)
                | ⟨1, _⟩ => exact e33 (c9.trans c15.symm)
                | ⟨2, _⟩ => exact e27 (c8.trans c9.symm)
              | ⟨2, _⟩ => exact e7 (c1.trans c15.symm)
      | ⟨1, _⟩ =>
        match c9 : col 9 with
        | ⟨0, _⟩ =>
          match c14 : col 14 with
          | ⟨0, _⟩ => exact e32 (c9.trans c14.symm)
          | ⟨1, _⟩ => exact e24 (c6.trans c14.symm)
          | ⟨2, _⟩ =>
            match c0 : col 0 with
            | ⟨0, _⟩ =>
              match c3 : col 3 with
              | ⟨0, _⟩ =>
                match c11 : col 11 with
                | ⟨0, _⟩ => exact e1 (c0.trans c11.symm)
                | ⟨1, _⟩ =>
                  match c4 : col 4 with
                  | ⟨0, _⟩ =>
                    match c15 : col 15 with
                    | ⟨0, _⟩ => exact e33 (c9.trans c15.symm)
                    | ⟨1, _⟩ => exact e34 (c11.trans c15.symm)
                    | ⟨2, _⟩ =>
                      match c1 : col 1 with
                      | ⟨0, _⟩ => exact e4 (c1.trans c4.symm)
                      | ⟨1, _⟩ => exact e6 (c1.trans c10.symm)
                      | ⟨2, _⟩ => exact e7 (c1.trans c15.symm)
                  | ⟨1, _⟩ => exact e16 (c4.trans c11.symm)
                  | ⟨2, _⟩ => exact e18 (c4.trans c14.symm)
                | ⟨2, _⟩ => exact e29 (c8.trans c11.symm)
              | ⟨1, _⟩ => exact e11 (c3.trans c10.symm)
              | ⟨2, _⟩ => exact e13 (c3.trans c14.symm)
            | ⟨1, _⟩ => exact e0 (c0.trans c10.symm)
            | ⟨2, _⟩ => exact e3 (c0.trans c14.symm)
        | ⟨1, _⟩ =>
          match c15 : col 15 with
          | ⟨0, _⟩ =>
            match c3 : col 3 with
            | ⟨0, _⟩ => exact e14 (c3.trans c15.symm)
            | ⟨1, _⟩ => exact e11 (c3.trans c10.symm)
            | ⟨2, _⟩ =>
              match c11 : col 11 with
              | ⟨0, _⟩ => exact e34 (c11.trans c15.symm)
              | ⟨1, _⟩ =>
                match c12 : col 12 with
                | ⟨0, _⟩ => exact e35 (c12.trans c15.symm)
                | ⟨1, _⟩ =>
                  match c14 : col 14 with
                  | ⟨0, _⟩ =>
                    match c4 : col 4 with
                    | ⟨0, _⟩ => exact e18 (c4.trans c14.symm)
                    | ⟨1, _⟩ => exact e16 (c4.trans c11.symm)
                    | ⟨2, _⟩ =>
                      match c1 : col 1 with
                      | ⟨0, _⟩ => exact e7 (c1.trans c15.symm)
                      | ⟨1, _⟩ => exact e6 (c1.trans c10.symm)
                      | ⟨2, _⟩ => exact e4 (c1.trans c4.symm)
                  | ⟨1, _⟩ => exact e24 (c6.trans c14.symm)
                  | ⟨2, _⟩ => exact e13 (c3.trans c14.symm)
                | ⟨2, _⟩ => exact e30 (c8.trans c12.symm)
              | ⟨2, _⟩ => exact e29 (c8.trans c11.symm)
          | ⟨1, _⟩ => exact e33 (c9.trans c15.symm)
          | ⟨2, _⟩ =>
            match c3 : col 3 with
            | ⟨0, _⟩ =>
              match c14 : col 14 with
              | ⟨0, _⟩ => exact e13 (c3.trans c14.symm)
              | ⟨1, _⟩ => exact e24 (c6.trans c14.symm)
              | ⟨2, _⟩ =>
                match c0 : col 0 with
                | ⟨0, _⟩ =>
                  match c1 : col 1 with
                  | ⟨0, _⟩ =>
                    match c4 : col 4 with
                    | ⟨0, _⟩ => exact e4 (c1.trans c4.symm)
                    | ⟨1, _⟩ =>
                      match c11 : col 11 with
                      | ⟨0, _⟩ => exact e1 (c0.trans c11.symm)
                      | ⟨1, _⟩ => exact e16 (c4.trans c11.symm)
                      | ⟨2, _⟩ => exact e29 (c8.trans c11.symm)
                    | ⟨2, _⟩ => exact e18 (c4.trans c14.symm)
                  | ⟨1, _⟩ => exact e6 (c1.trans c10.symm)
                  | ⟨2, _⟩ => exact e7 (c1.trans c15.symm)
                | ⟨1, _⟩ => exact e0 (c0.trans c10.symm)
                | ⟨2, _⟩ => exact e3 (c0.trans c14.symm)
            | ⟨1, _⟩ => exact e11 (c3.trans c10.symm)
            | ⟨2, _⟩ => exact e14 (c3.trans c15.symm)
        | ⟨2, _⟩ => exact e27 (c8.trans c9.symm)
      | ⟨2, _⟩ => exact e22 (c6.trans c8.symm)
  | ⟨2, _⟩ =>
    match c8 : col 8 with
    | ⟨0, _⟩ =>
      match c6 : col 6 with
      | ⟨0, _⟩ => exact e22 (c6.trans c8.symm)
      | ⟨1, _⟩ =>
        match c1 : col 1 with
        | ⟨0, _⟩ =>
          match c5 : col 5 with
          | ⟨0, _⟩ =>
            match c7 : col 7 with
            | ⟨0, _⟩ =>
              match c15 : col 15 with
              | ⟨0, _⟩ => exact e7 (c1.trans c15.symm)
              | ⟨1, _⟩ =>
                match c3 : col 3 with
                | ⟨0, _⟩ =>
                  match c14 : col 14 with
                  | ⟨0, _⟩ => exact e13 (c3.trans c14.symm)
                  | ⟨1, _⟩ => exact e24 (c6.trans c14.symm)
                  | ⟨2, _⟩ =>
                    match c9 : col 9 with
                    | ⟨0, _⟩ => exact e27 (c8.trans c9.symm)
                    | ⟨1, _⟩ => exact e33 (c9.trans c15.symm)
                    | ⟨2, _⟩ => exact e32 (c9.trans c14.symm)
                | ⟨1, _⟩ => exact e14 (c3.trans c15.symm)
                | ⟨2, _⟩ => exact e11 (c3.trans c10.symm)
              | ⟨2, _⟩ =>
                match c9 : col 9 with
                | ⟨0, _⟩ => exact e27 (c8.trans c9.symm)
                | ⟨1, _⟩ =>
                  match c11 : col 11 with
                  | ⟨0, _⟩ => exact e29 (c8.trans c11.symm)
                  | ⟨1, _⟩ =>
                    match c0 : col 0 with
                    | ⟨0, _⟩ =>
                      match c4 : col 4 with
                      | ⟨0, _⟩ => exact e4 (c1.trans c4.symm)
                      | ⟨1, _⟩ => exact e16 (c4.trans c11.symm)
                      | ⟨2, _⟩ =>
                        match c14 : col 14 with
                        | ⟨0, _⟩ => exact e3 (c0.trans c14.symm)
                        | ⟨1, _⟩ => exact e24 (c6.trans c14.symm)
                        | ⟨2, _⟩ => exact e18 (c4.trans c14.symm)
                    | ⟨1, _⟩ => exact e1 (c0.trans c11.symm)
                    | ⟨2, _⟩ => exact e0 (c0.trans c10.symm)
                  | ⟨2, _⟩ => exact e34 (c11.trans c15.symm)
                | ⟨2, _⟩ => exact e33 (c9.trans c15.symm)
            | ⟨1, _⟩ => exact e21 (c6.trans c7.symm)
            | ⟨2, _⟩ => exact e26 (c7.trans c10.symm)
          | ⟨1, _⟩ => exact e19 (c5.trans c6.symm)
          | ⟨2, _⟩ => exact e20 (c5.trans c10.symm)
        | ⟨1, _⟩ => exact e5 (c1.trans c6.symm)
        | ⟨2, _⟩ => exact e6 (c1.trans c10.symm)
      | ⟨2, _⟩ =>
        match c9 : col 9 with
        | ⟨0, _⟩ => exact e27 (c8.trans c9.symm)
        | ⟨1, _⟩ =>
          match c14 : col 14 with
          | ⟨0, _⟩ =>
            match c0 : col 0 with
            | ⟨0, _⟩ => exact e3 (c0.trans c14.symm)
            | ⟨1, _⟩ =>
              match c3 : col 3 with
              | ⟨0, _⟩ => exact e13 (c3.trans c14.symm)
              | ⟨1, _⟩ =>
                match c11 : col 11 with
                | ⟨0, _⟩ => exact e29 (c8.trans c11.symm)
                | ⟨1, _⟩ => exact e1 (c0.trans c11.symm)
                | ⟨2, _⟩ =>
                  match c4 : col 4 with
                  | ⟨0, _⟩ => exact e18 (c4.trans c14.symm)
                  | ⟨1, _⟩ =>
                    match c15 : col 15 with
                    | ⟨0, _⟩ =>
                      match c1 : col 1 with
                      | ⟨0, _⟩ => exact e7 (c1.trans c15.symm)
                      | ⟨1, _⟩ => exact e4 (c1.trans c4.symm)
                      | ⟨2, _⟩ => exact e6 (c1.trans c10.symm)
                    | ⟨1, _⟩ => exact e33 (c9.trans c15.symm)
                    | ⟨2, _⟩ => exact e34 (c11.trans c15.symm)
                  | ⟨2, _⟩ => exact e16 (c4.trans c11.symm)
              | ⟨2, _⟩ => exact e11 (c3.trans c10.symm)
            | ⟨2, _⟩ => exact e0 (c0.trans c10.symm)
          | ⟨1, _⟩ => exact e32 (c9.trans c14.symm)
          | ⟨2, _⟩ => exact e24 (c6.trans c14.symm)
        | ⟨2, _⟩ =>
          match c15 : col 15 with
          | ⟨0, _⟩ =>
            match c3 : col 3 with
            | ⟨0, _⟩ => exact e14 (c3.trans c15.symm)
            | ⟨1, _⟩ =>
              match c14 : col 14 with
              | ⟨0, _⟩ =>
                match c0 : col 0 with
                | ⟨0, _⟩ => exact e3 (c0.trans c14.symm)
                | ⟨1, _⟩ =>
                  match c1 : col 1 with
                  | ⟨0, _⟩ => exact e7 (c1.trans c15.symm)
                  | ⟨1, _⟩ =>
                    match c4 : col 4 with
                    | ⟨0, _⟩ => exact e18 (c4.trans c14.symm)
                    | ⟨1, _⟩ => exact e4 (c1.trans c4.symm)
                    | ⟨2, _⟩ =>
                      match c11 : col 11 with
                      | ⟨0, _⟩ => exact e29 (c8.trans c11.symm)
                      | ⟨1, _⟩ => exact e1 (c0.trans c11.symm)
                      | ⟨2, _⟩ => exact e16 (c4.trans c11.symm)
                  | ⟨2, _⟩ => exact e6 (c1.trans c10.symm)
                | ⟨2, _⟩ => exact e0 (c0.trans c10.symm)
              | ⟨1, _⟩ => exact e13 (c3.trans c14.symm)
              | ⟨2, _⟩ => exact e24 (c6.trans c14.symm)
            | ⟨2, _⟩ => exact e11 (c3.trans c10.symm)
          | ⟨1, _⟩ =>
            match c3 : col 3 with
            | ⟨0, _⟩ =>
              match c11 : col 11 with
              | ⟨0, _⟩ => exact e29 (c8.trans c11.symm)
              | ⟨1, _⟩ => exact e34 (c11.trans c15.symm)
              | ⟨2, _⟩ =>
                match c12 : col 12 with
                | ⟨0, _⟩ => exact e30 (c8.trans c12.symm)
                | ⟨1, _⟩ => exact e35 (c12.trans c15.symm)
                | ⟨2, _⟩ =>
                  match c14 : col 14 with
                  | ⟨0, _⟩ => exact e13 (c3.trans c14.symm)
                  | ⟨1, _⟩ =>
                    match c4 : col 4 with
                    | ⟨0, _⟩ =>
                      match c1 : col 1 with
                      | ⟨0, _⟩ => exact e4 (c1.trans c4.symm)
                      | ⟨1, _⟩ => exact e7 (c1.trans c15.symm)
                      | ⟨2, _⟩ => exact e6 (c1.trans c10.symm)
                    | ⟨1, _⟩ => exact e18 (c4.trans c14.symm)
                    | ⟨2, _⟩ => exact e16 (c4.trans c11.symm)
                  | ⟨2, _⟩ => exact e24 (c6.trans c14.symm)
            | ⟨1, _⟩ => exact e14 (c3.trans c15.symm)
            | ⟨2, _⟩ => exact e11 (c3.trans c10.symm)
          | ⟨2, _⟩ => exact e33 (c9.trans c15.symm)
    | ⟨1, _⟩ =>
      match c6 : col 6 with
      | ⟨0, _⟩ =>
        match c1 : col 1 with
        | ⟨0, _⟩ => exact e5 (c1.trans c6.symm)
        | ⟨1, _⟩ =>
          match c5 : col 5 with
          | ⟨0, _⟩ => exact e19 (c5.trans c6.symm)
          | ⟨1, _⟩ =>
            match c7 : col 7 with
            | ⟨0, _⟩ => exact e21 (c6.trans c7.symm)
            | ⟨1, _⟩ =>
              match c15 : col 15 with
              | ⟨0, _⟩ =>
                match c3 : col 3 with
                | ⟨0, _⟩ => exact e14 (c3.trans c15.symm)
                | ⟨1, _⟩ =>
                  match c14 : col 14 with
                  | ⟨0, _⟩ => exact e24 (c6.trans c14.symm)
                  | ⟨1, _⟩ => exact e13 (c3.trans c14.symm)
                  | ⟨2, _⟩ =>
                    match c9 : col 9 with
                    | ⟨0, _⟩ => exact e33 (c9.trans c15.symm)
                    | ⟨1, _⟩ => exact e27 (c8.trans c9.symm)
                    | ⟨2, _⟩ => exact e32 (c9.trans c14.symm)
                | ⟨2, _⟩ => exact e11 (c3.trans c10.symm)
              | ⟨1, _⟩ => exact e7 (c1.trans c15.symm)
              | ⟨2, _⟩ =>
                match c9 : col 9 with
                | ⟨0, _⟩ =>
                  match c11 : col 11 with
                  | ⟨0, _⟩ =>
                    match c0 : col 0 with
                    | ⟨0, _⟩ => exact e1 (c0.trans c11.symm)
                    | ⟨1, _⟩ =>
                      match c4 : col 4 with
                      | ⟨0, _⟩ => exact e16 (c4.trans c11.symm)
                      | ⟨1, _⟩ => exact e4 (c1.trans c4.symm)
                      | ⟨2, _⟩ =>
                        match c14 : col 14 with
                        | ⟨0, _⟩ => exact e24 (c6.trans c14.symm)
                        | ⟨1, _⟩ => exact e3 (c0.trans c14.symm)
                        | ⟨2, _⟩ => exact e18 (c4.trans c14.symm)
                    | ⟨2, _⟩ => exact e0 (c0.trans c10.symm)
                  | ⟨1, _⟩ => exact e29 (c8.trans c11.symm)
                  | ⟨2, _⟩ => exact e34 (c11.trans c15.symm)
                | ⟨1, _⟩ => exact e27 (c8.trans c9.symm)
                | ⟨2, _⟩ => exact e33 (c9.trans c15.symm)
            | ⟨2, _⟩ => exact e26 (c7.trans c10.symm)
          | ⟨2, _⟩ => exact e20 (c5.trans c10.symm)
        | ⟨2, _⟩ => exact e6 (c1.trans c10.symm)
      | ⟨1, _⟩ => exact e22 (c6.trans c8.symm)
      | ⟨2, _⟩ =>
        match c9 : col 9 with
        | ⟨0, _⟩ =>
          match c14 : col 14 with
          | ⟨0, _⟩ => exact e32 (c9.trans c14.symm)
          | ⟨1, _⟩ =>
            match c0 : col 0 with
            | ⟨0, _⟩ =>
              match c3 : col 3 with
              | ⟨0, _⟩ =>
                match c11 : col 11 with
                | ⟨0, _⟩ => exact e1 (c0.trans c11.symm)
                | ⟨1, _⟩ => exact e29 (c8.trans c11.symm)
                | ⟨2, _⟩ =>
                  match c4 : col 4 with
                  | ⟨0, _⟩ =>
                    match c15 : col 15 with
                    | ⟨0, _⟩ => exact e33 (c9.trans c15.symm)
                    | ⟨1, _⟩ =>
                      match c1 : col 1 with
                      | ⟨0, _⟩ => exact e4 (c1.trans c4.symm)
                      | ⟨1, _⟩ => exact e7 (c1.trans c15.symm)
                      | ⟨2, _⟩ => exact e6 (c1.trans c10.symm)
                    | ⟨2, _⟩ => exact e34 (c11.trans c15.symm)
                  | ⟨1, _⟩ => exact e18 (c4.trans c14.symm)
                  | ⟨2, _⟩ => exact e16 (c4.trans c11.symm)
              | ⟨1, _⟩ => exact e13 (c3.trans c14.symm)
              | ⟨2, _⟩ => exact e11 (c3.trans c10.symm)
            | ⟨1, _⟩ => exact e3 (c0.trans c14.symm)
            | ⟨2, _⟩ => exact e0 (c0.trans c10.symm)
          | ⟨2, _⟩ => exact e24 (c6.trans c14.symm)
        | ⟨1, _⟩ => exact e27 (c8.trans c9.symm)
        | ⟨2, _⟩ =>
          match c15 : col 15 with
          | ⟨0, _⟩ =>
            match c3 : col 3 with
            | ⟨0, _⟩ => exact e14 (c3.trans c15.symm)
            | ⟨1, _⟩ =>
              match c11 : col 11 with
              | ⟨0, _⟩ => exact e34 (c11.trans c15.symm)
              | ⟨1, _⟩ => exact e29 (c8.trans c11.symm)
              | ⟨2, _⟩ =>
                match c12 : col 12 with
                | ⟨0, _⟩ => exact e35 (c12.trans c15.symm)
                | ⟨1, _⟩ => exact e30 (c8.trans c12.symm)
                | ⟨2, _⟩ =>
                  match c14 : col 14 with
                  | ⟨0, _⟩ =>
                    match c4 : col 4 with
                    | ⟨0, _⟩ => exact e18 (c4.trans c14.symm)
                    | ⟨1, _⟩ =>
                      match c1 : col 1 with
                      | ⟨0, _⟩ => exact e7 (c1.trans c15.symm)
                      | ⟨1, _⟩ => exact e4 (c1.trans c4.symm)
                      | ⟨2, _⟩ => exact e6 (c1.trans c10.symm)
                    | ⟨2, _⟩ => exact e16 (c4.trans c11.symm)
                  | ⟨1, _⟩ => exact e13 (c3.trans c14.symm)
                  | ⟨2, _⟩ => exact e24 (c6.trans c14.symm)
            | ⟨2, _⟩ => exact e11 (c3.trans c10.symm)
          | ⟨1, _⟩ =>
            match c3 : col 3 with
            | ⟨0, _⟩ =>
              match c14 : col 14 with
              | ⟨0, _⟩ => exact e13 (c3.trans c14.symm)
              | ⟨1, _⟩ =>
                match c0 : col 0 with
                | ⟨0, _⟩ =>
                  match c1 : col 1 with
                  | ⟨0, _⟩ =>
                    match c4 : col 4 with
                    | ⟨0, _⟩ => exact e4 (c1.trans c4.symm)
                    | ⟨1, _⟩ => exact e18 (c4.trans c14.symm)
                    | ⟨2, _⟩ =>
                      match c11 : col 11 with
                      | ⟨0, _⟩ => exact e1 (c0.trans c11.symm)
                      | ⟨1, _⟩ => exact e29 (c8.trans c11.symm)
                      | ⟨2, _⟩ => exact e16 (c4.trans c11.symm)
                  | ⟨1, _⟩ => exact e7 (c1.trans c15.symm)
                  | ⟨2, _⟩ => exact e6 (c1.trans c10.symm)
                | ⟨1, _⟩ => exact e3 (c0.trans c14.symm)
                | ⟨2, _⟩ => exact e0 (c0.trans c10.symm)
              | ⟨2, _⟩ => exact e24 (c6.trans c14.symm)
            | ⟨1, _⟩ => exact e14 (c3.trans c15.symm)
            | ⟨2, _⟩ => exact e11 (c3.trans c10.symm)
          | ⟨2, _⟩ => exact e33 (c9.trans c15.symm)
    | ⟨2, _⟩ => exact e28 (c8.trans c10.symm)
