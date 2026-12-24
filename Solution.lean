/-
Copyright 2026 Jose Antonio Ponce Cerón.
Definitions of `Digraph.IsTournament` and `SandsSauerWoodrow.MonoReachable` are adapted
verbatim from `google-deepmind/formal-conjectures` (Apache-2.0, Copyright 2026 The Formal
Conjectures Authors).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Card

/-!
# Refutation of DeVos's Rainbow Directed Cycle Question

We refute `SandsSauerWoodrow.sands_sauer_woodrow.variants.rainbow_cycle` from
`FormalConjectures/Other/SandsSauerWoodrow.lean`: there exists a finite tournament on `Fin 6`
whose arcs are coloured with `Fin 4` containing no rainbow directed cycle of any length `n + 3`
and yet admitting no vertex that reaches every other vertex by monochromatic directed paths.

All finite checks are verified directly in the Lean 4 kernel via `decide` (no `native_decide`,
no `sorry`, no custom axioms); lengths `n + 3 ≥ 5` are ruled out by the pigeonhole principle
`Fintype.card_le_of_injective`.
-/

@[expose] public section

namespace Digraph

/--
A **tournament** is a directed graph in which every pair of distinct vertices is connected
by exactly one directed edge.
-/
def IsTournament {V : Type*} (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))

end Digraph

namespace SandsSauerWoodrow

variable {V C : Type*}

/-- `w` is reachable from `v` by a monochromatic directed path for the arc colouring `c`: for
some colour `i` there is a directed walk from `v` to `w` using only arcs of colour `i`. -/
def MonoReachable (G : Digraph V) (c : V → V → C) (v w : V) : Prop :=
  ∃ i, Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ c a b = i) v w

namespace RainbowCycleCounterexample

/-- The 15 directed arcs `(a, b, i)` of a 6-vertex, 4-coloured tournament avoiding all rainbow
directed cycles and having no monochromatic source. Every vertex `v : Fin 6` fails to reach
`v - 1` by any monochromatic directed path. -/
def arcs : List (Fin 6 × Fin 6 × Fin 4) :=
  [(0, 1, 2), (0, 2, 3), (0, 3, 0), (1, 2, 0), (1, 3, 3),
   (1, 4, 0), (2, 3, 1), (2, 4, 3), (3, 4, 2), (3, 5, 1),
   (4, 0, 2), (4, 5, 0), (5, 0, 1), (5, 1, 3), (5, 2, 0)]

/-- The witness tournament on `Fin 6`. -/
def G : Digraph (Fin 6) where
  Adj a b := ∃ i, (a, b, i) ∈ arcs

instance : DecidableRel G.Adj := fun a b =>
  inferInstanceAs (Decidable (∃ i, (a, b, i) ∈ arcs))

/-- The colour of the arc between `a` and `b`, in either direction. -/
def col (a b : Fin 6) : Fin 4 :=
  (arcs.find? fun e => (e.1, e.2.1) = (a, b) ∨ (e.1, e.2.1) = (b, a)).elim 0 (·.2.2)

/-- O(1) adjacency table for fast kernel reduction. -/
private def adjTable : Fin 6 → Fin 6 → Bool :=
  ![![false, true,  true,  true,  false, false],
    ![false, false, true,  true,  true,  false],
    ![false, false, false, true,  true,  false],
    ![false, false, false, false, true,  true ],
    ![true,  false, false, false, false, true ],
    ![true,  true,  true,  false, false, false]]

/-- O(1) colour table for fast kernel reduction. -/
private def colTable : Fin 6 → Fin 6 → Fin 4 :=
  ![![0, 2, 3, 0, 2, 1],
    ![2, 0, 0, 3, 0, 3],
    ![3, 0, 0, 1, 3, 0],
    ![0, 3, 1, 0, 2, 1],
    ![2, 0, 3, 2, 0, 0],
    ![1, 3, 0, 1, 0, 0]]

private theorem adj_iff_table (a b : Fin 6) : G.Adj a b ↔ adjTable a b = true := by
  revert a b; decide

private theorem col_eq_table (a b : Fin 6) : col a b = colTable a b := by
  revert a b; decide

/-- Bit `w` of `reach v i` is `true` iff `w` is reachable from `v` along arcs of colour `i`. -/
def reach : Fin 6 → Fin 4 → Nat :=
  ![![9, 1, 3, 21], ![54, 2, 2, 10], ![4, 45, 4, 20],
    ![8, 41, 27, 8], ![52, 16, 19, 16], ![36, 33, 32, 42]]

/-- `G` is a tournament on `Fin 6`. -/
theorem isTournament : G.IsTournament := by
  refine ⟨?_, ?_⟩ <;> unfold G <;> decide

private def noRainbow3Bool (a b c : Fin 6) : Bool :=
  !(a != b && b != c && c != a && adjTable a b && adjTable b c && adjTable c a) ||
  colTable a b == colTable b c || colTable b c == colTable c a || colTable c a == colTable a b

private theorem no_rainbow_3_bool : ∀ a b c : Fin 6, noRainbow3Bool a b c = true := by
  decide

private theorem no_rainbow_3_table (a b c : Fin 6) (h01 : a ≠ b) (h12 : b ≠ c) (h20 : c ≠ a)
    (a01 : adjTable a b = true) (a12 : adjTable b c = true) (a20 : adjTable c a = true) :
    colTable a b = colTable b c ∨ colTable b c = colTable c a ∨ colTable c a = colTable a b := by
  have h := no_rainbow_3_bool a b c
  simp [noRainbow3Bool, a01, a12, a20, h01, h12, h20] at h
  rcases h with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

private def noRainbow4Bool (a b c d : Fin 6) : Bool :=
  !(a != b && a != c && a != d && b != c && b != d && c != d &&
    adjTable a b && adjTable b c && adjTable c d && adjTable d a) ||
  colTable a b == colTable b c || colTable a b == colTable c d || colTable a b == colTable d a ||
  colTable b c == colTable c d || colTable b c == colTable d a || colTable c d == colTable d a

private theorem no_rainbow_4_bool : ∀ a b c d : Fin 6, noRainbow4Bool a b c d = true := by
  decide

private theorem no_rainbow_4_table (a b c d : Fin 6)
    (h01 : a ≠ b) (h02 : a ≠ c) (h03 : a ≠ d) (h12 : b ≠ c) (h13 : b ≠ d) (h23 : c ≠ d)
    (a01 : adjTable a b = true) (a12 : adjTable b c = true)
    (a23 : adjTable c d = true) (a30 : adjTable d a = true) :
    colTable a b = colTable b c ∨ colTable a b = colTable c d ∨ colTable a b = colTable d a ∨
    colTable b c = colTable c d ∨ colTable b c = colTable d a ∨ colTable c d = colTable d a := by
  have h := no_rainbow_4_bool a b c d
  simp [noRainbow4Bool, a01, a12, a23, a30, h01, h02, h03, h12, h13, h23] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-- `G` coloured by `col` contains no rainbow directed cycle of any length `n + 3`. -/
theorem no_rainbow_cycle :
    ¬ ∃ (n : ℕ) (p : Fin (n + 3) → Fin 6), Function.Injective p ∧
      (∀ i, G.Adj (p i) (p (i + 1))) ∧ Function.Injective fun i ↦ col (p i) (p (i + 1)) := by
  rintro ⟨n, p, hp, hadj, hcol⟩
  match n with
  | 0 =>
    have h01 : p 0 ≠ p 1 := fun h => absurd (hp h) (by decide)
    have h12 : p 1 ≠ p 2 := fun h => absurd (hp h) (by decide)
    have h20 : p 2 ≠ p 0 := fun h => absurd (hp h) (by decide)
    have a01 : adjTable (p 0) (p 1) = true := (adj_iff_table _ _).mp (hadj 0)
    have a12 : adjTable (p 1) (p 2) = true := (adj_iff_table _ _).mp (hadj 1)
    have a20 : adjTable (p 2) (p 0) = true := (adj_iff_table _ _).mp (hadj 2)
    have hrc := no_rainbow_3_table (p 0) (p 1) (p 2) h01 h12 h20 a01 a12 a20
    simp only [← col_eq_table] at hrc
    rcases hrc with h | h | h
    · exact absurd (hcol (show (fun i : Fin 3 ↦ col (p i) (p (i + 1))) 0 =
        (fun i : Fin 3 ↦ col (p i) (p (i + 1))) 1 from h)) (by decide)
    · exact absurd (hcol (show (fun i : Fin 3 ↦ col (p i) (p (i + 1))) 1 =
        (fun i : Fin 3 ↦ col (p i) (p (i + 1))) 2 from h)) (by decide)
    · exact absurd (hcol (show (fun i : Fin 3 ↦ col (p i) (p (i + 1))) 2 =
        (fun i : Fin 3 ↦ col (p i) (p (i + 1))) 0 from h)) (by decide)
  | 1 =>
    have h01 : p 0 ≠ p 1 := fun h => absurd (hp h) (by decide)
    have h02 : p 0 ≠ p 2 := fun h => absurd (hp h) (by decide)
    have h03 : p 0 ≠ p 3 := fun h => absurd (hp h) (by decide)
    have h12 : p 1 ≠ p 2 := fun h => absurd (hp h) (by decide)
    have h13 : p 1 ≠ p 3 := fun h => absurd (hp h) (by decide)
    have h23 : p 2 ≠ p 3 := fun h => absurd (hp h) (by decide)
    have a01 : adjTable (p 0) (p 1) = true := (adj_iff_table _ _).mp (hadj 0)
    have a12 : adjTable (p 1) (p 2) = true := (adj_iff_table _ _).mp (hadj 1)
    have a23 : adjTable (p 2) (p 3) = true := (adj_iff_table _ _).mp (hadj 2)
    have a30 : adjTable (p 3) (p 0) = true := (adj_iff_table _ _).mp (hadj 3)
    have hrc := no_rainbow_4_table (p 0) (p 1) (p 2) (p 3)
      h01 h02 h03 h12 h13 h23 a01 a12 a23 a30
    simp only [← col_eq_table] at hrc
    rcases hrc with h | h | h | h | h | h
    · exact absurd (hcol (show (fun i : Fin 4 ↦ col (p i) (p (i + 1))) 0 =
        (fun i : Fin 4 ↦ col (p i) (p (i + 1))) 1 from h)) (by decide)
    · exact absurd (hcol (show (fun i : Fin 4 ↦ col (p i) (p (i + 1))) 0 =
        (fun i : Fin 4 ↦ col (p i) (p (i + 1))) 2 from h)) (by decide)
    · exact absurd (hcol (show (fun i : Fin 4 ↦ col (p i) (p (i + 1))) 0 =
        (fun i : Fin 4 ↦ col (p i) (p (i + 1))) 3 from h)) (by decide)
    · exact absurd (hcol (show (fun i : Fin 4 ↦ col (p i) (p (i + 1))) 1 =
        (fun i : Fin 4 ↦ col (p i) (p (i + 1))) 2 from h)) (by decide)
    · exact absurd (hcol (show (fun i : Fin 4 ↦ col (p i) (p (i + 1))) 1 =
        (fun i : Fin 4 ↦ col (p i) (p (i + 1))) 3 from h)) (by decide)
    · exact absurd (hcol (show (fun i : Fin 4 ↦ col (p i) (p (i + 1))) 2 =
        (fun i : Fin 4 ↦ col (p i) (p (i + 1))) 3 from h)) (by decide)
  | n + 2 =>
    have hle := Fintype.card_le_of_injective _ hcol
    simp only [Fintype.card_fin] at hle
    omega

/-- No vertex `v : Fin 6` reaches `v - 1` by a monochromatic directed path. -/
theorem not_monoReachable_pred (v : Fin 6) : ¬ MonoReachable G col v (v - 1) := by
  rintro ⟨i, h⟩
  have self : ∀ (v : Fin 6) i, (reach v i).testBit v := by decide
  have pred : ∀ (v : Fin 6) i, (reach v i).testBit ↑(v - 1) = false := by decide
  have closed : ∀ v i (a b : Fin 6), (reach v i).testBit a → G.Adj a b → col a b = i →
      (reach v i).testBit b := by decide
  have key : ∀ w, Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ col a b = i) v w →
      (reach v i).testBit w := fun w hw => by
    induction hw with
    | refl => exact self v i
    | tail _ hab ih => exact closed v i _ _ ih hab.1 hab.2
  simpa [pred] using key _ h

end RainbowCycleCounterexample

/-- Refutation of DeVos's rainbow directed cycle question (`sands_sauer_woodrow.variants.rainbow_cycle`):
there is a 6-vertex, 4-coloured tournament with no rainbow directed cycle of any length and
no vertex reaching every other vertex by monochromatic directed paths. -/
theorem sands_sauer_woodrow.variants.rainbow_cycle :
    ¬ ∀ {V C : Type} [Fintype V] [Nonempty V] (G : Digraph V) (c : V → V → C), G.IsTournament →
      (¬ ∃ (n : ℕ) (p : Fin (n + 3) → V), Function.Injective p ∧
        (∀ i, G.Adj (p i) (p (i + 1))) ∧ Function.Injective fun i ↦ c (p i) (p (i + 1))) →
      ∃ v, ∀ w, MonoReachable G c v w := by
  intro h
  obtain ⟨v, hv⟩ := h RainbowCycleCounterexample.G RainbowCycleCounterexample.col
    RainbowCycleCounterexample.isTournament RainbowCycleCounterexample.no_rainbow_cycle
  exact RainbowCycleCounterexample.not_monoReachable_pred v (hv (v - 1))

end SandsSauerWoodrow
