/-
Copyright 2026 The Formal Conjectures Authors.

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
public import Mathlib.Data.Fintype.Defs

/-!
# DeVos's Rainbow Directed Cycle Question (Sands–Sauer–Woodrow Variant)

This file is the Palomar Comparator statement surface for the refutation of
`SandsSauerWoodrow.sands_sauer_woodrow.variants.rainbow_cycle` from
`google-deepmind/formal-conjectures` (`FormalConjectures/Other/SandsSauerWoodrow.lean`).

The definitions `Digraph.IsTournament` and `SandsSauerWoodrow.MonoReachable` are reproduced
verbatim from `FormalConjecturesForMathlib/Combinatorics/Digraph/Tournament.lean` and
`FormalConjectures/Other/SandsSauerWoodrow.lean` using Mathlib primitives only.

Note: The single `sorry` placeholder below is intentional for Palomar Comparator comparison
against `Solution.lean`, which proves the theorem with zero `sorry`, zero `native_decide`,
and only standard Lean axioms.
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

/-- Refutation of DeVos's rainbow directed cycle question: it is false that every finite
edge-coloured tournament with no rainbow directed cycle of any length has a vertex reaching
every other vertex by a monochromatic directed path. -/
theorem sands_sauer_woodrow.variants.rainbow_cycle :
    ¬ ∀ {V C : Type} [Fintype V] [Nonempty V] (G : Digraph V) (c : V → V → C), G.IsTournament →
      (¬ ∃ (n : ℕ) (p : Fin (n + 3) → V), Function.Injective p ∧
        (∀ i, G.Adj (p i) (p (i + 1))) ∧ Function.Injective fun i ↦ c (p i) (p (i + 1))) →
      ∃ v, ∀ w, MonoReachable G c v w := by
  sorry

end SandsSauerWoodrow
