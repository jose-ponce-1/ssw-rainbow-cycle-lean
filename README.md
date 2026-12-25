# Refutation of DeVos's Rainbow Directed Cycle Question in Lean 4

A complete, kernel-verified Lean 4 (`v4.36.0`) refutation of Matt DeVos's open rainbow directed cycle question, formalized as `SandsSauerWoodrow.sands_sauer_woodrow.variants.rainbow_cycle` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/e67fd72/FormalConjectures/Other/SandsSauerWoodrow.lean).

## Mathematical Result

**Question (Matt DeVos, [Open Problem Garden](https://www.openproblemgarden.org/op/monochromatic_reachability_vs_rainbow_triangles)):**
For any number of colours, if a finite arc-coloured tournament has **no rainbow directed cycle of any length**, must there exist a vertex that reaches every other vertex by a monochromatic directed path?

**Answer: No.** We exhibit an explicit **6-vertex, 4-coloured tournament** (`Fin 6`, colours `Fin 4`) with 15 directed arcs `(u, v, colour)`:

```
(0, 1, 2), (0, 2, 3), (0, 3, 0),
(1, 2, 0), (1, 3, 3), (1, 4, 0),
(2, 3, 1), (2, 4, 3),
(3, 4, 2), (3, 5, 1),
(4, 0, 2), (4, 5, 0),
(5, 0, 1), (5, 1, 3), (5, 2, 0)
```

which satisfies:
1. **Valid tournament (`G.IsTournament`):** Irreflexive, asymmetric, and total on all 15 distinct pairs of `Fin 6`.
2. **Zero rainbow directed cycles of every length `n + 3 ≥ 3` (`no_rainbow_cycle`):**
   - Length 3: 8 directed 3-cycles, **0 rainbow** (checked in the Lean 4 kernel via `decide`).
   - Length 4: 12 directed 4-cycles, **0 rainbow** (checked in the Lean 4 kernel via `decide`).
   - Length `n + 3 ≥ 5`: impossible by the pigeonhole principle (`Fintype.card_le_of_injective`), since `n + 3 ≥ 5 > 4 = |Fin 4|`.
3. **No monochromatic source (`not_monoReachable_pred`):** Every vertex `v : Fin 6` fails to reach `v - 1` by any monochromatic directed path in any of the 4 colours, proved by induction on `Relation.ReflTransGen` using explicit reachability bitmasks.
4. **Dual property:** Under arc reversal, the same tournament also admits no monochromatic sink, so it simultaneously refutes the dual in-path formulation of Sands–Sauer–Woodrow (1982).

The three-colour Sands–Sauer–Woodrow conjecture (`SandsSauerWoodrow.sands_sauer_woodrow`) remains open and is not claimed here.

## Relationship to Prior Work & Honest Attribution

- **Sands, Sauer & Woodrow (1982)** (DOI `10.1016/0095-8956(82)90047-8`) proved the 2-colour theorem and posed the 3-colour rainbow-triangle question.
- **Shen Minggang (1988)** (DOI `10.1016/0095-8956(88)90059-7`) proved that forbidding both rainbow directed triangles and rainbow transitive triangles guarantees a monochromatic source for any number of colours.
- **Galeana-Sánchez & Rojas-Monroy (2004)** (DOI `10.1016/j.disc.2003.11.015`) constructed a 6-vertex, 4-coloured tournament with no rainbow directed triangle and no monochromatic sink/source. Its reconstruction formalized as `FourColours.G` in `FormalConjectures/Other/SandsSauerWoodrow.lean` (`PALOMAR-2026-12-21-000079`, `kbuehler17/ssw-four-colours-lean`) **contains a rainbow directed 4-cycle** `(0, 1, 2, 5)` with colours `(0, 1, 3, 2)`, so it does not refute DeVos's rainbow-cycle question.
- **Isomorphism note:** Our CP-SAT witness turns out to be isomorphic (by cyclic shift `v ↦ v + 2 mod 6` and identity colour map) to the second 6-vertex, 4-colour isomorphism class noted in the computational search of `kbuehler17/ssw-four-colours-lean` (obtained from `FourColours.G` by changing arc `2 → 5` from colour `3` to colour `0`). This repository establishes and formally proves in Lean 4 that this class avoids all rainbow directed cycles of every length and thus completely refutes `SandsSauerWoodrow.sands_sauer_woodrow.variants.rainbow_cycle` (as of 2026-12-24, the question remained open in `google-deepmind/formal-conjectures` with no Palomar Registry entry; broader priority in the mathematical literature is unknown).

## Lean 4 Verification & Palomar Structure

- `Challenge.lean`: Pure Mathlib (`v4.36.0`) statement surface with verbatim `Digraph.IsTournament` and `SandsSauerWoodrow.MonoReachable` definitions and the single intentional `sorry` placeholder for Palomar Comparator.
- `Solution.lean`: Pure Mathlib (`v4.36.0`) complete kernel-verified proof of `SandsSauerWoodrow.sands_sauer_woodrow.variants.rainbow_cycle` — **0 `sorry`**, **0 `native_decide`**, and axioms strictly `[propext, Classical.choice, Quot.sound]`.
- `comparator.json` & `formalization.yaml`: Palomar Registry (`v0.4`) configuration.
- `scripts/verify_counterexample.py`: Independent deterministic Python verification (plus separate CP-SAT minimality checks showing no counterexample exists for `n = 5, k ≤ 5` or `n = 6, k = 3`, reported strictly as computational evidence outside the Lean theorem).

### Build & Audit Locally

```bash
lake exe cache get Mathlib.Combinatorics.Digraph.Basic Mathlib.Data.Fin.VecNotation Mathlib.Data.Fintype.Card Mathlib.Data.Fintype.Defs
lake build Challenge Solution
lake env lean --stdin <<'EOF'
import Solution
#print axioms SandsSauerWoodrow.sands_sauer_woodrow.variants.rainbow_cycle
EOF
```

## License & AI Disclosure

Licensed under Apache-2.0 (see `LICENSE`). Full transparency disclosure in accordance with the Leiden Declaration 2026 is provided in `AI_DISCLOSURE.md`.
