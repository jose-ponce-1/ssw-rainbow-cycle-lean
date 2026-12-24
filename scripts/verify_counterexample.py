"""Reproducible zero-trust verifier for the 6-vertex, 4-colour counterexample to
SandsSauerWoodrow.sands_sauer_woodrow.variants.rainbow_cycle (DeVos's question).

Verifies:
1. Tournament axioms on Fin 6 with colours in Fin 4.
2. Absence of all rainbow directed simple cycles of every length L >= 3
   (exhaustive check for L in {3, 4, 5, 6}; impossible for L >= 5 by pigeonhole).
3. Absence of any monochromatic source (every v fails to reach (v - 1) mod 6)
   and exact reachability bitmasks matching Lean 4 `RainbowCycleCounterexample.reach`.
4. Dual in-path property (absence of any monochromatic sink).
5. Comparison with Galeana-Sanchez & Rojas-Monroy (2004) (`FourColours.G`)
   and isomorphism check with the second 6-vertex 4-colour class.
6. CP-SAT minimality checks (numerical_evidence, separate from the Lean 4 proof):
   - No counterexample for n = 5, k = 4 avoiding rainbow directed triangles (stronger than avoiding lengths 3..5).
   - No counterexample for n = 5, k = 5 avoiding rainbow directed cycles of lengths 3..5.
   - No counterexample for n = 6, k = 3 avoiding rainbow directed triangles.
"""

from __future__ import annotations

import itertools
import json
from pathlib import Path

from ortools.sat.python import cp_model

WITNESS_ARCS: list[tuple[int, int, int]] = [
    (0, 1, 2), (0, 2, 3), (0, 3, 0),
    (1, 2, 0), (1, 3, 3), (1, 4, 0),
    (2, 3, 1), (2, 4, 3),
    (3, 4, 2), (3, 5, 1),
    (4, 0, 2), (4, 5, 0),
    (5, 0, 1), (5, 1, 3), (5, 2, 0),
]

EXPECTED_REACH: list[list[int]] = [
    [9, 1, 3, 21],
    [54, 2, 2, 10],
    [4, 45, 4, 20],
    [8, 41, 27, 8],
    [52, 16, 19, 16],
    [36, 33, 32, 42],
]

# Galeana-Sanchez & Rojas-Monroy (2004) witness as formalized in FourColours.G
GSRM_2004_ARCS: list[tuple[int, int, int]] = [
    (0, 1, 0), (0, 2, 2), (1, 2, 1), (1, 3, 3), (1, 4, 0),
    (2, 3, 2), (2, 4, 3), (2, 5, 3), (3, 0, 0), (3, 4, 0),
    (3, 5, 3), (4, 0, 3), (4, 5, 1), (5, 0, 2), (5, 1, 1),
]


def build_adj(arcs: list[tuple[int, int, int]], n: int = 6, k: int = 4) -> dict[tuple[int, int], int]:
    """Validate tournament axioms and return (u, v) -> colour dictionary."""
    adj: dict[tuple[int, int], int] = {}
    for u, v, c in arcs:
        if not (0 <= u < n and 0 <= v < n and u != v):
            raise ValueError(f"Invalid arc endpoints ({u}, {v})")
        if not (0 <= c < k):
            raise ValueError(f"Invalid colour {c} for k={k}")
        if (u, v) in adj or (v, u) in adj:
            raise ValueError(f"Duplicate or opposite arc for pair ({u}, {v})")
        adj[(u, v)] = c
    expected_arcs = n * (n - 1) // 2
    if len(adj) != expected_arcs:
        raise ValueError(f"Expected {expected_arcs} arcs for tournament on {n} vertices, got {len(adj)}")
    return adj


def count_directed_and_rainbow_cycles(
    adj: dict[tuple[int, int], int], n: int = 6
) -> dict[int, dict[str, object]]:
    """Exhaustively enumerate all directed simple cycles of length 3..n."""
    report: dict[int, dict[str, object]] = {}
    for length in range(3, n + 1):
        total = 0
        rainbow_examples: list[dict[str, object]] = []
        for perm in itertools.permutations(range(n), length):
            if perm[0] != min(perm):
                continue
            edges = [(perm[i], perm[(i + 1) % length]) for i in range(length)]
            if all(e in adj for e in edges):
                total += 1
                cols = [adj[e] for e in edges]
                if len(set(cols)) == length:
                    rainbow_examples.append({"cycle": list(perm), "colours": cols})
        report[length] = {
            "total_directed_cycles": total,
            "rainbow_directed_cycles": len(rainbow_examples),
            "examples": rainbow_examples[:3],
        }
    return report


def monochromatic_reachability(
    adj: dict[tuple[int, int], int], n: int = 6, k: int = 4
) -> tuple[list[list[int]], list[list[int]]]:
    """Return (reach_bitmasks, unreachable_vertices_per_source)."""
    reach_masks: list[list[int]] = []
    unreachable: list[list[int]] = []
    for v in range(n):
        row_masks: list[int] = []
        union_reached: set[int] = set()
        for c in range(k):
            visited = {v}
            stack = [v]
            while stack:
                u = stack.pop()
                for w in range(n):
                    if adj.get((u, w)) == c and w not in visited:
                        visited.add(w)
                        stack.append(w)
            union_reached |= visited
            row_masks.append(sum(1 << w for w in visited))
        reach_masks.append(row_masks)
        unreachable.append(sorted(set(range(n)) - union_reached))
    return reach_masks, unreachable


def find_isomorphism(
    arcs_a: list[tuple[int, int, int]],
    arcs_b: list[tuple[int, int, int]],
    n: int = 6,
    k: int = 4,
) -> tuple[list[int], list[int]] | None:
    """Check if two k-coloured tournaments on n vertices are isomorphic."""
    adj_a = build_adj(arcs_a, n, k)
    adj_b = build_adj(arcs_b, n, k)
    for vp in itertools.permutations(range(n)):
        if all((vp[u], vp[v]) in adj_b for u, v in adj_a):
            for cp in itertools.permutations(range(k)):
                if all(adj_b[(vp[u], vp[v])] == cp[c] for (u, v), c in adj_a.items()):
                    return list(vp), list(cp)
    return None


def cpsat_counterexample_exists(
    n: int, k: int, forbid_lengths: tuple[int, ...], time_limit: float = 10.0
) -> str:
    """Use OR-Tools CP-SAT to check existence of a k-coloured tournament on n vertices
    with no rainbow directed cycles of lengths in `forbid_lengths` and no monochromatic source.
    """
    model = cp_model.CpModel()
    arc = {
        (i, j, c): model.NewBoolVar(f"a_{i}_{j}_{c}")
        for i in range(n)
        for j in range(n)
        if i != j
        for c in range(k)
    }
    for i in range(n):
        for j in range(i + 1, n):
            model.Add(sum(arc[i, j, c] + arc[j, i, c] for c in range(k)) == 1)

    for length in forbid_lengths:
        if length > k or length > n:
            continue
        col_perms = list(itertools.permutations(range(k), length))
        for perm in itertools.permutations(range(n), length):
            if perm[0] != min(perm):
                continue
            for cols in col_perms:
                model.Add(
                    sum(arc[perm[i], perm[(i + 1) % length], cols[i]] for i in range(length))
                    <= length - 1
                )

    for v in range(n):
        targ = [model.NewBoolVar(f"T_{v}_{w}") for w in range(n)]
        model.Add(targ[v] == 0)
        model.Add(sum(targ) == 1)
        for c in range(k):
            cut = [model.NewBoolVar(f"S_{v}_{c}_{u}") for u in range(n)]
            model.Add(cut[v] == 1)
            for w in range(n):
                if w != v:
                    model.AddBoolOr([targ[w].Not(), cut[w].Not()])
            for u in range(n):
                for w in range(n):
                    if u != w:
                        model.AddBoolOr([cut[u].Not(), cut[w], arc[u, w, c].Not()])

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 8
    status = solver.Solve(model)
    return solver.StatusName(status)


def verify_all(run_minimality: bool = True) -> dict[str, object]:
    """Run all deterministic witness checks and optional CP-SAT minimality checks."""
    adj = build_adj(WITNESS_ARCS, n=6, k=4)
    cycles = count_directed_and_rainbow_cycles(adj, n=6)
    reach_masks, unreachable = monochromatic_reachability(adj, n=6, k=4)

    # Dual (in-path) check via arc reversal
    rev_adj = {(v, u): c for (u, v), c in adj.items()}
    _, rev_unreachable = monochromatic_reachability(rev_adj, n=6, k=4)

    # Verify exact match with Lean 4 reach bitmasks and pred property
    assert reach_masks == EXPECTED_REACH, f"Mismatch: {reach_masks} != {EXPECTED_REACH}"
    for v in range(6):
        assert (v - 1) % 6 in unreachable[v], f"Vertex {v} unexpectedly reaches {(v - 1) % 6}"
    assert all(cycles[L]["rainbow_directed_cycles"] == 0 for L in range(3, 7))
    assert all(len(u) > 0 for u in rev_unreachable)

    # Compare against GSRM (2004) and modified class 2
    gsrm_adj = build_adj(GSRM_2004_ARCS, n=6, k=4)
    gsrm_cycles = count_directed_and_rainbow_cycles(gsrm_adj, n=6)
    class2_arcs = [(u, v, 0 if (u, v) == (2, 5) else c) for u, v, c in GSRM_2004_ARCS]
    iso_gsrm = find_isomorphism(WITNESS_ARCS, GSRM_2004_ARCS, n=6, k=4)
    iso_class2 = find_isomorphism(WITNESS_ARCS, class2_arcs, n=6, k=4)

    result: dict[str, object] = {
        "witness": {
            "n": 6,
            "k": 4,
            "arcs": WITNESS_ARCS,
            "is_tournament": True,
            "cycles": {str(L): cycles[L] for L in range(3, 7)},
            "reach_bitmasks": reach_masks,
            "unreachable_out_paths": unreachable,
            "has_monochromatic_source": any(len(u) == 0 for u in unreachable),
            "unreachable_in_paths_dual": rev_unreachable,
            "has_monochromatic_sink_dual": any(len(u) == 0 for u in rev_unreachable),
        },
        "comparison": {
            "gsrm_2004_rainbow_4_cycles": gsrm_cycles[4]["rainbow_directed_cycles"],
            "gsrm_2004_rainbow_4_examples": gsrm_cycles[4]["examples"],
            "isomorphic_to_gsrm_2004": iso_gsrm is not None,
            "isomorphic_to_class2_mod_2_5_to_0": iso_class2 is not None,
            "class2_isomorphism": (
                {"vertex_perm": iso_class2[0], "colour_perm": iso_class2[1]}
                if iso_class2 is not None
                else None
            ),
        },
    }

    if run_minimality:
        result["minimality_numerical_evidence"] = {
            "n5_k4_no_rc3": cpsat_counterexample_exists(5, 4, (3,)),
            "n5_k5_no_rc345": cpsat_counterexample_exists(5, 5, (3, 4, 5)),
            "n6_k3_no_rc3": cpsat_counterexample_exists(6, 3, (3,)),
        }

    return result


def main() -> int:
    res = verify_all(run_minimality=True)
    out_path = Path(__file__).resolve().parent / "results.json"
    out_path.write_text(json.dumps(res, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps(res, indent=2, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
