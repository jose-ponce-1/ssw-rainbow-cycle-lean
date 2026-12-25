# AI & Computational Resource Disclosure (Leiden Declaration 2026 Compliant)

## Author & Role Transparency
- **Contributor:** Jose Antonio Ponce Cerón (`0joseponce0@gmail.com`, `github.com/jose-ponce-1`), Computer Science Engineering student (*Grado en Ingeniería Informática*), **Universidad de Málaga (UMA)**.
- **Problem:** Refutation of Matt DeVos's Rainbow Directed Cycle Question (`SandsSauerWoodrow.sands_sauer_woodrow.variants.rainbow_cycle` in `google-deepmind/formal-conjectures`).
- **Date:** 2026-12-24.
- **Scope of Human Contribution:** Research direction, software engineering, verification pipeline design, compute funding (Google AI Pro subscription + local workstation), and formal verification auditing in Lean 4.
- **Honest Mathematical Attribution:** I do **not** claim manual pure-mathematics authorship of AI-assisted solver formulations or Lean 4 tactic scripts. The mathematical validity of the refutation rests entirely on machine-checked Lean 4 kernel verification of `Solution.lean` against `Challenge.lean` (zero `sorry` in `Solution.lean`, zero `native_decide`, standard Lean axioms `[propext, Classical.choice, Quot.sound]` only; `Challenge.lean` deliberately holds the single `sorry` placeholder for Palomar Comparator). We also note transparently that our CP-SAT witness is isomorphic to the second 6-vertex, 4-colour isomorphism class listed in the computational search of `kbuehler17/ssw-four-colours-lean` (`PALOMAR-2026-12-21-000079`), while this repository establishes and formally proves in Lean 4 that this class avoids all rainbow directed cycles of every length and refutes DeVos's open question (broader priority in the mathematical literature is unknown).

## AI Models & Tools Used
- **LLM / Multi-Agent Reasoning, Formalization & Blind Adversarial Review:** Google AI Pro (Gemini / Antigravity workflow with an isolated AI "Blind Mathematical Referee" subagent audit).
- **Combinatorial Witness Search & Independent Verification:** Python 3.13 + Google OR-Tools CP-SAT (`scripts/verify_counterexample.py`).
- **Formal Proof Assistant:** Lean 4 (`leanprover/lean4:v4.36.0`) with Mathlib (`v4.36.0`).

## What Each Check Establishes (and Its Limits)
1. **Statement Integrity (`Challenge.lean` / `Solution.lean` / `comparator.json`):** Checked character-for-character (including `set_option pp.all true`) against `FormalConjectures/Other/SandsSauerWoodrow.lean` and `FormalConjecturesForMathlib/Combinatorics/Digraph/Tournament.lean`, and verified by Palomar Comparator.
2. **Lean 4 Kernel Verification:** `lake build Challenge Solution` and `#print axioms` establish for `SandsSauerWoodrow.sands_sauer_woodrow.variants.rainbow_cycle` in `Solution.lean` that `sorryAx`, `Lean.ofReduceBool`, and `Lean.trustCompiler` (`native_decide`) are all absent, and only standard Lean axioms `[propext, Classical.choice, Quot.sound]` appear.
3. **Independent Deterministic Python Verification:** `scripts/verify_counterexample.py` independently validates tournament axioms, exhaustively enumerates all directed cycles of lengths 3..6 (confirming 0 rainbow directed cycles), checks out-path and dual in-path monochromatic reachability, confirms isomorphism with the modified 6-vertex class, and reports CP-SAT minimality checks as separate computational evidence.
4. **AI Blind Adversarial Review:** Internal self-assessment by an isolated AI subagent (`VERDICT: PASS`, `OPEN_OBJECTIONS: 0`). This is an automated pre-check and does **not** substitute for human mathematical peer review.

---

## Declaración de Transparencia (Español — UMA / Palomar)
Como estudiante de **Grado en Ingeniería Informática en la Universidad de Málaga (UMA)**, financio, diseño y audito este pipeline abierto que combina modelos de IA (Google AI Pro / Gemini / Antigravity), búsqueda combinatoria con OR-Tools CP-SAT, verificación determinista en Python y demostración formal en **Lean 4 (`v4.36.0`)**. No me atribuyo ningún mérito matemático manual que corresponda a la IA: la validez matemática de la refutación descansa íntegramente en la verificación por el kernel de Lean 4 de `Solution.lean` frente a `Challenge.lean` (cero `sorry`, cero `native_decide`, únicamente axiomas estándar `[propext, Classical.choice, Quot.sound]`).
