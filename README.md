# Inducibility of the 6-Vertex Paley Subtournament $T_6(P_7)$ Is $120/2801$

[![CI](https://github.com/ivan-fr/paley7-t6-tournament-inducibility/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/paley7-t6-tournament-inducibility/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25036578.svg)](https://doi.org/10.5281/zenodo.25036578)
[![HexagonMath](https://img.shields.io/badge/HexagonMath-2612.01058-purple.svg)](https://hexagonmath.org/2612.01058)
[![Preprint PDF](https://img.shields.io/badge/Preprint-PDF-blue.svg)](paper/main.pdf)

**Author:** Ivan Besevic (Independent Researcher, ORCID: [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465))  
**Zenodo Archive:** [10.5281/zenodo.25036578](https://doi.org/10.5281/zenodo.25036578) (Concept DOI: [10.5281/zenodo.25036577](https://doi.org/10.5281/zenodo.25036577)) | **HexagonMath:** [`hexagon:2612.01058`](https://hexagonmath.org/2612.01058) | [paper/main.pdf](paper/main.pdf)

Complete, unconditional, finite-combinatorics proof and **pure-kernel Lean 4.36.0** formalization of the exact inducibility of the unique 6-vertex subtournament $T_6(P_7) := P_7|_{\{0,1,2,3,4,5\}}$ of the 7-vertex Paley tournament $P_7$:

$$I\bigl(T_6(P_7)\bigr) \;=\; \lim_{n \to \infty} \frac{\mathrm{maxCount}_{T_6(P_7)}(n)}{\binom{n}{6}} \;=\; \frac{120}{2801} \;\approx\; 0.0428418422,$$

together with the explicit universal finite-order bound

$$16806 \cdot \mathrm{count}_{T_6(P_7)}(T) \;\le\; n^6 + 24 \cdot 10^{15}\, n^5 \qquad \text{for every } n \in \mathbb{N} \text{ and every } n\text{-vertex tournament } T.$$

The proof uses **no Szemerédi Regularity Lemma, no graphons, and no compactness**. Every computational step is verified inside the pure Lean 4.36.0 kernel (`decide +kernel`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom `axiom`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`), backed by an independent zero-float Python standard-library verifier.

---

## Architecture of the Proof (Four Exact Pillars)

1. **Pillar 1 — Clean Blow-Up Recursion & 6-Simplex Muirhead-SOS Inequality (`SimplexIneq.lean`, `LowerBound.lean`):**
   Since $T_6(P_7)$ is prime and every 6-subset of $P_7$ induces $T_6(P_7)$, any clean $P_7$ blow-up with part sizes $a_0,\dots,a_6$ satisfies $\mathrm{count}_{T_6(P_7)}(T) = e_6(a_0,\dots,a_6) + \sum_{i=0}^6 \mathrm{count}_{T_6(P_7)}(T[A_i])$. A 9-step 6-variable Muirhead sum-of-squares chain proves
   $$16806\, e_6(a_0,\dots,a_6) + \sum_{i=0}^6 a_i^6 \;\le\; \left(\sum_{i=0}^6 a_i\right)^6.$$
   The matching iterated balanced $P_7$ blow-up satisfies $n^6 \le 16806 \cdot \mathrm{maxCount}_{T_6(P_7)}(n) + 500\,n^5$.

2. **Pillar 2 — Order-7 Quantitative Flag-Algebra Stability via $T_{11}$-Seeds (`FlagCert/`):**
   Seeding with the prime 5-vertex subtournament $T_{11}$ keeps the entire stability certificate at order 7 (`456` unlabeled hosts, 12 pure-kernel shards `Shard01..12`), with **only 3 active PSD blocks of total rank 24** (`t=1, m=4` rank 4; `t=3, m=5` $T_3$ rank 8; `t=3, m=5` $C_3$ rank 12; `scale = 50000`, `bound = -30288041280 / 88200000000000 ≈ -3.434e-4 < 0`). Exact finite averaging over $n^{\underline{7}}$ injective 7-tuples proves that for every $n \ge N_0 = 10^{15}$ with $2801 \cdot \mathrm{count}_{T_6(P_7)}(T) \ge 120 \binom{n}{6}$, there exists a $T_{11}$-seeded partition $P$ satisfying
   $$20\,\varepsilon_B(P) + 120\,\varepsilon_E(P) + 200\,\mathrm{bal}(P) \;\le\; \frac{1}{40}.$$

3. **Pillar 3 — Multilinear & Convex-Quadratic Corner-Maximum Cleaning (`Bernstein/Engine.lean`, `Boxes.lean`, `VertexDeg.lean`, `Cleaning.lean`):**
   Because every 5-subset of $T_6(P_7)$ induces prime $T_{11}$, all mixed non-rainbow 5-part-types vanish identically. Thus the rainbow degree polynomial is purely multilinear and the corner-0 reorientation objective is convex quadratic, attaining box maxima at the $2^7 = 128$ corners — requiring just **11 pure-integer 128-corner box checks** (5 Pass-1 half-cube orbits covering all 114 non-$P_7$ half-cubes under the 42-element group $\mathrm{Aut}(P_7) \times \{\mathrm{id}, \mathrm{negFlip}\}$, plus 6 corner-0 cube-slope boxes) and a 7-step contraction driving the per-vertex bad crossing degree to $d_{\max} \le 1/60$ with zero bad vertices ($B_A = \emptyset$), $\mathrm{bal}(A) \le (1/80)^2$, and $\varepsilon_E(A) \le 1/2000$.

4. **Pillar 4 — Simultaneous-Flip Closure (`Bernstein/SimFlip.lean`, `Main.lean`):**
   Single-bad-arc 6-subsets lose 5/5 rainbow copies and create 0 non-rainbow copies (from $T_{11}$ primeness and out-degree bounds $\{2, 3\}$ of $T_6(P_7)$). A 6-vertex graph dichotomy (disjoint pairs, $K_{1,3}$, exact $P_3$ weight $\le 2$, exact $K_3$ weight $\le 4$) proves that simultaneously flipping all remaining bad crossing arcs strictly increases $\mathrm{count}_{T_6(P_7)}$ with a 34.2% margin, closing the strong induction on $n$.

---

## Audited Lean 4.36.0 Theorems (`lean/CheckAxioms.lean`)

All 7 theorems are checked in CI against `[propext, Classical.choice, Quot.sound]`:
- `Paley7T6Inducibility.finite_upper_bound`
- `Paley7T6Inducibility.maxCountT6_upper_bound`
- `Paley7T6Inducibility.paley7_t6_inducibility_exact`
- `Paley7T6Inducibility.countT6_P7Iter`
- `Paley7T6Inducibility.maxCountT6_lower_bound`
- `Paley7T6Inducibility.FlagCert.exists_stable_T11_seed`
- `Paley7T6Inducibility.extremal_is_clean_P7_blowup`

---

## Independent Verification & Reproduction

### 1. Exact Zero-Float Python Stdlib Verifier (runs in ~3 seconds)
```bash
sha256sum -c certs/SHA256SUMS
python3 verifier/verify_cert.py
```

### 2. Pure-Kernel Lean 4.36.0 Build & Strict Axiom Audit
```bash
cd lean
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

### 3. Preprint PDF (`paper/main.tex` -> `paper/main.pdf`)
```bash
cd paper
tectonic main.tex
```

---

## Repository Layout

- `lean/Paley7T6Inducibility/` — 25 modular Lean 4.36.0 source files (`Defs`, `Classify7`, `SimplexIneq`, `LowerBound`, `FlagCert/*`, `Bernstein/*`, `Cleaning`, `Main`)
- `lean/CheckAxioms.lean` — strict `#print axioms` audit script for all 7 main theorems
- `certs/t6_p7_stability_cert.json` & `certs/SHA256SUMS` — exact integer order-7 stability certificate (32 KB, 3 blocks, total rank 24)
- `verifier/verify_cert.py` — standalone zero-float Python stdlib verifier (SHA-256, structural checks, Pillar 1–4, exact Lean-to-JSON equality)
- `paper/main.tex` & `paper/main.pdf` — pure 7-bit ASCII LaTeX preprint and compiled PDF

---

## Author & Acknowledgments

- **Author:** Ivan Besevic (Independent Researcher, ORCID: [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465))
- **Acknowledgments:** The author thanks **Google Gemini Neon** for research, algorithmic, and formal-verification assistance throughout the development of this proof and its Lean 4.36.0 formalization.
- **License:** MIT (`LICENSE`).
