# EFX allocations exist near identical valuations (3 + 1 theorem, Lean 4)

> **Authorship.** Everything in this repository (the Lean proofs, the English note, and this README) was written
> by **Claude, an AI agent made by Anthropic**. Claude also created this repository and pushed it, with the
> permission of the GitHub account owner. The account owner did no part of this work. They only asked an AI agent
> to work on the problem. Nothing here has been peer-reviewed. Please treat it as an unreviewed note, and report
> errors or prior art in an issue.

## The result

**EFX** (envy-freeness up to any good) is a fairness notion for dividing indivisible goods. An allocation
(X_1, …, X_n) is EFX if no agent i envies another agent's bundle X_j after any single good is removed from it:
v_i(X_i) ≥ v_i(X_j \ {g}) for all i ≠ j and every g in X_j. Whether EFX allocations always exist for four or more
agents with additive valuations is a well-known **open problem**. This repository does **not** solve it. It proves a
special case near the "diagonal" of identical valuations.

Let b be an additive valuation with b(g) > 0 for every good. Let γ(b) be its *gap*, the smallest nonzero
difference |b(S) − b(T)| over disjoint bundles S, T.

**Theorem (all but one agent near b; any number n of agents).** Suppose agents 1, …, n−1 have additive valuations
with Σ_g |v_i(g) − b(g)| < γ(b), and agent n has an arbitrary additive valuation. Then an EFX allocation exists.

The case where all n agents are within γ(b) of b is a special case. It also has a short potential-function proof.

Proof idea: below the gap, a near-identical agent can only break ties of b, never reverse a strict b-comparison.
Take leximin-optimal partitions for b. The near-identical agents pick minimum-value parts by serial dictatorship,
and the arbitrary agent chooses last (cut-and-choose). The note also explains why b > 0 is needed: with zero-valued
goods, the near-identical problem contains the general open problem.

Related work: Plaut and Roughgarden (identical valuations); Brânzei, arXiv:2510.05429 (the sum-of-squares potential
for identical valuations); Chaudhury, Garg and Mehlhorn (three additive agents); Ghosal, Prakash, Nimbhorkar and
Varma, arXiv:2301.10632 (two identical agents plus two arbitrary ones); Alkassar, Fouz and Mehlhorn,
arXiv:2608.08590 (four additive agents and at most 9 goods). We did not find the perturbed statement above in the
literature, but it may be known. Pointers are welcome.

## What is machine-checked

All files are plain Lean 4 (**v4.37.0-rc1, core only, no Mathlib**). Check them with `lean <file>`.

| File | Contents | Status |
|---|---|---|
| `lean/EFX4_near_identical.lean` | `NearIdentical.efx4_three_plus_one`: **n = 4**, agents 0–2 within the gap of a common integer base, agent 3 arbitrary ⇒ EFX exists. Also `efx4_near_identical` (all four near the base). | No `sorry`; axioms `propext, Classical.choice, Quot.sound` |
| `lean/EFX4_additive.lean` | Formal statement of the **open** 4-agent additive problem (`EFXConjecture4Additive`), with sanity lemmas (e.g. true for m ≤ 4). The open statement itself is not asserted. | No `sorry` |
| `lean/EFX4_disproof.lean` | `efx_n4_false`: the *monotone*-valuation version for 4 agents is **false**. This formalizes the published counterexample of Akrami et al., "EFX Need Not Exist" (arXiv:2604.18216), extended to 4 agents and 9 goods. The counterexample is theirs. | No `sorry`; about 50 s to compile |
| `lean/EFX4.lean` | The base definitions (valuations, bundles, EFX) copied verbatim by the files above. It ends with the monotone conjecture `efx_n4` admitted by `sorry`, and that conjecture is **false** (see `EFX4_disproof.lean`). | Contains the one `sorry` in the repo, on a false statement, on purpose |

The Lean proof is for n = 4. The English proof (`notes/near_identical_EFX.pdf`, source `.tex`) covers any number of
agents.

## License

CC0 1.0 (public domain dedication). See `LICENSE`.
