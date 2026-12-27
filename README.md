# Lean 4.36.0 proofs of exact book Ramsey numbers

This repository archives attested Lean 4.36.0 upper-bound proofs for off-diagonal book Ramsey numbers targeting [Leaps in Bounds](https://github.com/daniel-munro/leaps-in-bounds).

- Author: Christopher Hamilton (ORCID [0009-0007-5367-8615](https://orcid.org/0009-0007-5367-8615))
- Release tag: `v1.0.0` (pinned 40-hex commit recorded in the Leaps in Bounds certificate)
- Target record (`v1.0.0`): `book-ramsey-9-15`, upper bound `49` (matching the existing order-48 avoiding graph by `laserbear`, establishing `R(B_9, B_15) = 49`)

## Status (`v1.0.0`: `R(B_9, B_15) <= 49`)

`Complete: all six degree-loss branches (h in {3, 5, 7, 9, 11, 13}) closed, unconditional upper and upper49_mathlib proved and replayed`

| Part | State |
|---|---|
| `LeapsInBounds.Proofs.BookRamsey915` | Complete. `547` modules, `105,639` lines, `15,404,626` bytes. `lake build --wfail` passes with `0` warnings; `547/547` single-module `lake env leanchecker` replays pass with `0` failures. |
| Order-49 positive replay (`scripts/check_lean.lean`) | Literal `{}` (0 errors across `upper-49`, `mathlib-49`, `statement-match-49`), exit `0`, `5,887` s, peak `14.30` GiB RSS. |
| Six-control replay (`replays/check.py`, order 49 + order 48) | Pass: `positive_errors = {}` (`upper-49`, `mathlib-49`, `statement-match-49` accepted), all three order-48 controls rejected with exact type mismatches; exit `0`, `5,613.0` s (`1:33:33`), peak `14.33` GiB RSS, `0` swaps. |

## The theorem (`book-ramsey-9-15`)

```lean
theorem LeapsInBounds.Proofs.BookRamsey915.upper :
    LeapsInBounds.BookRamsey.UpperBound 9 15 49
```

`LeapsInBounds.Proofs.BookRamsey915.upper49_mathlib` states the same bound with `UpperBound` and `HasBook` unfolded into Mathlib predicates on `SimpleGraph (Fin 49)` and `Finset.card`. `LeapsInBounds/Proofs/BookRamsey915/StatementMatch.lean` proves the match with the trusted statement by `Iff.rfl`:

```lean
theorem statement :
    LeapsInBounds.BookRamsey.UpperBound 9 15 49 ↔
    ∀ G : SimpleGraph (Fin 49),
      (∃ u v, G.Adj u v ∧ ∃ s : Finset (Fin 49), s.card = 9 ∧ ∀ w ∈ s, G.Adj u w ∧ G.Adj v w) ∨
      (∃ u v, Gᶜ.Adj u v ∧ ∃ s : Finset (Fin 49), s.card = 15 ∧ ∀ w ∈ s, Gᶜ.Adj u w ∧ Gᶜ.Adj v w) :=
  Iff.rfl
```

The upstream checker permits only `propext`, `Classical.choice`, and `Quot.sound`. Source screening verifies zero occurrences of `meta import Lean`, `Lean.Elab`, `elabCommand`, `evalExpr`, `implemented_by`, `sorry`, `sorryAx`, custom `axiom` declarations, and `native_decide`.

## Architecture

```
LeapsInBounds/Statements/BookRamsey.lean   trusted statement, unchanged from upstream
        |
Proofs/BookRamsey915/{Graph,Degree,Clean,Cycles,Charge,Border,Top}.lean
        |                                  bordered equations T^2 = 65I - 4K, TK = KT,
        |                                  degree-loss reduction h in {3,5,7,9,11,13}
Proofs/BookRamsey915/{Five,Seven,Thirteen}.lean
        |                                  spectral/Bernstein forms (h = 5, 7) and
        |                                  clean-column sign-projection trace bound (h = 13)
Proofs/BookRamsey915/{Nine,Eleven}.lean    algebraic-integer norms on X = (t-7)/2,
        |                                  degree-8 Bernstein bounds, rational log majorants,
        |                                  41 general integer separating forms
Proofs/BookRamsey915/ThreeLabeled.lean     3-vertex low-class incidence over 11 internal shapes,
        |                                  top-pair deficit split, 46 labeled separating forms
Proofs/BookRamsey915/Bound.lean            unconditional theorem upper : UpperBound 9 15 49
Proofs/BookRamsey915/{MathlibUpper,StatementMatch}.lean
                                           pure-Mathlib statement & Iff.rfl equivalence
```

## Layout

| Path | Content |
|---|---|
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Copied unchanged from upstream `formal/` at commit `5468efa62d8ed560899c8206859eeb33a53d5ee7`. Lean `4.36.0` and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. |
| `LeapsInBounds/Statements/BookRamsey.lean` | Trusted statement, unchanged (`SHA-256: 87cf3ad22d72aa0a2a4a6662fce2a87c7df1beddf9c5410cf60147b286d3890f`). |
| `LeapsInBounds/Proofs/BookRamsey915/` | Proof modules: `547` files, `105,639` lines, `15,404,626` bytes. |
| `scripts/check_lean.lean` | Unmodified upstream serial checker (`SHA-256: 671b5b0594e0d254be960607d185eff8048f878e5aa616d1b549fec0649978dd`). |
| `replays/book-ramsey-9-15.json` | Six replay controls (`upper`, `mathlib`, `statement-match` at `49` and `48`). |
| `replays/book-ramsey-9-15-pos49.json` | Positive order-49 controls (`upper-49`, `mathlib-49`, `statement-match-49`). |
| `replays/check.py` | Serial runner invoking the unmodified upstream `scripts/check_lean.lean`. |
| `replays/author-result.json` | Raw output and timing of the author's six-control replay. |
| `SHA256SUMS.txt` | SHA-256 digest of every tracked source file. |

## Reproduce

The full serial replay requires Linux, `elan`, Python 3, and about `15` GiB of RAM.

1. Clone the repository and check out the pinned tag:

   ```bash
   git clone https://github.com/hamiltoneyeinc/book-ramsey-exact-lean
   cd book-ramsey-exact-lean
   git checkout v1.0.0
   ```

2. Verify source checksums, fetch the Mathlib cache, and build:

   ```bash
   sha256sum -c SHA256SUMS.txt
   lake exe cache get
   lake build --wfail
   ```

3. Run the unmodified upstream six-control checker:

   ```bash
   python3 -B replays/check.py
   ```

   The checker must accept all three controls at `49` and report exact type mismatches on all three controls at `48`.

4. Optional single-module kernel check and axiom print:

   ```bash
   lake env leanchecker LeapsInBounds.Proofs.BookRamsey915.Bound
   printf 'import LeapsInBounds.Proofs.BookRamsey915.Bound\n#print axioms LeapsInBounds.Proofs.BookRamsey915.upper\n' | lake env lean --stdin
   ```

   The axiom report is `[propext, Classical.choice, Quot.sound]`.

## Disclosure

Found and formalised with AI agents under the direction of the submitter, who ran the verification checks.

## License and citation

MIT license. See `LICENSE` and `CITATION.cff`.
