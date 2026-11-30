# Verification and reproducibility

- `lean-2026-11-30/` contains the exact source closure and its source
  and checked-object SHA-256 fingerprints, original successful
  compilation records, and the 23-declaration integrated audit.
- `reviews/` contains internal author-distinct mathematical reviews,
  including the actual conventional operator bridge.
- The article is rebuilt from `paper/main.tex` and `paper/refs.bib`.
- `verify_integrity.py` checks the artifact manifest and literal
  import closure; `verify_formal.py` records a fresh build and
  standard-axiom audit when the pinned dependencies are installed.

```sh
python3 verification/verify_integrity.py
python3 verification/verify_formal.py --output verification/lean-replay
```

The original checks compiled actual real-function statements;
the source closure is preserved byte-for-byte. The packaged entry
points are checked against matching compiled objects. A clean
standalone rebuild is not claimed. The operator identification is
a conventional proof, not a separately checked Mathlib theorem.

The packaged root and audit were also checked successfully against the
byte-matched pinned objects (23 standard-axiom reports).
