# PonceletAG

A scheme-theoretic approach to Poncelet's closure theorem in Lean 4, built on Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti). See [sketch.md](sketch.md) for the proof sketch.

## Building

```bash
lake update          # first time only
scripts/get-cache.sh # download prebuilt Mathlib and TauCeti oleans
lake build
```

Without the TauCeti cache, any file importing TauCeti compiles it from source.
