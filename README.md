# PonceletAG

A scheme-theoretic approach to Poncelet's closure theorem in Lean 4, built on Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti).

This is an experiment of using Claude to generate Lean proof. I provided the proof sketch, initial definitions and reference to my non-scheme-theoretic project (https://github.com/wwylele/Poncelet), then let Claude generated most code on its own. I continuously provided instructions for overall project structure and best practices.

Doc: https://wwylele.github.io/PonceletAG/docs/

## Building

```bash
scripts/get-cache.sh # download prebuilt Mathlib and TauCeti oleans
lake build
```
