#!/usr/bin/env bash
# Download prebuilt oleans: Mathlib from its cache, TauCeti from the TauCeti Lake cache.
set -u
cd "$(dirname "$0")/.."
lake exe cache get
for i in 1 2 3 4 5; do
  LAKE_CONFIG=scripts/lake-cache.toml lake cache get --service tauceti-public \
    --repo TauCetiProject/TauCeti --package=TauCeti && exit 0
  echo "TauCeti cache download incomplete (attempt $i); retrying missing artifacts"
done
exit 1
