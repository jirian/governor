#!/usr/bin/env bash
# Download the third-party material the case studies use into datasets/.
# None of it is redistributed in this repository; see each source for its terms.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p datasets/sap
# VAC (Ferrara et al.), which also ships Stoller et al.'s ccs2007 policies.
[ -d datasets/vac ] || git clone https://github.com/trucnguyenlam/vac datasets/vac
git -C datasets/vac checkout -q d989bb08d41be7ff8067dada56bbb8845aeef8c7
# Mohawk (Jayaraman et al.), MIT licence, from the Google Code archive.
curl -sSL -o datasets/source-archive.zip \
  https://storage.googleapis.com/google-code-archive-source/v2/code.google.com/mohawk/source-archive.zip
curl -sSL -o datasets/testcases.tar.gz \
  https://storage.googleapis.com/google-code-archive-downloads/v2/code.google.com/mohawk/testcases.tar.gz
mkdir -p datasets/mohawk
unzip -qo datasets/source-archive.zip -d datasets/mohawk
tar -xzf datasets/testcases.tar.gz -C datasets/mohawk
# The bank policy (Jayaraman et al., arXiv 1110.2849), encoded by hand in scripts/bank_arbac.py.
curl -sSL -o datasets/jayaraman-bank.pdf https://arxiv.org/pdf/1110.2849
# SAP-format SoD material (MTC Skopos), fetched 2026-11-20; no licence stated.
curl -sSL -o datasets/sap/sod-matrix-sample.csv https://mtcskopos.com/resources/sod-matrix-sample.csv
curl -sSL -o datasets/sap/sod-conflicts.html https://mtcskopos.com/blog/sod-conflicts-sap/
echo "Fetched. Regenerate the derived policies with:"
echo "  .venv/bin/python scripts/sap_sod.py && .venv/bin/python scripts/arbac_bench.py"
