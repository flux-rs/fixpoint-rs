#!/usr/bin/env bash
# How should repeated subterms be shared in what is sent to the solver: let, define-fun or :named? And does keeping
# names across pop (with :global-declarations) pay off? See the docstring of run.py. Informs PLAN.md S1 and S2.
# Takes about 30 minutes; run on an idle machine.
source "$(dirname "$0")/../common.sh"
versions
TIMEOUT=$TIMEOUT python3 -I "$(dirname "$0")/run.py"
