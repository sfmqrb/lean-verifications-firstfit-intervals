#!/usr/bin/env bash
# Compile every file from source. Use Lake only to locate the dependencies.
set -euo pipefail
cd "$(dirname "$0")"
if [ -z "${FIRSTFIT_DEPS:-}" ]; then
  FIRSTFIT_DEPS=$(lake env printenv LEAN_PATH)
fi
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$FIRSTFIT_DEPS"
lean --version
set -- Shared Run Geometry Row Greedy Columns Barrier Closure Realization Offline Process Trajectory Main GraphCheck Example HalfCredits DistanceWeights Asymmetric RangeWeight ExactSum FiniteRange RangeBridge PaperTests PaperTent PaperTriangle PaperTilt PaperParameter PaperGeometric Direct Bridge Uniform SignTests WeightCheck GraphAttacks FirstFit Recurrence WordLift WordRun NamedGraph Endpoints GraphTests LocalChecks RealRows FlatCharge ColorWitness
export FIRSTFIT_MODULES="$*"
for f in *.lean; do
  case "$f" in
    Audit.lean|Replay.lean) continue ;;
  esac
  case " $* " in
    *" ${f%.lean} "*) ;;
    *) printf 'Unlisted source %s\n' "$f" >&2; exit 1 ;;
  esac
done
for mod do
  printf 'Checking %s.lean\n' "$mod"
  lean -DwarningAsError=true -o "$out/$mod.olean" "$mod.lean"
done
lean -DwarningAsError=true Audit.lean
lean -DwarningAsError=true --run Replay.lean "$@"
