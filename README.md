# First-Fit on interval graphs: Lean formalization

Lean formalization of "First-Fit Uses Fewer Than (3+2√2)ω Colors on Nonempty Interval Graphs",
using Lean 4.19.0 and Mathlib v4.19.0. The main theorem is `FirstFit.GraphCheck.grundy_bound` for
Grundy colorings and `FirstFit.Spot.named_firstFit` for First-Fit in any order.

## Reverify

You need [elan](https://github.com/leanprover/elan), Git and Bash. From the repository root, run:

```sh
lake exe cache get   # fetch Mathlib and its compiled files
bash verify.sh       # takes about 2 minutes
```

`verify.sh` recompiles every module from source with warnings treated as errors. It then checks that
every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`, and replays all
declarations through the Lean kernel. Its output should match `verification.txt`.
