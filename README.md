# Learning to smell

**Can practice change which odors seem close?**

Two groups practice with the same six odors. Each odor appears once per group. Only the comparisons change. A week later, both groups try to tell apart the same two unfamiliar pairs of mixtures, P and Q.

If practice only improves overall sensitivity, the easier pair should stay easier or become tied. If experience changes the weight of particular features, the two groups might disagree about which pair is easier.

This is a synthetic experiment. The coordinates and response curves are illustrative. No participant data are used.

[Read the experiment](experiment.ipynb) · [Check the short proof](OneTest.lean) · [Inspect the two mechanisms](Mechanisms.lean)

## Choosing a test

There are 15 ways to pair the six odors into three comparisons. Choosing two different schedules gives **105 distinct designs**. Each design can be assigned to groups A and B in two ways, giving 210 ordered assignments.

I evaluated both orders because I specified the direction of the effect before the search. P should be easier for A and Q easier for B. I scored each assignment by its smallest predicted advantage across both groups and three assumed learning strengths (0.6, 1.0 and 1.4).

In this model, 32 of 210 ordered assignments give the specified ordering at all three strengths. The best design keeps a margin of at least 7.4 percentage points across those settings. Here is its prediction at strength 1.0.

| Group | Practice comparisons | P correct | Q correct |
|:--|:--|--:|--:|
| A | 1 vs 4, 2 vs 5, 3 vs 6 | **79.0%** | 69.3% |
| B | 1 vs 3, 2 vs 4, 5 vs 6 | 66.5% | **79.5%** |

These are expected probabilities under a model. Each test presents three samples, two identical and one different. The task is to pick the odd sample without naming it.

### What would the reversal establish?

Let each group have its own sensitivity curve. Assume accuracy stays flat or increases with perceptual distance. If A does strictly better on P, P must be farther apart. If B does strictly better on Q, Q must be farther apart. A single fixed ranking cannot satisfy both.

[OdorLearning.lean](OdorLearning.lean) checks this claim for any number of groups and tasks, including ties. It also checks the exact reversal threshold for the selected design at every nonnegative rational strength. Group B ties at 772583 / 5924313, approximately 0.13041. Above it the ranking reverses under a strictly increasing response curve.

A reversal alone says nothing about improvement. Both groups could perform worse than a group given equal exposure without instruction. For a prespecified task, the verified decision rule accepts a lesson only if its lower accuracy bound exceeds both upper bounds, for the other lesson and for exposure alone. Statistical coverage of those simultaneous bounds is an empirical requirement.

## Where did the change occur?

A person might sample an odor differently or place more weight on part of the incoming signal. In a simple two-stage model, feature j contributes its squared stimulus difference multiplied by an input gain and a downstream weight. Only the product enters the score. Doubling either factor gives identical predictions for every possible stimulus.

The notebook uses PyTorch automatic differentiation to compare measurement designs. The Jacobian rank counts locally distinguishable parameter directions at the specified parameter values.

| Design | Predictions | Rank out of four |
|:--|--:|--:|
| All 45 pairs of ten stimuli | 45 | 2 |
| Repeat those pairs | 90 | 2 |
| Fix input gains in the second block | 90 | 4 |
| Repeat just one pair in both conditions | 90 | 2 |

[Mechanisms.lean](Mechanisms.lean) proves a related global result for fixed-point scores. The factors are identifiable with independent feature probes, calibrated scores, positive downstream weights and an intervention that fixes the input gains while leaving the weights unchanged. It gives a counterexample when a weight is zero.

### What I would measure next

Compare free sniffing with odor pulses matched for timing, flow and intensity. Measure inhalation on every trial. Test blind discrimination, delayed recognition and recall of context separately. Check predictions on new mixtures and replicate them with new participants.

Matching airflow does not guarantee identical receptor input. A persistent reversal could also reflect attention or decision strategy. Those alternatives matter when interpreting neural activity aligned to inhalation.

## Reproduce

For an interactive version, download [index.html](index.html) and open it locally. Try strengths 0.10 and 0.15. Then choose “Weaken unpracticed distinctions” at 1.00 to see a reversal with no improvement. Custom coordinates have no formal design certificate.

The [notebook](experiment.ipynb) contains the full search, all numerical checks and the sensitivity analysis. The tests execute it in a fresh Python kernel, compare the outputs and check the files offered by the offline demo against the source files.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python test_experiment.py
```

Tested on CPU with Python 3.8.19 and PyTorch 2.4.1. The proof files are independent of Python. With Lean 4.26.0 available, run the following from the repository root.

```sh
sh verify.sh
```

The Lean files import only the standard library. The checker treats warnings as errors. It checks the mathematical statements and the arithmetic for the selected schedules. The implementation of the numerical search and biological validity of the model are separate questions.

## Related research

Anne-Lise Saive · Human olfaction, learning and memory

- [Olfactory expertise and language during perfumery training](https://doi.org/10.31234/osf.io/98d3w_v2)
- [Stable disagreement in odor descriptions](https://arxiv.org/abs/2612.18190)
- [Emotion, odor recognition and memory for an episode](https://doi.org/10.3389/fnbeh.2014.00203)
