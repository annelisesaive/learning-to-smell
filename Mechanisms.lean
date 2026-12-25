import Std

/-!
# What can a discrimination score identify?

Consider two features. On each feature an upstream gain s and a downstream
weight w multiply the squared difference x between stimuli. Coordinates
are nonnegative integers on common fixed-point scales. The score is a
latent quantity, before converting to an observed response probability.

Part 1 identifies exactly what can be recovered from all possible scores.
Part 2 constructs two explanations with identical predictions, even after
the same response function is applied.
Part 3 adds a second condition that fixes the upstream gains. Identification
requires scores on a common calibrated scale and positive downstream
weights. Uncalibrated rankings alone are insufficient.

The factors are mathematical abstractions. Controlling inhalation in an
experiment does not guarantee that feature gains have been fixed.
-/

set_option autoImplicit false
namespace Mechanisms

abbrev Pair := Nat × Nat

def effective (gain weight : Pair) : Pair :=
  (gain.1 * weight.1, gain.2 * weight.2)

def score (gain weight x : Pair) : Nat :=
  let v := effective gain weight
  v.1 * x.1 + v.2 * x.2

def unitGain : Pair := (1, 1)

/-- The coordinate probes (1,0) and (0,1) suffice. -/
theorem sameScoresIff (s w t v : Pair) :
    (∀ x, score s w x = score t v x) ↔ effective s w = effective t v := by
  constructor
  · intro h
    apply Prod.ext
    · simpa [score] using h (1, 0)
    · simpa [score] using h (0, 1)
  · intro h x
    simp only [score, h]

/-- Moving all gain to the second stage preserves the response on every
test. No assumption on the readout is needed. -/
theorem identicalResponses {Y : Type} (response : Nat → Y) (s w x : Pair) :
    response (score s w x) = response (score unitGain (effective s w) x) := by
  have h : effective s w = effective unitGain (effective s w) := by
    simp [effective, unitGain]
  rw [(sameScoresIff s w unitGain (effective s w)).mpr h x]

/-- The non-identifiability is genuine, even with all entries positive. -/
theorem distinctMechanisms :
    ∃ s w t v : Pair, s ≠ t ∧ w ≠ v ∧
      0 < s.1 * s.2 * w.1 * w.2 * t.1 * t.2 * v.1 * v.2 ∧
      (∀ x, score s w x = score t v x) ∧
      score unitGain w (1,0) ≠ score unitGain v (1,0) := by
  refine ⟨(2,1), (1,1), (1,1), (2,1), by decide, by decide, by decide, ?_, by decide⟩
  exact (sameScoresIff _ _ _ _).mpr (by decide)

/-- Fixing the first stage in one additional condition separates the
two factors if scores are observed on a common scale. -/
theorem identifiedWithControl (s w t v : Pair) (positive : 0 < w.1 ∧ 0 < w.2) :
    ((∀ x, score s w x = score t v x) ∧
     (∀ x, score unitGain w x = score unitGain v x)) ↔ s = t ∧ w = v := by
  constructor
  · rintro ⟨raw, controlled⟩
    have e := (sameScoresIff _ _ _ _).mp raw
    have c := (sameScoresIff _ _ _ _).mp controlled
    have hw : w = v := by
      simp [effective, unitGain] at c
      exact Prod.ext c.1 c.2
    subst v
    refine ⟨Prod.ext ?_ ?_, rfl⟩
    · exact Nat.eq_of_mul_eq_mul_right positive.1 (congrArg Prod.fst e)
    · exact Nat.eq_of_mul_eq_mul_right positive.2 (congrArg Prod.snd e)
  · rintro ⟨rfl, rfl⟩
    exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- If the downstream weight vanishes, a hidden change in gain survives
even the additional condition. -/
theorem zeroWeightCounterexample :
    ∃ s t w : Pair, s ≠ t ∧ (∀ x, score s w x = score t w x) ∧ w.1 = 0 := by
  refine ⟨(1,1), (2,1), (0,1), by decide, ?_, rfl⟩
  exact (sameScoresIff _ _ _ _).mpr (by decide)

end Mechanisms

#print axioms Mechanisms.sameScoresIff
#print axioms Mechanisms.identicalResponses
#print axioms Mechanisms.distinctMechanisms
#print axioms Mechanisms.identifiedWithControl
#print axioms Mechanisms.zeroWeightCounterexample
