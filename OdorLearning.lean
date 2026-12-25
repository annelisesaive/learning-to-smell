import Std

/-!
# When can training reverse which test is easier?

P and Q are discrimination tasks. A and B are groups receiving different
training. A score is the population probability of success (or any ordered
measure of performance). Higher is better. The population qualification
matters: sampling noise can reverse observed proportions.

Part 1: a necessary and sufficient condition for a common ordinal ranking.
Part 2: an exact two-task test when scores are known only within intervals.
Part 3: a certificate for two synthetic practice schedules found in PyTorch.
Part 4: a counterexample separating a reversal from a benefit.

Uses only the Lean 4 standard library. Run: lean OdorLearning.lean
-/

set_option autoImplicit false

namespace OdorLearning

section Order
variable {Group Task Score : Type} [LE Score] [LT Score]
  [Std.IsLinearOrder Score] [Std.LawfulOrderLT Score]

/-- Every pair of tasks is comparable. Ties are allowed. -/
def SharedOrder (p : Group → Task → Score) : Prop :=
  ∃ r : Task → Task → Prop,
    (∀ i j, r i j ∨ r j i) ∧
    (∀ i j k, r i j → r j k → r i k) ∧
    (∀ g i j, r i j → p g i ≤ p g j)

/-- Two groups give opposite *strict* rankings to the same tasks. -/
def Reversal (p : Group → Task → Score) : Prop :=
  ∃ a b i j, p a j < p a i ∧ p b i < p b j

omit [LT Score] [Std.IsLinearOrder Score] [Std.LawfulOrderLT Score] in
/-- A shared scalar distance and a separate nondecreasing response function
per group induce a common order. The functions can have flat regions. -/
theorem sharedDistance {D : Type} [LE D] [Std.IsLinearOrder D]
    (distance : Task → D) (response : Group → D → Score)
    (mono : ∀ g x y, x ≤ y → response g x ≤ response g y) :
    SharedOrder (fun g i => response g (distance i)) :=
  ⟨fun i j => distance i ≤ distance j,
   fun _ _ => Std.le_total,
   fun _ _ _ hij hjk => Std.le_trans hij hjk,
   fun g i j => mono g (distance i) (distance j)⟩

omit [Std.IsLinearOrder Score] in
/-- The core impossibility proof only needs comparability and monotonicity. -/
theorem noReversal {p : Group → Task → Score} (h : SharedOrder p) :
    ¬ Reversal p := by
  obtain ⟨r, total, _, mono⟩ := h
  rintro ⟨a, b, i, j, ha, hb⟩
  cases total i j with
  | inl hij => exact ((Std.LawfulOrderLT.lt_iff _ _).mp ha).2 (mono a i j hij)
  | inr hji => exact ((Std.LawfulOrderLT.lt_iff _ _).mp hb).2 (mono b j i hji)

omit [Std.IsLinearOrder Score] in
/-- Main claim of the experiment, for any number of tasks and groups. -/
theorem fixedMapCannotReverse {D : Type} [LE D] [Std.IsLinearOrder D]
    (distance : Task → D) (response : Group → D → Score)
    (mono : ∀ g x y, x ≤ y → response g x ≤ response g y) :
    ¬ Reversal (fun g i => response g (distance i)) :=
  noReversal (sharedDistance distance response mono)

private theorem strictOfNotLE {x y : Score} (h : ¬ x ≤ y) : y < x :=
  (Std.LawfulOrderLT.lt_iff _ _).mpr ⟨Std.le_total.resolve_left h, h⟩

/-- Converse for ordinal rankings. Construct the order by requiring unanimous
weak comparison. This does not claim existence of a Euclidean embedding. -/
theorem sharedOrderIffNoReversal (p : Group → Task → Score) :
    SharedOrder p ↔ ¬ Reversal p := by
  refine ⟨noReversal, ?_⟩
  intro hn
  refine ⟨fun i j => ∀ g, p g i ≤ p g j, ?_,
    fun _ _ _ hij hjk g => Std.le_trans (hij g) (hjk g), fun g _ _ hij => hij g⟩
  intro i j
  by_cases hij : ∀ g, p g i ≤ p g j
  · exact Or.inl hij
  · obtain ⟨a, ha⟩ := Classical.not_forall.mp hij
    right
    intro b
    apply Classical.byContradiction
    intro hb
    exact hn ⟨a, b, i, j, strictOfNotLE ha, strictOfNotLE hb⟩

/-- An interval encloses an unknown population score. -/
structure Band (S : Type) [LE S] where
  lo : S
  hi : S
  valid : lo ≤ hi

def Within (s : Score) (band : Band Score) : Prop := band.lo ≤ s ∧ s ≤ band.hi

/-- Scores chosen within the bands can give P and Q a common ordering. -/
def FitsBands (p q : Group → Band Score) : Prop :=
  ∃ x y : Group → Score, (∀ g, Within (x g) (p g) ∧ Within (y g) (q g)) ∧
    ((∀ g, x g ≤ y g) ∨ (∀ g, y g ≤ x g))

omit [LT Score] [Std.LawfulOrderLT Score] in
/-- Exact feasibility under simultaneous rectangular bounds. For each
possible ranking, the favorable endpoints witness sufficiency. -/
theorem fitsBandsIff (p q : Group → Band Score) :
    FitsBands p q ↔
      (∀ g, (p g).lo ≤ (q g).hi) ∨ (∀ g, (q g).lo ≤ (p g).hi) := by
  constructor
  · rintro ⟨x, y, cover, order⟩
    cases order with
    | inl h => exact Or.inl fun g =>
        Std.le_trans (cover g).1.1 (Std.le_trans (h g) (cover g).2.2)
    | inr h => exact Or.inr fun g =>
        Std.le_trans (cover g).2.1 (Std.le_trans (h g) (cover g).1.2)
  · intro order
    cases order with
    | inl h => exact ⟨fun g => (p g).lo, fun g => (q g).hi,
        fun g => ⟨⟨Std.le_refl _, (p g).valid⟩, ⟨(q g).valid, Std.le_refl _⟩⟩, Or.inl h⟩
    | inr h => exact ⟨fun g => (p g).hi, fun g => (q g).lo,
        fun g => ⟨⟨(p g).valid, Std.le_refl _⟩, ⟨Std.le_refl _, (q g).valid⟩⟩, Or.inr h⟩

/-- Reject exactly when opposite strict rankings are forced. Touching
intervals alone do not suffice. Band coverage is a statistical assumption. -/
theorem rejectionIffSeparated (p q : Group → Band Score) :
    ¬ FitsBands p q ↔
      ∃ a b, (q a).hi < (p a).lo ∧ (p b).hi < (q b).lo := by
  rw [fitsBandsIff]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Classical.not_forall.mp (fun h₁ => h (Or.inl h₁))
    obtain ⟨b, hb⟩ := Classical.not_forall.mp (fun h₂ => h (Or.inr h₂))
    exact ⟨a, b, strictOfNotLE ha, strictOfNotLE hb⟩
  · rintro ⟨a, b, ha, hb⟩ order
    cases order with
    | inl h => exact ((Std.LawfulOrderLT.lt_iff _ _).mp ha).2 (h a)
    | inr h => exact ((Std.LawfulOrderLT.lt_iff _ _).mp hb).2 (h b)

/-- For one target task, lesson A robustly beats both lesson B and matched
exposure if it does so for every score triple in the supplied intervals.
The bounds are assumed to cover population scores simultaneously. -/
def RobustBenefit (a b control : Band Score) : Prop :=
  ∀ x y z, Within x a → Within y b → Within z control → y < x ∧ z < x

/-- An exact criterion for accepting a training comparison under these
rectangular bounds. Necessity follows by choosing the least favorable values. -/
theorem robustBenefitIff (a b control : Band Score) :
    RobustBenefit a b control ↔ b.hi < a.lo ∧ control.hi < a.lo := by
  constructor
  · intro h
    exact h a.lo b.hi control.hi ⟨Std.le_refl _, a.valid⟩
      ⟨b.valid, Std.le_refl _⟩ ⟨control.valid, Std.le_refl _⟩
  · rintro ⟨hb, hc⟩ x y z hx hy hz
    constructor
    · exact strictOfNotLE fun h => ((Std.LawfulOrderLT.lt_iff _ _).mp hb).2
        (Std.le_trans hx.1 (Std.le_trans h hy.2))
    · exact strictOfNotLE fun h => ((Std.LawfulOrderLT.lt_iff _ _).mp hc).2
        (Std.le_trans hx.1 (Std.le_trans h hz.2))

end Order

/- An executable decision rule. Use a common fixed-point scale with
outward rounding for all six endpoints, for example basis points.
A false result means abstain on A, not automatically choose B. -/
def rewardA (a b control : Band Nat) : Bool :=
  decide (b.hi < a.lo ∧ control.hi < a.lo)

theorem rewardACorrect (a b control : Band Nat) :
    rewardA a b control = true ↔ RobustBenefit a b control := by
  rw [robustBenefitIff]
  exact decide_eq_true_iff

example : rewardA ⟨79,83,by decide⟩ ⟨64,70,by decide⟩ ⟨69,74,by decide⟩ = true := by
  decide

example : rewardA ⟨74,83,by decide⟩ ⟨64,70,by decide⟩ ⟨69,74,by decide⟩ = false := by
  decide

namespace Synthetic

/- Coordinates are in hundredths. A pair of squared differences is in
ten-thousandths. All arithmetic here is exact, with no floating point. -/
abbrev Point := Nat × Nat
abbrev Lesson := List (Nat × Nat)

def odor : Nat → Point
  | 1 => (10,18)
  | 2 => (85,15)
  | 3 => (13,82)
  | 4 => (90,77)
  | 5 => (47,5)
  | 6 => (54,93)
  | _ => (0,0)

def lessonA : Lesson := [(1,4),(2,5),(3,6)]
def lessonB : Lesson := [(1,3),(2,4),(5,6)]

def exposure (l : Lesson) : List Nat :=
  l.flatMap fun ij => [ij.1, ij.2]

theorem matchedExposure :
    (exposure lessonA).Perm [1,2,3,4,5,6] ∧ (exposure lessonB).Perm [1,2,3,4,5,6] := by
  decide

def sq (x y : Nat) := (x-y + (y-x))^2
def delta (u v : Point) : Point := (sq u.1 v.1, sq u.2 v.2)

def practice (l : Lesson) : Point :=
  l.foldl (fun w ij =>
    let v := delta (odor ij.1) (odor ij.2)
    (w.1+v.1, w.2+v.2)) (0,0)

def p : Point := delta (21,35) (68,41)
def q : Point := delta (35,27) (43,71)

theorem coordinates :
    practice lessonA = (9525,3702) ∧ practice lessonB = (83,15684) ∧
    p = (2209,36) ∧ q = (64,1936) := by decide

/-- Numerator of squared distance in the feature-reweighting model.
With strength n/d, the omitted denominator is 10000 (w₁ + w₂) d.
It is positive and identical for both tests within a lesson when d > 0. -/
def score (l : Lesson) (test : Point) (n d : Nat) : Nat :=
  let w := practice l
  ((w.1+w.2)*(test.1+test.2))*d + (w.1*test.1+w.2*test.2)*n

theorem firstLesson (n d : Nat) (hd : 0 < d) :
    score lessonA q n d < score lessonA p n d := by
  change 26454000*d + 7776672*n < 29694615*d + 21173997*n
  omega

theorem secondLessonIff (n d : Nat) :
    score lessonB p n d < score lessonB q n d ↔ 772583*d < 5924313*n := by
  change 35396915*d + 747971*n < 31534000*d + 30369536*n ↔ _
  omega

def PredictedReversal (n d : Nat) : Prop :=
  score lessonA q n d < score lessonA p n d ∧ score lessonB p n d < score lessonB q n d

/-- Necessary and sufficient for all nonnegative rational strengths,
including all settings between and beyond the search grid. -/
theorem reversalThreshold (n d : Nat) (hd : 0 < d) :
    PredictedReversal n d ↔ 772583*d < 5924313*n := by
  exact ⟨fun h => (secondLessonIff n d).mp h.2,
    fun h => ⟨firstLesson n d hd, (secondLessonIff n d).mpr h⟩⟩

theorem boundaryTie :
    score lessonB p 772583 5924313 = score lessonB q 772583 5924313 := by decide

theorem searchRange (n d : Nat) (hd : 0 < d) (lo : 3*d ≤ 5*n) :
    PredictedReversal n d :=
  (reversalThreshold n d hd).mpr (by omega)

/-- Any strictly increasing response curves preserve the design prediction.
Curves may differ, because each group uses its own positive denominator. -/
theorem predictedAccuracy {S : Type} [LT S]
    (a b : Nat → S) (ma : ∀ i j, i < j → a i < a j) (mb : ∀ i j, i < j → b i < b j)
    (n d : Nat) (hd : 0 < d) (h : 772583*d < 5924313*n) :
    a (score lessonA q n d) < a (score lessonA p n d) ∧
    b (score lessonB p n d) < b (score lessonB q n d) := by
  obtain ⟨ha, hb⟩ := (reversalThreshold n d hd).mpr h
  exact ⟨ma _ _ ha, mb _ _ hb⟩

end Synthetic

/-- Scores in percentage points. Even a strict reversal can leave BOTH
trained groups worse on BOTH tasks than exposure without instruction. -/
theorem reversalCanHurtBoth :
    ∃ ap aq bp bq controlP controlQ : Nat,
      controlP ≤ 100 ∧ controlQ ≤ 100 ∧ aq < ap ∧ bp < bq ∧
      ap < controlP ∧ bp < controlP ∧ aq < controlQ ∧ bq < controlQ :=
  ⟨70,58,58,70,75,75,by decide⟩

end OdorLearning

#print axioms OdorLearning.fixedMapCannotReverse
#print axioms OdorLearning.sharedOrderIffNoReversal
#print axioms OdorLearning.rejectionIffSeparated
#print axioms OdorLearning.robustBenefitIff
#print axioms OdorLearning.rewardACorrect
#print axioms OdorLearning.Synthetic.matchedExposure
#print axioms OdorLearning.Synthetic.coordinates
#print axioms OdorLearning.Synthetic.reversalThreshold
#print axioms OdorLearning.Synthetic.boundaryTie
#print axioms OdorLearning.Synthetic.searchRange
#print axioms OdorLearning.Synthetic.predictedAccuracy
#print axioms OdorLearning.reversalCanHurtBoth
