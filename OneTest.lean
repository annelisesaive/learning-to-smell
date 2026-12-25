import Std

theorem fixedMap {D S : Type} [LE D] [Std.IsLinearOrder D] [LE S]
    (p q : D) (a b : D → S)
    (ha : ∀ x y, x ≤ y → a x ≤ a y)
    (hb : ∀ x y, x ≤ y → b x ≤ b y)
    (wins : ¬ a p ≤ a q) : b q ≤ b p := by
  have order : p ≤ q ∨ q ≤ p := Std.le_total
  exact hb q p (order.resolve_left fun h => wins (ha p q h))
