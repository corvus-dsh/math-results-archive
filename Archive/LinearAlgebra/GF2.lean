/-!
# GF2: the two-element field, proved rather than assumed

`GF2 := Bool` with `add := xor`, `mul := &&`, `neg := id`. Every field axiom is
kernel-checked by case analysis on the two elements.

Nothing external is assumed: there is no Mathlib field instance, and
`zero_ne_one` is a theorem, not an axiom.
-/

namespace Archive.LinearAlgebra
/-- The two-element field's carrier. -/
abbrev GF2 := Bool

namespace GF2

/-- Addition is XOR. -/
def add (a b : GF2) : GF2 := Bool.xor a b

/-- Multiplication is AND. -/
def mul (a b : GF2) : GF2 := a && b

/-- Additive inverse is the identity: characteristic two. -/
def neg (a : GF2) : GF2 := a

/-- Zero. -/
def zero : GF2 := false

/-- One. -/
def one : GF2 := true

theorem add_comm (a b : GF2) : add a b = add b a := by
  cases a <;> cases b <;> rfl

theorem add_assoc (a b c : GF2) : add (add a b) c = add a (add b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem add_zero (a : GF2) : add a zero = a := by
  cases a <;> rfl

theorem zero_add (a : GF2) : add zero a = a := by
  cases a <;> rfl

/-- Every element is its own additive inverse (characteristic two). -/
theorem add_neg (a : GF2) : add a (neg a) = zero := by
  cases a <;> rfl

/-- The left form of the additive-inverse law, obtained by commutativity. -/
theorem add_left_neg (a : GF2) : add (neg a) a = zero := by
  rw [add_comm]
  exact add_neg a

theorem mul_comm (a b : GF2) : mul a b = mul b a := by
  cases a <;> cases b <;> rfl

theorem mul_assoc (a b c : GF2) : mul (mul a b) c = mul a (mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem mul_one (a : GF2) : mul a one = a := by
  cases a <;> rfl

theorem one_mul (a : GF2) : mul one a = a := by
  cases a <;> rfl

theorem mul_zero (a : GF2) : mul a zero = zero := by
  cases a <;> rfl

theorem zero_mul (a : GF2) : mul zero a = zero := by
  cases a <;> rfl

theorem left_distrib (a b c : GF2) : mul a (add b c) = add (mul a b) (mul a c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem right_distrib (a b c : GF2) : mul (add a b) c = add (mul a c) (mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- The two elements are distinct: this is the non-degeneracy of the field. -/
theorem zero_ne_one : zero ≠ one := by
  intro h
  exact Bool.noConfusion h

/-- There are exactly two elements. -/
theorem eq_zero_or_one (a : GF2) : a = zero ∨ a = one := by
  cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Every nonzero element is invertible: over the two-element field the only
nonzero element is `one`, which is its own inverse. This completes the field
axioms with `add_left_neg`. -/
theorem exists_mul_inv {a : GF2} (ha : a ≠ zero) : ∃ b, mul a b = one := by
  rcases eq_zero_or_one a with h | h
  · exact absurd h ha
  · exact ⟨one, by rw [h]; exact mul_one one⟩

end GF2

end Archive.LinearAlgebra