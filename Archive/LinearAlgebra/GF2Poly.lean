import Archive.LinearAlgebra.GF2
/-!
# Polynomials over `GF(2)`

An identity that holds in a commutative ring becomes, over `GF(2)`, an identity
of polynomials in one indeterminate `y`.  This file builds the coefficient layer
`GF(2)[y]` needed to state - and prove - such identities.

Representation: a polynomial is its **coefficient function** `Nat → GF2`.
Finite support is not baked into the type; every polynomial that occurs is
finitely supported by construction (finite sums of shifted monomials).

The operations are

* `pAdd` - coefficientwise XOR;
* `pSh` - multiplication by `y`, i.e. a one-step shift;
* `pMul` - convolution, the coefficient of `y^n` being the XOR-sum over
  `k + l = n` of `P k * Q l`.

`pMon r` is `y^r`.  The ring laws are proved from `xorSum` lemmas, so nothing
beyond the two-element field is assumed.
-/

namespace Archive.LinearAlgebra
/-! ## The XOR-sum -/

/-- The XOR-sum of a list of `GF(2)` elements. -/
def xorSum : List GF2 → GF2
  | [] => GF2.zero
  | a :: L => GF2.add a (xorSum L)

@[simp] theorem xorSum_nil : xorSum [] = GF2.zero := rfl

@[simp] theorem xorSum_cons (a : GF2) (L : List GF2) :
    xorSum (a :: L) = GF2.add a (xorSum L) := rfl

/-- The XOR-sum of an appended list splits. -/
theorem xorSum_append (L1 L2 : List GF2) :
    xorSum (L1 ++ L2) = GF2.add (xorSum L1) (xorSum L2) := by
  induction L1 with
  | nil => rw [List.nil_append, xorSum_nil, GF2.zero_add]
  | cons a t ih => rw [List.cons_append, xorSum_cons, xorSum_cons, ih, GF2.add_assoc]

/-- Swapping the first two entries does not change the XOR-sum. -/
theorem xorSum_swap (a b : GF2) (l : List GF2) :
    xorSum (a :: b :: l) = xorSum (b :: a :: l) := by
  rw [xorSum_cons, xorSum_cons, xorSum_cons, xorSum_cons,
    ← GF2.add_assoc, GF2.add_comm a b, GF2.add_assoc]

/-- The XOR-sum only depends on the multiset of entries. -/
theorem xorSum_perm {L1 L2 : List GF2} (h : L1.Perm L2) : xorSum L1 = xorSum L2 := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (GF2.add a) ih
  | swap a b l => exact (xorSum_swap a b l).symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- A zero entry does not change the XOR-sum. -/
theorem xorSum_map_zero {α : Type} (L : List α) :
    xorSum (L.map (fun _ => GF2.zero)) = GF2.zero := by
  induction L with
  | nil => rfl
  | cons a t ih => rw [List.map_cons, xorSum_cons, ih, GF2.add_zero]

/-- The XOR-sum of coefficientwise sums is the sum of the XOR-sums. -/
theorem xorSum_map_add {α : Type} (L : List α) (f g : α → GF2) :
    xorSum (L.map (fun x => GF2.add (f x) (g x)))
      = GF2.add (xorSum (L.map f)) (xorSum (L.map g)) := by
  induction L with
  | nil => rfl
  | cons a t ih =>
      rw [List.map_cons, List.map_cons, List.map_cons, xorSum_cons, xorSum_cons,
        xorSum_cons, ih]
      rw [show GF2.add (GF2.add (f a) (g a)) (GF2.add (xorSum (t.map f)) (xorSum (t.map g)))
            = GF2.add (GF2.add (f a) (xorSum (t.map f)))
                (GF2.add (g a) (xorSum (t.map g))) from by
        cases f a <;> cases g a <;> cases xorSum (t.map f) <;> cases xorSum (t.map g) <;> rfl]

/-- Multiplication distributes over the XOR-sum on the right. -/
theorem xorSum_map_mul_right (L : List GF2) (b : GF2) :
    xorSum (L.map (fun x => GF2.mul x b)) = GF2.mul (xorSum L) b := by
  induction L with
  | nil => rw [List.map_nil, xorSum_nil, GF2.zero_mul]
  | cons a t ih =>
      rw [List.map_cons, xorSum_cons, xorSum_cons, ih]
      exact (GF2.right_distrib a (xorSum t) b).symm

/-- Multiplication distributes over the XOR-sum on the left. -/
theorem xorSum_map_mul_left (L : List GF2) (b : GF2) :
    xorSum (L.map (fun x => GF2.mul b x)) = GF2.mul b (xorSum L) := by
  rw [show (List.map (fun x => GF2.mul b x) L) = (List.map (fun x => GF2.mul x b) L) from by
    apply List.map_congr_left
    intro x _
    exact GF2.mul_comm b x]
  exact (xorSum_map_mul_right L b).trans (GF2.mul_comm (xorSum L) b)

/-! ## Polynomials as coefficient functions -/

/-- A polynomial over `GF(2)`, as its coefficient function. -/
abbrev GPoly : Type := Nat → GF2

/-- The zero polynomial. -/
def pZero : GPoly := fun _ => GF2.zero

/-- Coefficientwise sum (the characteristic-two addition). -/
def pAdd (P Q : GPoly) : GPoly := fun n => GF2.add (P n) (Q n)

/-- Multiplication by the indeterminate: a one-step shift of the coefficients. -/
def pSh (P : GPoly) : GPoly := fun n => match n with
  | 0 => GF2.zero
  | k + 1 => P k

/-- Iterated shift: multiplication by `y^r`. -/
def shIter (r : Nat) (P : GPoly) : GPoly := Nat.rec P (fun _ Q => pSh Q) r

theorem shIter_zero (P : GPoly) : shIter 0 P = P := rfl

theorem shIter_succ (r : Nat) (P : GPoly) : shIter (r + 1) P = pSh (shIter r P) := rfl

/-- The monomial `y^r`. -/
def pMon (r : Nat) : GPoly := fun n => if n = r then GF2.one else GF2.zero

/-- The constant polynomial `1`. -/
def pOne : GPoly := pMon 0

/-- The convolution product. -/
def pMul (P Q : GPoly) : GPoly := fun n =>
  xorSum ((List.range (n + 1)).map (fun k => GF2.mul (P k) (Q (n - k))))

/-! ## Laws -/

theorem pAdd_comm (P Q : GPoly) : pAdd P Q = pAdd Q P := by
  funext n
  exact GF2.add_comm (P n) (Q n)

theorem pAdd_assoc (P Q R : GPoly) : pAdd (pAdd P Q) R = pAdd P (pAdd Q R) := by
  funext n
  exact GF2.add_assoc (P n) (Q n) (R n)

theorem pAdd_zero (P : GPoly) : pAdd P pZero = P := by
  funext n
  exact GF2.add_zero (P n)

theorem pZero_add (P : GPoly) : pAdd pZero P = P := by
  funext n
  exact GF2.zero_add (P n)

theorem pAdd_self (P : GPoly) : pAdd P P = pZero := by
  funext n
  show GF2.add (P n) (P n) = GF2.zero
  exact GF2.add_neg (P n)

/-- `pAdd` is associative, as an `ac_rfl` instance. -/
instance : Std.Associative pAdd := ⟨pAdd_assoc⟩

/-- `pAdd` is commutative, as an `ac_rfl` instance. -/
instance : Std.Commutative pAdd := ⟨pAdd_comm⟩

/-- The shift is additive. -/
theorem pSh_add (P Q : GPoly) : pSh (pAdd P Q) = pAdd (pSh P) (pSh Q) := by
  funext n
  match n with
  | 0 => rfl
  | k + 1 => rfl

/-- Iterated shifts are additive. -/
theorem shIter_add (r : Nat) (P Q : GPoly) :
    shIter r (pAdd P Q) = pAdd (shIter r P) (shIter r Q) := by
  induction r with
  | zero => rw [shIter_zero, shIter_zero, shIter_zero]
  | succ r ih =>
      show shIter (r + 1) (pAdd P Q) = pAdd (shIter (r + 1) P) (shIter (r + 1) Q)
      rw [shIter_succ, shIter_succ, shIter_succ, ih, pSh_add]

/-- The monomial `y^r` has the expected coefficient function. -/
theorem pMon_apply (r n : Nat) : pMon r n = if n = r then GF2.one else GF2.zero := rfl

/-- A shifted monomial is the next monomial. -/
theorem pSh_pMon (r : Nat) : pSh (pMon r) = pMon (r + 1) := by
  funext n
  match n with
  | 0 => rfl
  | k + 1 =>
      show pMon r k = pMon (r + 1) (k + 1)
      rw [pMon_apply, pMon_apply]
      by_cases h : k = r <;> simp [h, Nat.succ.injEq]

/-- Iterated shifts of the constant polynomial are the monomials. -/
theorem shIter_pOne (r : Nat) : shIter r pOne = pMon r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      show shIter (r + 1) pOne = pMon (r + 1)
      rw [shIter_succ, ih, pSh_pMon]

/-- Shifting `r` times absorbs one more shift. -/
theorem shIter_comp (r s : Nat) (P : GPoly) : shIter r (shIter s P) = shIter (r + s) P := by
  induction r with
  | zero => rw [shIter_zero, Nat.zero_add]
  | succ r ih =>
      show shIter (r + 1) (shIter s P) = shIter (r + 1 + s) P
      rw [shIter_succ, ih, Nat.succ_add, shIter_succ]

/-- Two sourced shifts commute. -/
theorem shIter_pSh (r : Nat) (P : GPoly) : shIter r (pSh P) = pSh (shIter r P) := by
  induction r with
  | zero => rw [shIter_zero, shIter_zero]
  | succ r ih =>
      show shIter (r + 1) (pSh P) = pSh (shIter (r + 1) P)
      rw [shIter_succ, ih, shIter_succ]

/-! ## Convolution -/

/-- The XOR-sum only depends on the mapped function on the list. -/
theorem xorSum_map_congr {α : Type} {L : List α} {f g : α → GF2}
    (h : ∀ x ∈ L, f x = g x) : xorSum (L.map f) = xorSum (L.map g) :=
  congrArg xorSum (List.map_congr_left h)

/-- The XOR-sum of a singleton. -/
theorem xorSum_singleton (a : GF2) : xorSum [a] = a := GF2.add_zero a

/-- Reindexing a `range` by the reversal `k ↦ N - 1 - k`. -/
theorem map_range_rev {α : Type} (N : Nat) (f : Nat → α) :
    (List.range N).map (fun k => f (N - 1 - k)) = (List.range N).reverse.map f := by
  rw [List.range_eq_range']
  rw [List.reverse_range']
  rw [List.map_map]
  rw [List.range_eq_range']
  apply List.map_congr_left
  intro k _
  show f (N - 1 - k) = f (0 + N - 1 - k)
  rw [Nat.zero_add]

/-- The convolution is commutative. -/
theorem pMul_comm (P Q : GPoly) : pMul P Q = pMul Q P := by
  funext n
  show xorSum ((List.range (n + 1)).map (fun k => GF2.mul (P k) (Q (n - k))))
      = xorSum ((List.range (n + 1)).map (fun k => GF2.mul (Q k) (P (n - k))))
  have hperm : List.Perm
      ((List.range (n + 1)).reverse.map (fun k => GF2.mul (P k) (Q (n - k))))
      ((List.range (n + 1)).map (fun k => GF2.mul (P k) (Q (n - k)))) :=
    (List.reverse_perm (List.range (n + 1))).map (fun k => GF2.mul (P k) (Q (n - k)))
  rw [← xorSum_perm hperm]
  rw [← map_range_rev (n + 1) (fun k => GF2.mul (P k) (Q (n - k)))]
  apply xorSum_map_congr
  intro k hk
  have hk' : k ≤ n := by
    have := List.mem_range.mp hk
    omega
  rw [show n + 1 - 1 - k = n - k from by omega]
  rw [Nat.sub_sub_self hk', GF2.mul_comm]

/-- Multiplication distributes over addition. -/
theorem pMul_add (P Q R : GPoly) : pMul P (pAdd Q R) = pAdd (pMul P Q) (pMul P R) := by
  funext n
  show xorSum ((List.range (n + 1)).map
        (fun k => GF2.mul (P k) (GF2.add (Q (n - k)) (R (n - k)))))
      = GF2.add (xorSum ((List.range (n + 1)).map (fun k => GF2.mul (P k) (Q (n - k)))))
          (xorSum ((List.range (n + 1)).map (fun k => GF2.mul (P k) (R (n - k)))))
  rw [← xorSum_map_add]
  apply xorSum_map_congr
  intro k _
  exact GF2.left_distrib (P k) (Q (n - k)) (R (n - k))

/-- Multiplication by `y` commutes with the convolution. -/
theorem pSh_pMul (P Q : GPoly) : pSh (pMul P Q) = pMul (pSh P) Q := by
  funext n
  match n with
  | 0 =>
      show GF2.zero = xorSum ((List.range 1).map (fun k => GF2.mul (pSh P k) (Q (0 - k))))
      rw [show (List.range 1) = [0] from rfl]
      rw [List.map_singleton]
      show GF2.zero = GF2.mul (pSh P 0) (Q 0)
      rw [show pSh P 0 = GF2.zero from rfl, GF2.zero_mul]
  | k + 1 =>
      show pMul P Q k
        = xorSum ((List.range (k + 1 + 1)).map (fun j => GF2.mul (pSh P j) (Q (k + 1 - j))))
      rw [show k + 1 + 1 = (k + 1) + 1 from rfl, List.range_succ_eq_map]
      rw [List.map_cons, xorSum_cons]
      rw [show pSh P 0 = GF2.zero from rfl, GF2.zero_mul, GF2.zero_add]
      rw [show (List.map Nat.succ (List.range (k + 1)))
            = (List.range (k + 1)).map (fun j => j + 1) from rfl]
      rw [List.map_map]
      apply xorSum_map_congr
      intro j hj
      show GF2.mul (P j) (Q (k - j)) = GF2.mul (pSh P (j + 1)) (Q (k + 1 - (j + 1)))
      rw [show pSh P (j + 1) = P j from rfl]
      rw [show k + 1 - (j + 1) = k - j from Nat.succ_sub_succ k j]

/-- The triangular exchange: the sum over `k ≤ m < N` is the sum over
`k < N`, `l < N - k` with `m = k + l`. -/
theorem tri_swap (g : Nat → Nat → GF2) :
    ∀ N : Nat,
      xorSum ((List.range N).map (fun m =>
          xorSum ((List.range (m + 1)).map (fun k => g k m))))
        = xorSum ((List.range N).map (fun k =>
            xorSum ((List.range (N - k)).map (fun l => g k (k + l))))) := by
  intro N
  induction N with
  | zero => rfl
  | succ N ih =>
      have hsplit : ∀ F : Nat → GF2,
          xorSum ((List.range (N + 1)).map F) = GF2.add (xorSum ((List.range N).map F)) (F N) := by
        intro F
        rw [List.range_succ, List.map_append, xorSum_append]
        rw [List.map_singleton, xorSum_singleton]
      rw [hsplit (fun m => xorSum ((List.range (m + 1)).map (fun k => g k m)))]
      rw [hsplit (fun k => xorSum ((List.range (N + 1 - k)).map (fun l => g k (k + l))))]
      have hL : xorSum ((List.range (N + 1)).map (fun k => g k N))
          = GF2.add (xorSum ((List.range N).map (fun k => g k N))) (g N N) :=
        hsplit (fun k => g k N)
      have hR : xorSum ((List.range (N + 1 - N)).map (fun l => g N (N + l))) = g N N := by
        rw [show N + 1 - N = 1 from by omega, show (List.range 1) = [0] from rfl]
        rw [List.map_singleton, Nat.add_zero, xorSum_singleton]
      rw [hL, hR]
      have hinner : ∀ k ∈ List.range N,
          xorSum ((List.range (N + 1 - k)).map (fun l => g k (k + l)))
            = GF2.add (xorSum ((List.range (N - k)).map (fun l => g k (k + l)))) (g k N) := by
        intro k hk
        have hk' : k < N := List.mem_range.mp hk
        have h : N + 1 - k = (N - k) + 1 := by omega
        rw [h, List.range_succ, List.map_append, xorSum_append]
        rw [List.map_singleton, xorSum_singleton]
        rw [show k + (N - k) = N from by omega]
      rw [List.map_congr_left hinner]
      rw [xorSum_map_add]
      rw [ih]
      rw [← GF2.add_assoc]

/-- The convolution is associative. -/
theorem pMul_assoc (P Q R : GPoly) : pMul (pMul P Q) R = pMul P (pMul Q R) := by
  funext n
  show xorSum ((List.range (n + 1)).map (fun m => GF2.mul (pMul P Q m) (R (n - m))))
      = xorSum ((List.range (n + 1)).map (fun k => GF2.mul (P k) (pMul Q R (n - k))))
  rw [show (List.range (n + 1)).map (fun m => GF2.mul (pMul P Q m) (R (n - m)))
        = (List.range (n + 1)).map (fun m => xorSum ((List.range (m + 1)).map
            (fun k => GF2.mul (GF2.mul (P k) (Q (m - k))) (R (n - m))))) from by
    apply List.map_congr_left
    intro m _
    show GF2.mul (xorSum ((List.range (m + 1)).map (fun k => GF2.mul (P k) (Q (m - k)))))
          (R (n - m))
        = xorSum ((List.range (m + 1)).map
            (fun k => GF2.mul (GF2.mul (P k) (Q (m - k))) (R (n - m))))
    rw [← xorSum_map_mul_right]
    rw [List.map_map]
    apply xorSum_map_congr
    intro k _
    rfl]
  rw [tri_swap (fun k m => GF2.mul (GF2.mul (P k) (Q (m - k))) (R (n - m))) (n + 1)]
  apply xorSum_map_congr
  intro k hk
  have hk' : k ≤ n := by
    have := List.mem_range.mp hk
    omega
  rw [show n + 1 - k = n - k + 1 from by omega]
  rw [show xorSum ((List.range (n - k + 1)).map
        (fun l => GF2.mul (GF2.mul (P k) (Q ((k + l) - k))) (R (n - (k + l)))))
      = xorSum ((List.range (n - k + 1)).map
        (fun l => GF2.mul (GF2.mul (P k) (Q l)) (R (n - k - l)))) from by
    apply xorSum_map_congr
    intro l _
    rw [show k + l - k = l from by omega]
    rw [show n - (k + l) = n - k - l from by omega]]
  rw [show xorSum ((List.range (n - k + 1)).map
        (fun l => GF2.mul (GF2.mul (P k) (Q l)) (R (n - k - l))))
      = GF2.mul (P k) (xorSum ((List.range (n - k + 1)).map
        (fun l => GF2.mul (Q l) (R (n - k - l))))) from by
    rw [← xorSum_map_mul_left]
    rw [List.map_map]
    apply xorSum_map_congr
    intro l _
    exact GF2.mul_assoc (P k) (Q l) (R (n - k - l))]
  rfl

/-- The constant polynomial is a left unit. -/
theorem pOne_pMul (P : GPoly) : pMul pOne P = P := by
  funext n
  show xorSum ((List.range (n + 1)).map (fun k => GF2.mul (pOne k) (P (n - k)))) = P n
  rw [List.range_succ_eq_map]
  rw [List.map_cons, xorSum_cons]
  rw [show pOne 0 = GF2.one from rfl, GF2.one_mul, Nat.sub_zero]
  have hzero : xorSum ((List.map Nat.succ (List.range n)).map
      (fun k => GF2.mul (pOne k) (P (n - k)))) = GF2.zero := by
    rw [show (List.map Nat.succ (List.range n))
          = (List.range n).map (fun k => k + 1) from rfl, List.map_map]
    rw [show ((fun k => GF2.mul (pOne k) (P (n - k))) ∘ fun k => k + 1)
          = (fun _ => GF2.zero) from by
      funext k
      rfl]
    exact xorSum_map_zero _
  rw [hzero, GF2.add_zero]

/-- The constant polynomial is a right unit. -/
theorem pMul_pOne (P : GPoly) : pMul P pOne = P := by
  rw [pMul_comm, pOne_pMul]

/-- Zero is absorbing. -/
theorem pMul_pZero (P : GPoly) : pMul P pZero = pZero := by
  funext n
  show xorSum ((List.range (n + 1)).map (fun k => GF2.mul (P k) (pZero (n - k)))) = GF2.zero
  rw [show (List.range (n + 1)).map (fun k => GF2.mul (P k) (pZero (n - k)))
        = (List.range (n + 1)).map (fun _ => GF2.zero) from by
    apply List.map_congr_left
    intro k _
    exact GF2.mul_zero (P k)]
  exact xorSum_map_zero _

/-- The shift of the zero polynomial is zero. -/
theorem pSh_pZero : pSh pZero = pZero := by
  funext n
  match n with
  | 0 => rfl
  | k + 1 => rfl

/-- Every shift of the zero polynomial is zero. -/
theorem shIter_pZero (r : Nat) : shIter r pZero = pZero := by
  induction r with
  | zero => rfl
  | succ r ih =>
      show shIter (r + 1) pZero = pZero
      rw [shIter_succ, ih, pSh_pZero]

/-- Multiplication by a monomial is an iterated shift. -/
theorem pMul_pMon (r : Nat) (P : GPoly) : pMul (pMon r) P = shIter r P := by
  induction r with
  | zero => rw [shIter_zero]; exact pOne_pMul P
  | succ r ih =>
      rw [← pSh_pMon, ← pSh_pMul, ih, shIter_succ]

/-- Monomials multiply by adding their exponents. -/
theorem pMul_pMon_pMon (a b : Nat) : pMul (pMon a) (pMon b) = pMon (a + b) := by
  rw [pMul_pMon]
  rw [← shIter_pOne b]
  rw [shIter_comp]
  rw [shIter_pOne]

/-- The indeterminate is the first monomial. -/
theorem pSh_pOne : pSh pOne = pMon 1 := by
  funext n
  match n with
  | 0 => rfl
  | k + 1 =>
      show (if k = 0 then GF2.one else GF2.zero)
        = (if k + 1 = 1 then GF2.one else GF2.zero)
      cases k with
      | zero => rfl
      | succ k =>
          rw [if_neg (by omega)]
          rw [if_neg (by omega)]

/-- Four-term exchange for the addition. -/
theorem pAdd_swap (A B C D : GPoly) :
    pAdd (pAdd A B) (pAdd C D) = pAdd (pAdd A C) (pAdd B D) := by
  funext n
  show GF2.add (GF2.add (A n) (B n)) (GF2.add (C n) (D n))
      = GF2.add (GF2.add (A n) (C n)) (GF2.add (B n) (D n))
  rw [GF2.add_assoc (A n) (B n), GF2.add_assoc (A n) (C n),
    ← GF2.add_assoc (B n) (C n) (D n), GF2.add_comm (B n) (C n),
    GF2.add_assoc (C n) (B n) (D n)]

end Archive.LinearAlgebra