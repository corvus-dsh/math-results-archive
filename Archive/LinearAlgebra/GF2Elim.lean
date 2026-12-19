import Archive.LinearAlgebra.GF2Matrix
/-!
# GF2Elim: Gaussian elimination over GF(2)

A system is normalized column by column: the first equation with a one in the leading column becomes the pivot,
it is added into every other equation with a one there (E3), and the column is
dropped from every row before recursing.

Every transformation is an equality of *solution sets* (both directions), so the
witness and the count obtained from the normalized system are statements about
the original one.
-/

namespace Archive.LinearAlgebra
open GF2

/-! ## Splitting a system along `++` -/

theorem solves_append (S T : System) (x : Row) : Solves (S ++ T) x ↔ Solves S x ∧ Solves T x := by
  constructor
  · intro h
    exact ⟨fun e he => h e (List.mem_append_left _ he),
      fun e he => h e (List.mem_append_right _ he)⟩
  · rintro ⟨hS, hT⟩ e he
    rcases List.mem_append.mp he with h | h
    · exact hS e h
    · exact hT e h

theorem solves_singleton (e : LinEq) (x : Row) : Solves [e] x ↔ dot e.1 x = e.2 := by
  constructor
  · intro h; exact h e (by simp)
  · intro h g hg
    rcases (by simpa using hg) with rfl
    exact h

theorem solves_pair (e f : LinEq) (x : Row) :
    Solves [e, f] x ↔ dot e.1 x = e.2 ∧ dot f.1 x = f.2 := by
  rw [show [e, f] = [e] ++ [f] by rfl, solves_append, solves_singleton, solves_singleton]

/-! ## Length invariant -/

/-- Every row of the system has exactly `n` coefficients. -/
def AllRowsLen (S : System) (n : Nat) : Prop := ∀ e ∈ S, e.1.length = n

theorem AllRowsLen_nil (n : Nat) : AllRowsLen [] n := by
  intro e he; cases he

theorem AllRowsLen_cons {S : System} {n : Nat} {e : LinEq} (h : AllRowsLen (e :: S) n) :
    e.1.length = n ∧ AllRowsLen S n := by
  constructor
  · exact h e (List.mem_cons_self ..)
  · intro g hg; exact h g (List.mem_cons_of_mem _ hg)

theorem AllRowsLen_append {S T : System} {n : Nat} (hS : AllRowsLen S n)
    (hT : AllRowsLen T n) : AllRowsLen (S ++ T) n := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact hS e h
  · exact hT e h

/-- Truncating the assignment to `n` coordinates is invisible to a row of
length at most `n`. -/
theorem dot_take (r x : Row) {n : Nat} (h : r.length ≤ n) :
    dot r (x.take n) = dot r x := by
  induction r generalizing x n with
  | nil => rfl
  | cons a rs ih =>
      cases x with
      | nil => simp
      | cons b xs =>
          cases n with
          | zero => simp at h
          | succ k =>
              rw [List.take_succ_cons, dot_cons, dot_cons, ih xs (by simpa using h)]

/-- With all rows of length `n`, `Solves` only depends on the first `n`
coordinates of the assignment: truncating to `n` preserves the solution set.
This makes the `x.length = n` side conditions of the main theorems a convention,
not an extra restriction on the meaning of a solution. -/
theorem solves_take {S : System} {n : Nat} (hlen : AllRowsLen S n) (x : Row) :
    Solves S x ↔ Solves S (x.take n) := by
  constructor
  · intro h e he
    rw [dot_take e.1 x (n := n) (by rw [hlen e he]; exact Nat.le_refl n)]
    exact h e he
  · intro h e he
    rw [← dot_take e.1 x (n := n) (by rw [hlen e he]; exact Nat.le_refl n)]
    exact h e he

theorem AllRowsLen_map {S : System} {n : Nat} (f : LinEq → LinEq)
    (h : ∀ e ∈ S, (f e).1.length = e.1.length) (hS : AllRowsLen S n) :
    AllRowsLen (S.map f) n := by
  intro e he
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
  rw [h g hg]
  exact hS g hg

/-- Drop the leading coefficient of every equation. -/
def tails (S : System) : System := S.map (fun e => (e.1.tail, e.2))

theorem AllRowsLen_tails {S : System} {n : Nat} (h : AllRowsLen S (n + 1)) :
    AllRowsLen (tails S) n := by
  intro e he
  obtain ⟨⟨r, b⟩, hg, rfl⟩ := List.mem_map.mp he
  have hr : r.length = n + 1 := h (r, b) hg
  cases r with
  | nil => simp at hr
  | cons a t =>
      simp only [List.tail_cons, List.length_cons, Nat.succ.injEq] at hr ⊢
      exact hr

/-- A row of positive length has a head. -/
theorem row_eq_cons {r : Row} {n : Nat} (h : r.length = n + 1) : ∃ a t, r = a :: t := by
  cases r with
  | nil => simp at h
  | cons a t => exact ⟨a, t, rfl⟩

theorem head?_eq_some_of_length {r : Row} {n : Nat} (h : r.length = n + 1) :
    ∃ a, r.head? = some a := by
  obtain ⟨a, t, rfl⟩ := row_eq_cons h
  exact ⟨a, rfl⟩

/-- No row of `S` starts with a one. -/
def NoHeadOne (S : System) : Prop := ∀ e ∈ S, e.1.head? ≠ some GF2.one

/-! ## Pivot extraction -/

/-- The first equation whose leading coefficient is one, together with the rest. -/
def takePivot : System → Option (LinEq × System)
| [] => none
| e :: rest =>
    if e.1.head? = some GF2.one then some (e, rest)
    else match takePivot rest with
         | none => none
         | some (p, others) => some (p, e :: others)

theorem takePivot_none_head {S : System} (h : takePivot S = none) : NoHeadOne S := by
  induction S with
  | nil => intro e he; cases he
  | cons e rest ih =>
      intro g hg
      rw [takePivot] at h
      split at h
      · exact absurd h (by simp)
      · rename_i hhead
        split at h
        · rename_i hrest
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact hhead
          · exact ih hrest g hg'
        · exact absurd h (by simp)

theorem takePivot_some_head {S : System} {p : LinEq} {others : System}
    (h : takePivot S = some (p, others)) : p.1.head? = some GF2.one := by
  induction S generalizing p others with
  | nil => simp [takePivot] at h
  | cons e rest ih =>
      rw [takePivot] at h
      split at h
      · rename_i hhead
        obtain ⟨rfl, rfl⟩ := h
        exact hhead
      · split at h
        · exact absurd h (by simp)
        · rename_i p' others' hsome
          have hh : p'.1.head? = some GF2.one := ih hsome
          obtain ⟨rfl, rfl⟩ := h
          exact hh

theorem takePivot_some_perm {S : System} {p : LinEq} {others : System}
    (h : takePivot S = some (p, others)) : S.Perm (p :: others) := by
  induction S generalizing p others with
  | nil => simp [takePivot] at h
  | cons e rest ih =>
      rw [takePivot] at h
      split at h
      · obtain ⟨rfl, rfl⟩ := h
        exact List.Perm.refl _
      · split at h
        · exact absurd h (by simp)
        · rename_i p' others' hsome
          have hp : rest.Perm (p' :: others') := ih hsome
          obtain ⟨rfl, rfl⟩ := h
          exact (List.Perm.cons e hp).trans (List.Perm.swap p e others')

/-! ## Column normalization -/

/-- Add the pivot into `g` when `g` starts with a one. -/
def elimAgainst (p : LinEq) (g : LinEq) : LinEq :=
  if g.1.head? = some GF2.one then eqAdd g p else g

theorem elimAgainst_length {p g : LinEq} (hp : p.1.length = g.1.length) :
    (elimAgainst p g).1.length = g.1.length := by
  unfold elimAgainst
  split
  · show (rowAdd g.1 p.1).length = g.1.length
    rw [rowAdd_length hp.symm]
  · rfl

/-- With the pivot equation satisfied, adding it into a singleton system
preserves its solution set. -/
theorem solves_singleton_elimAgainst (p g : LinEq) (x : Row)
    (hp : dot p.1 x = p.2) (hl : g.1.length = p.1.length) (hx : g.1.length = x.length) :
    Solves [g] x ↔ Solves [elimAgainst p g] x := by
  rw [solves_singleton, solves_singleton]
  unfold elimAgainst
  split
  · rename_i hhead
    show dot g.1 x = g.2 ↔ dot (rowAdd g.1 p.1) x = GF2.add g.2 p.2
    rw [dot_rowAdd g.1 p.1 x hl hx, hp]
    constructor
    · intro h
      rw [h]
    · intro h
      exact add_right_cancel (c := p.2) h
  · rfl

/-- Elimination against a pivot preserves the solution set of the remaining
equations, provided the pivot equation holds. -/
theorem solves_map_elimAgainst (p : LinEq) (S : System) (x : Row)
    (hp : dot p.1 x = p.2)
    (hS : ∀ g ∈ S, g.1.length = x.length) (hplen : p.1.length = x.length) :
    Solves S x ↔ Solves (S.map (elimAgainst p)) x := by
  induction S with
  | nil => simp
  | cons g gs ih =>
      have hg : g.1.length = x.length := hS g (by simp)
      have hgs : ∀ e ∈ gs, e.1.length = x.length := fun e he => hS e (by simp [he])
      rw [show g :: gs = [g] ++ gs from rfl, List.map_append]
      rw [solves_append, solves_append, ih hgs]
      rw [show List.map (elimAgainst p) [g] = [elimAgainst p g] from rfl]
      rw [solves_singleton_elimAgainst p g x hp (hg.trans hplen.symm) hg]

/-- Normalizing one column: the pivot equation is kept and added into every
other equation that starts with a one. -/
theorem solves_elimAgainst_main (p : LinEq) (others : System) (x : Row)
    (hlen : ∀ g ∈ p :: others, g.1.length = x.length) :
    Solves (p :: others) x ↔ Solves (p :: others.map (elimAgainst p)) x := by
  have hplen : p.1.length = x.length := hlen p (by simp)
  have hothers : ∀ g ∈ others, g.1.length = x.length := fun e he => hlen e (by simp [he])
  rw [show p :: others = [p] ++ others from rfl,
    show p :: others.map (elimAgainst p) = [p] ++ others.map (elimAgainst p) from rfl,
    solves_append, solves_append]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    exact (solves_map_elimAgainst p others x ((solves_singleton p x).mp h1) hothers hplen).mp h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    exact (solves_map_elimAgainst p others x ((solves_singleton p x).mp h1) hothers hplen).mpr h2

/-! ## Matrix-vector product -/

/-- Matrix-vector product over GF(2): one dot product per row. -/
def matVec (M : Mat) (x : Row) : Row := M.map (fun r => dot r x)

/-- The system carried by a coefficient matrix and a right-hand side. -/
def ofEquations (M : Mat) (b : Row) : System := M.zip b

/-- Solving the equation list is the same as the matrix-vector equation
`matVec M x = b`. -/
theorem solves_zip_iff {M : Mat} {b : Row} {x : Row} (h : M.length = b.length) :
    Solves (M.zip b) x ↔ matVec M x = b := by
  induction M generalizing b with
  | nil =>
      cases b with
      | nil =>
          constructor
          · intro _
            rfl
          · intro _ e he
            cases he
      | cons c cs => simp at h
  | cons r rs ih =>
      cases b with
      | nil => simp at h
      | cons c cs =>
          simp only [List.length_cons, Nat.succ.injEq] at h
          rw [List.zip_cons_cons, show (r, c) :: rs.zip cs = [(r, c)] ++ rs.zip cs from rfl,
            solves_append, solves_singleton,
            show matVec (r :: rs) x = dot r x :: matVec rs x from rfl,
            List.cons.injEq, ih h]

/-! ## Column normalization -/

/-- The head of a row sum is the sum of the heads. -/
theorem head?_rowAdd {r s : Row} {a b : GF2} (hr : r.head? = some a) (hs : s.head? = some b) :
    (rowAdd r s).head? = some (GF2.add a b) := by
  cases r with
  | nil => simp at hr
  | cons x t =>
      cases s with
      | nil => simp at hs
      | cons y u =>
          simp only [List.head?_cons, Option.some.injEq] at hr hs
          subst hr; subst hs
          rfl

/-- After the column step, every non-pivot equation starts with a zero. -/
theorem elimCol_noHeadOne_others {p : LinEq} {others : System}
    (hp : p.1.head? = some GF2.one) : NoHeadOne (others.map (elimAgainst p)) := by
  intro e he
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
  by_cases hhead : g.1.head? = some GF2.one
  · have h1 : elimAgainst p g = eqAdd g p := by simp [elimAgainst, hhead]
    rw [h1]
    show (rowAdd g.1 p.1).head? ≠ some GF2.one
    rw [head?_rowAdd hhead hp]
    exact fun hc => GF2.zero_ne_one (Option.some.inj hc)
  · have h1 : elimAgainst p g = g := by simp [elimAgainst, hhead]
    rw [h1]
    exact hhead

/-- One column step: the pivot found (if any) and the remaining equations with
the pivot already added into every row that shared its leading one. -/
def elimStep (S : System) : Option (LinEq × System) :=
  match takePivot S with
  | none => none
  | some (p, others) => some (p, others.map (elimAgainst p))

/-- One column-normalization step. -/
def elimCol (S : System) : System :=
  match elimStep S with
  | none => S
  | some (p, others) => p :: others

theorem takePivot_eq_none_of_elimStep_none {S : System} (h : elimStep S = none) :
    takePivot S = none := by
  unfold elimStep at h
  split at h
  · assumption
  · exact absurd h (by simp)

theorem elimStep_some_spec {S : System} {p : LinEq} {others : System}
    (h : elimStep S = some (p, others)) :
    p.1.head? = some GF2.one ∧ NoHeadOne others ∧
      ∃ others0, takePivot S = some (p, others0) ∧ others = others0.map (elimAgainst p) := by
  unfold elimStep at h
  split at h
  · exact absurd h (by simp)
  · rename_i p0 others0 hsome
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨takePivot_some_head hsome, elimCol_noHeadOne_others (p := p0) (others := others0)
      (takePivot_some_head hsome), others0, hsome, rfl⟩

/-- The column step preserves the solution set exactly. -/
theorem solves_elimCol (S : System) (x : Row) (hlen : AllRowsLen S x.length) :
    Solves S x ↔ Solves (elimCol S) x := by
  unfold elimCol
  split
  · exact Iff.rfl
  · rename_i p others hstep
    obtain ⟨hp, hno, others0, hsome, hmap⟩ := elimStep_some_spec hstep
    have hperm := takePivot_some_perm hsome
    have hlen' : ∀ g ∈ p :: others0, g.1.length = x.length := by
      intro g hg
      exact hlen g (hperm.mem_iff.mpr hg)
    rw [hmap]
    exact (solves_perm hperm x).trans (solves_elimAgainst_main p others0 x hlen')

end Archive.LinearAlgebra