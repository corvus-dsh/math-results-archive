/-!
# Bramble lower-bound certificates for elimination width

A *bramble* is a finite family of pairwise touching connected vertex sets.
Its *order* (the least size of a set hitting every member) is a lower bound on
the width of every elimination order, because a width-`w` elimination order
produces a tree decomposition whose bags have `w + 1` vertices and pairwise
intersecting subtrees share a bag.

The graph notion here is self-contained: `SimpleGraph` is an adjacency relation
with symmetry.  There is no general graph structure to reuse, so this file
defines its own.  There is no Mathlib here, and core Lean has no
`Finset`/`Multiset`, so vertex sets are `List V`.

Contents:

* `Walk`, `WalkConnected`, `Touches`, `Bramble`, with the pairwise
  touching projection `BrambleTouching`;
* `Bramble.castLE` / `FillInPreservesBramble`: adding edges never destroys
  a bramble, and the bramble order only improves;
* `IsHittingSet`, `OrderAtLeast`, and the elimination machinery
  (`ElimStep`, `fillOrder`, `interface`, `width`);
* the interface-clique lemmas (`interface_clique`, `bag_clique`);
* the width lower bound, proved for clique brambles and stated in general.
-/

namespace Archive.Combinatorics
universe u

variable {V : Type u}

/-! ## Simple graphs -/

/-- A simple undirected graph: a symmetric adjacency relation. -/
structure SimpleGraph (V : Type u) where
  /-- Adjacency. -/
  Adj : V → V → Prop
  /-- Adjacency is symmetric. -/
  symm : ∀ {u v : V}, Adj u v → Adj v u

namespace SimpleGraph

/-- Adjacency is symmetric, as an iff. -/
theorem adj_comm (G : SimpleGraph V) (u v : V) : G.Adj u v ↔ G.Adj v u :=
  ⟨G.symm, G.symm⟩

/-- Subgraph relation: every edge of `G` is an edge of `H`.  This is the
relation a fill-in step moves along. -/
def Le (G H : SimpleGraph V) : Prop := ∀ ⦃u v : V⦄, G.Adj u v → H.Adj u v

theorem Le.refl (G : SimpleGraph V) : G.Le G := fun _ _ h => h

theorem Le.trans {G H K : SimpleGraph V} (h₁ : G.Le H) (h₂ : H.Le K) : G.Le K :=
  fun _ _ h => h₂ (h₁ h)

end SimpleGraph

/-! ## Walks and connectivity -/

/-- A walk in `G` from `u` to `v`. -/
inductive Walk {V : Type u} (G : SimpleGraph V) : V → V → Prop where
  /-- The empty walk. -/
  | nil (v : V) : Walk G v v
  /-- One edge followed by a walk. -/
  | cons {u v w : V} : G.Adj u v → Walk G v w → Walk G u w

namespace Walk

variable {V : Type u} {G : SimpleGraph V}

/-- Concatenation of walks. -/
theorem trans {u v w : V} : Walk G u v → Walk G v w → Walk G u w
  | .nil _, h₂ => h₂
  | .cons e h₁, h₂ => .cons e (trans h₁ h₂)

/-- Reversal of a walk. -/
theorem symm {u v : V} : Walk G u v → Walk G v u
  | .nil _ => .nil _
  | .cons e rest => (symm rest).trans (.cons (G.symm e) (.nil _))

/-- Walks only get easier when edges are added. -/
theorem mono {H : SimpleGraph V} (h : G.Le H) {u v : V} : Walk G u v → Walk H u v
  | .nil _ => .nil _
  | .cons e rest => .cons (h e) (mono h rest)

/-- Walks transport along an edge-preserving map of the vertex sets. -/
theorem map {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (f : V → W)
    (hf : ∀ u v, G.Adj u v → H.Adj (f u) (f v)) :
    ∀ {u v : V}, Walk G u v → Walk H (f u) (f v)
  | _, _, .nil _ => .nil _
  | _, _, .cons e rest => .cons (hf _ _ e) (map f hf rest)

end Walk

/-- Every two vertices of `S` are joined by a walk in `G`. -/
def WalkConnected (G : SimpleGraph V) (S : List V) : Prop :=
  ∀ u, u ∈ S → ∀ v, v ∈ S → Walk G u v

/-- A nonempty walk-connected vertex set. -/
def Connected (G : SimpleGraph V) (S : List V) : Prop :=
  S ≠ [] ∧ WalkConnected G S

theorem WalkConnected.mono {G H : SimpleGraph V} (h : G.Le H) {S : List V}
    (hc : WalkConnected G S) : WalkConnected H S :=
  fun u hu v hv => Walk.mono h (hc u hu v hv)

theorem Connected.mono {G H : SimpleGraph V} (h : G.Le H) {S : List V}
    (hc : Connected G S) : Connected H S :=
  ⟨hc.1, WalkConnected.mono h hc.2⟩

/-- Two vertex sets touch: they intersect, or an edge of `G` joins them. -/
def Touches (G : SimpleGraph V) (a b : List V) : Prop :=
  (∃ v, v ∈ a ∧ v ∈ b) ∨ ∃ u, u ∈ a ∧ ∃ v, v ∈ b ∧ G.Adj u v

theorem Touches.symm (G : SimpleGraph V) {a b : List V} (h : Touches G a b) :
    Touches G b a := by
  rcases h with ⟨v, hv, hv'⟩ | ⟨u, hu, v, hv, huv⟩
  · exact Or.inl ⟨v, hv', hv⟩
  · exact Or.inr ⟨v, hv, u, hu, G.symm huv⟩

theorem Touches.mono {G H : SimpleGraph V} (h : G.Le H) {a b : List V}
    (ht : Touches G a b) : Touches H a b := by
  rcases ht with ⟨v, hv, hv'⟩ | ⟨u, hu, v, hv, huv⟩
  · exact Or.inl ⟨v, hv, hv'⟩
  · exact Or.inr ⟨u, hu, v, hv, h huv⟩

theorem Touches.map {V W : Type} (f : V → W) {G : SimpleGraph V} {H : SimpleGraph W}
    (hf : ∀ u v, G.Adj u v → H.Adj (f u) (f v)) {a b : List V}
    (ht : Touches G a b) : Touches H (a.map f) (b.map f) := by
  rcases ht with ⟨v, hv, hv'⟩ | ⟨u, hu, v, hv, huv⟩
  · exact Or.inl ⟨f v, List.mem_map.mpr ⟨v, hv, rfl⟩, List.mem_map.mpr ⟨v, hv', rfl⟩⟩
  · exact Or.inr ⟨f u, List.mem_map.mpr ⟨u, hu, rfl⟩, f v,
      List.mem_map.mpr ⟨v, hv, rfl⟩, hf _ _ huv⟩

/-! ## Brambles -/

/-- A bramble on `G`: a finite family of nonempty walk-connected vertex
sets, pairwise touching. -/
structure Bramble (G : SimpleGraph V) where
  /-- The members of the family. -/
  parts : List (List V)
  /-- Every member is nonempty. -/
  nonempty : ∀ b, b ∈ parts → b ≠ []
  /-- Every member is walk-connected in `G`. -/
  connected : ∀ b, b ∈ parts → WalkConnected G b
  /-- Distinct members touch. -/
  touching : ∀ a, a ∈ parts → ∀ b, b ∈ parts → a ≠ b → Touches G a b

/-- Pairwise touching is part of the bramble structure, exposed as a
projection theorem. -/
theorem BrambleTouching {G : SimpleGraph V} (B : Bramble G) :
    ∀ a, a ∈ B.parts → ∀ b, b ∈ B.parts → a ≠ b → Touches G a b :=
  B.touching

/-- A member of a bramble is a connected vertex set. -/
theorem Bramble.connectedSet {G : SimpleGraph V} (B : Bramble G) {b : List V}
    (hb : b ∈ B.parts) : Connected G b :=
  ⟨B.nonempty b hb, B.connected b hb⟩

/-! ## Adding edges preserves brambles -/

/-- Adding edges keeps a bramble: connectivity and touching are monotone, and
the family of vertex sets does not change. -/
def Bramble.castLE {G H : SimpleGraph V} (h : G.Le H) (B : Bramble G) : Bramble H where
  parts := B.parts
  nonempty := B.nonempty
  connected b hb := WalkConnected.mono h (B.connected b hb)
  touching a ha b hb hne := Touches.mono h (B.touching a ha b hb hne)

/-- Fill-in preserves brambles.  If every edge of `G` is an edge of `H`,
every bramble of `G` is a bramble of `H` with the same members. -/
theorem FillInPreservesBramble {G H : SimpleGraph V} (h : G.Le H) (B : Bramble G) :
    ∃ B' : Bramble H, B'.parts = B.parts :=
  ⟨B.castLE h, rfl⟩

/-- Transport a bramble along an edge-preserving map: every part is mapped and
the bramble axioms are inherited. -/
def Bramble.map {V W : Type} (f : V → W) {G : SimpleGraph V} {H : SimpleGraph W}
    (hf : ∀ u v, G.Adj u v → H.Adj (f u) (f v)) (B : Bramble G) : Bramble H where
  parts := B.parts.map (List.map f)
  nonempty b hb := by
    rw [List.mem_map] at hb
    obtain ⟨b', hb', rfl⟩ := hb
    intro h
    have hlen : b'.length = 0 := by
      have := congrArg List.length h
      simpa using this
    exact B.nonempty b' hb' (List.eq_nil_of_length_eq_zero hlen)
  connected b hb := by
    rw [List.mem_map] at hb
    obtain ⟨b', hb', rfl⟩ := hb
    intro u hu v hv
    rw [List.mem_map] at hu hv
    obtain ⟨u', hu', rfl⟩ := hu
    obtain ⟨v', hv', rfl⟩ := hv
    exact Walk.map f hf (B.connected b' hb' u' hu' v' hv')
  touching a ha b hb hne := by
    rw [List.mem_map] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    have hne' : a' ≠ b' := by
      intro h
      exact hne (by rw [h])
    exact Touches.map f hf (B.touching a' ha' b' hb' hne')

/-! ## Hitting sets and the bramble order -/

/-- A vertex set hitting every member of a bramble. -/
def IsHittingSet {G : SimpleGraph V} (S : List V) (B : Bramble G) : Prop :=
  ∀ b, b ∈ B.parts → ∃ v, v ∈ b ∧ v ∈ S

/-- The bramble order is at least `k`: every hitting set has at least `k`
vertices.  This is the certificate form of the order, which avoids computing a
minimum. -/
def OrderAtLeast {G : SimpleGraph V} (B : Bramble G) (k : Nat) : Prop :=
  ∀ S, IsHittingSet S B → k ≤ S.length

/-- Some hitting set has at most `k` vertices. -/
def HasHittingSetLe {G : SimpleGraph V} (B : Bramble G) (k : Nat) : Prop :=
  ∃ S : List V, IsHittingSet S B ∧ S.length ≤ k

/-- A bramble order lower bound is inherited by a supergraph: the family is
unchanged, so the hitting sets are the same. -/
theorem OrderAtLeast.castLE {G H : SimpleGraph V} (h : G.Le H) {B : Bramble G} {k : Nat}
    (hk : OrderAtLeast B k) : OrderAtLeast (B.castLE h) k :=
  fun S hS => hk S hS

/-- A larger lower bound implies a smaller one. -/
theorem OrderAtLeast.mono {G : SimpleGraph V} {B : Bramble G} {k k' : Nat}
    (h : k ≤ k') (hk : OrderAtLeast B k') : OrderAtLeast B k :=
  fun S hS => Nat.le_trans h (hk S hS)

/-- Filtering a mapped list is no longer than the original list. -/
theorem length_filterMap_le {α : Type u} {β : Type} (f : α → Option β) :
    ∀ l : List α, (l.filterMap f).length ≤ l.length
  | [] => Nat.zero_le _
  | a :: l => by
      rw [List.filterMap_cons]
      cases h : f a with
      | none =>
          have := length_filterMap_le f l
          simp only [List.length_cons]
          omega
      | some b =>
          simp only [List.length_cons]
          have := length_filterMap_le f l
          omega

/-- The bramble order is inherited by an image along an injective edge-preserving
map: a hitting set of the image pulls back to one of the original, and pulling
back never grows the set. -/
theorem OrderAtLeast.map {V W : Type} (f : V → W) {G : SimpleGraph V} {H : SimpleGraph W}
    (hf : ∀ u v, G.Adj u v → H.Adj (f u) (f v)) (hinj : ∀ u v, f u = f v → u = v)
    {B : Bramble G} {k : Nat} (hk : OrderAtLeast B k) :
    OrderAtLeast (B.map f hf) k := by
  classical
  intro S hS
  let S' : List V := S.filterMap
    (fun w => if h : ∃ v, f v = w then some (Classical.choose h) else none)
  have hlen : S'.length ≤ S.length := length_filterMap_le _ S
  have hhit : IsHittingSet S' B := by
    intro b hb
    have hb' : b.map f ∈ (B.map f hf).parts := List.mem_map.mpr ⟨b, hb, rfl⟩
    obtain ⟨w, hw, hwS⟩ := hS _ hb'
    rw [List.mem_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    have hex : ∃ v', f v' = f v := ⟨v, rfl⟩
    refine ⟨Classical.choose hex, ?_, ?_⟩
    · rw [hinj _ _ (Classical.choose_spec hex)]
      exact hv
    · show Classical.choose hex ∈ S.filterMap _
      rw [List.mem_filterMap]
      refine ⟨f v, hwS, ?_⟩
      rw [dif_pos hex]
  have := hk S' hhit
  omega

/-- The certificate `OrderAtLeast B k` is consistent with any concrete hitting
set: a hitting set of size `j` bounds the order by `j`. -/
theorem not_orderAtLeast_of_hittingSet {G : SimpleGraph V} {B : Bramble G} {S : List V}
    {k : Nat} (hS : IsHittingSet S B) (hk : S.length < k) : ¬ OrderAtLeast B k :=
  fun h => absurd (h S hS) (Nat.not_le.mpr hk)

/-! ## Small list lemmas

Core Lean has no `Finset`, and its `List` library is deliberately small, so the
few counting facts the width bound needs are proved here from scratch.
-/

/-- Remove every occurrence of `a`. -/
def removeAll {α : Type u} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | b :: l => if b = a then removeAll a l else b :: removeAll a l

/-- Length never grows under `removeAll`. -/
theorem length_removeAll_le {α : Type u} [DecidableEq α] (a : α) :
    ∀ {l : List α}, (removeAll a l).length ≤ l.length
  | [] => Nat.zero_le _
  | b :: l => by
      change (if b = a then removeAll a l else b :: removeAll a l).length
        ≤ (b :: l).length
      by_cases h : b = a
      · rw [ite_eq_left h]
        exact Nat.le_trans (length_removeAll_le a) (Nat.le_succ _)
      · rw [ite_eq_right h, List.length_cons, List.length_cons]
        exact Nat.succ_le_succ (length_removeAll_le a)

/-- Membership after removing `a`. -/
theorem mem_removeAll {α : Type u} [DecidableEq α] {a z : α} {l : List α} :
    z ∈ removeAll a l ↔ z ∈ l ∧ z ≠ a := by
  induction l with
  | nil => simp [removeAll]
  | cons b l ih =>
      change z ∈ (if b = a then removeAll a l else b :: removeAll a l) ↔ z ∈ b :: l ∧ z ≠ a
      by_cases h : b = a
      · rw [ite_eq_left h, ih, List.mem_cons]
        constructor
        · rintro ⟨hz, hza⟩; exact ⟨Or.inr hz, hza⟩
        · rintro ⟨hz | hz, hza⟩
          · exact absurd hz (h ▸ hza)
          · exact ⟨hz, hza⟩
      · rw [ite_eq_right h, List.mem_cons, ih, List.mem_cons]
        constructor
        · rintro (rfl | ⟨hz, hza⟩)
          · exact ⟨Or.inl rfl, h⟩
          · exact ⟨Or.inr hz, hza⟩
        · rintro ⟨hz | hz, hza⟩
          · exact Or.inl hz
          · exact Or.inr ⟨hz, hza⟩

/-- Removing `a` preserves `Nodup`. -/
theorem nodup_removeAll {α : Type u} [DecidableEq α] (a : α) :
    ∀ {l : List α}, l.Nodup → (removeAll a l).Nodup
  | [], _ => List.nodup_nil
  | b :: l, h => by
      rw [List.nodup_cons] at h
      obtain ⟨hb, hl⟩ := h
      change (if b = a then removeAll a l else b :: removeAll a l).Nodup
      by_cases hba : b = a
      · rw [ite_eq_left hba]
        exact nodup_removeAll a hl
      · rw [ite_eq_right hba, List.nodup_cons]
        exact ⟨fun hz => hb (mem_removeAll.mp hz).1, nodup_removeAll a hl⟩

/-- Removing an element that is present strictly shortens the list. -/
theorem length_removeAll_lt {α : Type u} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∈ l → (removeAll a l).length < l.length
  | [], h => absurd h List.not_mem_nil
  | b :: l, h => by
      change (if b = a then removeAll a l else b :: removeAll a l).length < (b :: l).length
      by_cases hba : b = a
      · rw [ite_eq_left hba]
        have hle := length_removeAll_le a (l := l)
        simp only [List.length_cons]
        omega
      · have h' : a ∈ l := by
          rcases List.mem_cons.mp h with h | h
          · exact absurd h.symm hba
          · exact h
        rw [ite_eq_right hba, List.length_cons, List.length_cons]
        have ih := length_removeAll_lt h'
        omega

/-- A duplicate-free list inside another has no more elements. -/
theorem length_le_of_subset_of_nodup {α : Type u} [DecidableEq α] :
    ∀ {A B : List α}, A.Nodup → B.Nodup → A ⊆ B → A.length ≤ B.length
  | [], _, _, _, _ => Nat.zero_le _
  | a :: A', B, hA, hB, h => by
      rw [List.nodup_cons] at hA
      obtain ⟨haA, hA'⟩ := hA
      have haB : a ∈ B := h List.mem_cons_self
      have hsub : A' ⊆ removeAll a B := by
        rw [List.subset_def] at h ⊢
        intro z hz
        rw [mem_removeAll]
        exact ⟨h (List.mem_cons_of_mem a hz), fun hza => haA (hza ▸ hz)⟩
      have hB' : (removeAll a B).Nodup := nodup_removeAll a hB
      have ih := length_le_of_subset_of_nodup hA' hB' hsub
      have hlt := length_removeAll_lt haB
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih hlt)

/-! ## Elimination and fill-in -/

/-- One elimination step at `x`: the neighbours of `x` among the still
uneliminated vertices `rest` become a clique.  Edges are only added. -/
def ElimStep (G : SimpleGraph V) (x : V) (rest : List V) : SimpleGraph V where
  Adj u w := G.Adj u w ∨ (u ∈ rest ∧ w ∈ rest ∧ G.Adj u x ∧ G.Adj x w)
  symm := by
    rintro u w (h | ⟨hu, hw, hux, hxw⟩)
    · exact Or.inl (G.symm h)
    · exact Or.inr ⟨hw, hu, G.symm hxw, G.symm hux⟩

theorem elimStep_le (G : SimpleGraph V) (x : V) (rest : List V) :
    G.Le (ElimStep G x rest) := fun _ _ h => Or.inl h

theorem elimStep_adj_of_mem {G : SimpleGraph V} {x u w : V} {rest : List V}
    (hu : u ∈ rest) (hw : w ∈ rest) (hux : G.Adj u x) (hxw : G.Adj x w) :
    (ElimStep G x rest).Adj u w :=
  Or.inr ⟨hu, hw, hux, hxw⟩

instance elimStepDecidableRel (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (x : V) (rest : List V) : DecidableRel (ElimStep G x rest).Adj :=
  fun u w => inferInstanceAs (Decidable (G.Adj u w ∨
    (u ∈ rest ∧ w ∈ rest ∧ G.Adj u x ∧ G.Adj x w)))

/-- The graph filled in by eliminating the vertices of `σ` in order. -/
def fillOrder (G : SimpleGraph V) : List V → SimpleGraph V
  | [] => G
  | x :: rest => fillOrder (ElimStep G x rest) rest

theorem fillOrder_le (G : SimpleGraph V) : ∀ σ : List V, G.Le (fillOrder G σ)
  | [] => SimpleGraph.Le.refl G
  | x :: rest => (elimStep_le G x rest).trans (fillOrder_le (ElimStep G x rest) rest)

/-- Fill-in never changes the edges incident with a vertex that is not
eliminated again. -/
theorem fillOrder_adj_of_not_mem (G : SimpleGraph V) :
    ∀ {σ : List V} {x v : V}, x ∉ σ → ((fillOrder G σ).Adj x v ↔ G.Adj x v)
  | [], _, _, _ => Iff.rfl
  | x0 :: rest, x, v, hx => by
      have hx' : x ∉ rest := fun h => hx (List.mem_cons_of_mem x0 h)
      have hstep : (ElimStep G x0 rest).Adj x v ↔ G.Adj x v := by
        constructor
        · rintro (h | ⟨hxr, _, _, _⟩)
          · exact h
          · exact absurd hxr hx'
        · exact Or.inl
      exact (fillOrder_adj_of_not_mem (ElimStep G x0 rest) hx').trans hstep

/-- At the head of the order, fill-in changes no edge incident with the head. -/
theorem fillOrder_adj_head {G : SimpleGraph V} {x v : V} {rest : List V}
    (hx : x ∉ rest) : (fillOrder G (x :: rest)).Adj x v ↔ G.Adj x v :=
  (fillOrder_adj_of_not_mem (ElimStep G x rest) hx).trans (by
    constructor
    · rintro (h | ⟨hxr, _, _, _⟩)
      · exact h
      · exact absurd hxr hx
    · exact Or.inl)

/-- The state reached after eliminating a prefix `p` of the order, while the
not yet eliminated vertices are `tail`. -/
def elimPrefix (G : SimpleGraph V) : List V → List V → SimpleGraph V
  | [], _ => G
  | x :: p, tail => elimPrefix (ElimStep G x (p ++ tail)) p tail

/-- Eliminating a prefix is the same as starting from the state it leaves. -/
theorem fillOrder_eq_elimPrefix (G : SimpleGraph V) :
    ∀ (p tail : List V), fillOrder G (p ++ tail) = fillOrder (elimPrefix G p tail) tail
  | [], _ => rfl
  | _ :: p, tail => fillOrder_eq_elimPrefix (ElimStep G _ (p ++ tail)) p tail

/-! ## Interface and elimination width -/

/-- The still-uneliminated neighbours of `x` at the moment `x` is eliminated. -/
def interface (G : SimpleGraph V) [DecidableRel G.Adj] : List V → V → List V
  | [], _ => []
  | u :: rest, x => if G.Adj x u then u :: interface G rest x else interface G rest x

theorem mem_interface {G : SimpleGraph V} [DecidableRel G.Adj] {rest : List V} {x u : V} :
    u ∈ interface G rest x ↔ u ∈ rest ∧ G.Adj x u := by
  induction rest with
  | nil => simp [interface]
  | cons w rest ih =>
      change u ∈ (if G.Adj x w then w :: interface G rest x else interface G rest x) ↔
        u ∈ w :: rest ∧ G.Adj x u
      by_cases h : G.Adj x w
      · rw [ite_eq_left h]
        constructor
        · intro hu
          rcases List.mem_cons.mp hu with huw | hu
          · rw [huw]
            exact ⟨List.mem_cons_self, h⟩
          · exact ⟨List.mem_cons_of_mem w (ih.mp hu).1, (ih.mp hu).2⟩
        · rintro ⟨hu, hxu⟩
          rcases List.mem_cons.mp hu with huw | hurest
          · rw [huw]
            exact List.mem_cons_self
          · exact List.mem_cons_of_mem w (ih.mpr ⟨hurest, hxu⟩)
      · rw [ite_eq_right h]
        constructor
        · intro hu
          exact ⟨List.mem_cons_of_mem w (ih.mp hu).1, (ih.mp hu).2⟩
        · rintro ⟨hu, hxu⟩
          rcases List.mem_cons.mp hu with huw | hurest
          · rw [huw] at hxu
            exact absurd hxu h
          · exact ih.mpr ⟨hurest, hxu⟩

/-- The interface is duplicate free when the remaining vertices are. -/
theorem nodup_interface {G : SimpleGraph V} [DecidableRel G.Adj] {x : V} :
    ∀ {rest : List V}, rest.Nodup → (interface G rest x).Nodup
  | [], _ => List.nodup_nil
  | w :: rest, h => by
      rw [List.nodup_cons] at h
      obtain ⟨hw, hl⟩ := h
      change (if G.Adj x w then w :: interface G rest x else interface G rest x).Nodup
      by_cases hxw : G.Adj x w
      · rw [ite_eq_left hxw, List.nodup_cons]
        exact ⟨fun hz => hw (mem_interface.mp hz).1, nodup_interface hl⟩
      · rw [ite_eq_right hxw]
        exact nodup_interface hl

/-- `C` is a clique: distinct members are adjacent. -/
def IsClique (G : SimpleGraph V) (C : List V) : Prop :=
  ∀ u, u ∈ C → ∀ v, v ∈ C → u ≠ v → G.Adj u v

/-- Prepending a vertex adjacent to every member of a clique gives a clique. -/
theorem isClique_cons {G : SimpleGraph V} {x : V} {L : List V}
    (hxL : ∀ w, w ∈ L → G.Adj x w) (hL : IsClique G L) : IsClique G (x :: L) := by
  intro u hu w hw huw
  rcases List.mem_cons.mp hu with hux | hu
  · rcases List.mem_cons.mp hw with hwx | hw
    · rw [hux, hwx] at huw ⊢
      exact absurd rfl huw
    · rw [hux]
      exact hxL w hw
  · rcases List.mem_cons.mp hw with hwx | hw
    · rw [hwx]
      exact G.symm (hxL u hu)
    · exact hL u hu w hw huw

/-- The interface of a step is a clique after the step. -/
theorem interface_clique (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    {x : V} {rest : List V} : IsClique (fillOrder G (x :: rest)) (interface G rest x) := by
  intro u hu w hw huw
  obtain ⟨huR, hxu⟩ := mem_interface.mp hu
  obtain ⟨hwR, hxw⟩ := mem_interface.mp hw
  exact fillOrder_le (ElimStep G x rest) rest
    (elimStep_adj_of_mem huR hwR (G.symm hxu) hxw)

/-- The step that eliminates `x` turns `{x} ∪ interface` into a clique. -/
theorem bag_clique (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    {x : V} {rest : List V} (_hx : x ∉ rest) :
    IsClique (fillOrder G (x :: rest)) (x :: interface G rest x) :=
  isClique_cons
    (fun _ hw => fillOrder_le (ElimStep G x rest) rest (Or.inl (mem_interface.mp hw).2))
    (interface_clique G)

/-- Width of an elimination order: the largest interface met. -/
def widthAux (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] : List V → Nat
  | [] => 0
  | x :: rest => max (interface G rest x).length (widthAux (ElimStep G x rest) rest)

/-- Width of an elimination order. -/
def width (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] (σ : List V) : Nat :=
  widthAux G σ

theorem width_cons (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (x : V) (rest : List V) :
    width G (x :: rest) = max (interface G rest x).length (width (ElimStep G x rest) rest) :=
  rfl

theorem interface_length_le_width (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (x : V) (rest : List V) : (interface G rest x).length ≤ width G (x :: rest) :=
  Nat.le_max_left _ _

theorem width_tail_le_width (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (x : V) (rest : List V) : width (ElimStep G x rest) rest ≤ width G (x :: rest) :=
  Nat.le_max_right _ _

/-! ## A clique is a bramble certificate

A clique `C` gives the bramble of its singleton vertex sets.  Every hitting set
must contain all of `C`, so `|C|` is a bramble order certificate; and any
elimination order pays `|C| - 1` at the first eliminated clique vertex.
-/

/-- The bramble of singleton sets of a clique. -/
def singletonBramble (G : SimpleGraph V) (C : List V) (hcli : IsClique G C) : Bramble G where
  parts := C.map (fun v => [v])
  nonempty b hb := by
    change b ∈ C.map (fun v => [v]) at hb
    rw [List.mem_map] at hb
    obtain ⟨v, _, rfl⟩ := hb
    exact List.cons_ne_nil v []
  connected b hb := by
    change b ∈ C.map (fun v => [v]) at hb
    rw [List.mem_map] at hb
    obtain ⟨v, _, rfl⟩ := hb
    intro u hu w hw
    rw [List.mem_singleton] at hu hw
    rw [hu, hw]
    exact Walk.nil v
  touching a ha b hb hne := by
    change a ∈ C.map (fun v => [v]) at ha
    change b ∈ C.map (fun v => [v]) at hb
    rw [List.mem_map] at ha hb
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨w, hw, rfl⟩ := hb
    have huw : u ≠ w := by
      intro h
      exact hne (by rw [h])
    exact Or.inr ⟨u, List.mem_cons_self, w, List.mem_cons_self, hcli u hu w hw huw⟩

/-- The clique itself is a hitting set of its singleton bramble. -/
theorem isHittingSet_singletonBramble (G : SimpleGraph V) (C : List V)
    (hcli : IsClique G C) :
    IsHittingSet C (singletonBramble G C hcli) := by
  intro b hb
  change b ∈ C.map (fun v => [v]) at hb
  rw [List.mem_map] at hb
  obtain ⟨v, hv, rfl⟩ := hb
  exact ⟨v, List.mem_cons_self, hv⟩

/-- Any clique has at most `width + 1` vertices, for any elimination order of
the filled graph. -/
theorem clique_length_le_width_add_one (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] :
    ∀ (σ : List V) {C : List V}, σ.Nodup → C.Nodup →
      (∀ v, v ∈ C → v ∈ σ) → IsClique (fillOrder G σ) C →
      C.length ≤ width G σ + 1
  | [], C, _, _, hCσ, _ => by
      have hnil : C = [] := by
        rw [← List.subset_nil]
        exact hCσ
      rw [hnil]
      exact Nat.zero_le _
  | x :: rest, C, hσ, hC, hCσ, hcli => by
      rw [List.nodup_cons] at hσ
      obtain ⟨hxrest, hσ'⟩ := hσ
      by_cases hx : x ∈ C
      · have hsub : C ⊆ x :: interface G rest x := by
          intro v hv
          by_cases hvx : v = x
          · rw [hvx]
            exact List.mem_cons_self
          · refine List.mem_cons_of_mem x (mem_interface.mpr ⟨?_, ?_⟩)
            · have hmem := hCσ v hv
              rw [List.mem_cons] at hmem
              rcases hmem with h | h
              · exact absurd h hvx
              · exact h
            · rw [← fillOrder_adj_head hxrest]
              exact hcli x hx v hv (fun h => hvx h.symm)
        have hNodup : (x :: interface G rest x).Nodup := by
          rw [List.nodup_cons]
          exact ⟨fun h => hxrest (mem_interface.mp h).1, nodup_interface hσ'⟩
        have hlen := length_le_of_subset_of_nodup hC hNodup hsub
        have hw := interface_length_le_width G x rest
        simp only [List.length_cons] at hlen
        omega
      · have hCσ' : ∀ v, v ∈ C → v ∈ rest := by
          intro v hv
          have hmem := hCσ v hv
          rw [List.mem_cons] at hmem
          rcases hmem with h | h
          · exact absurd (h ▸ hv) hx
          · exact h
        have hcli' : IsClique (fillOrder (ElimStep G x rest) rest) C := hcli
        have hlen := clique_length_le_width_add_one (ElimStep G x rest) rest
          hσ' hC hCσ' hcli'
        have hw := width_tail_le_width G x rest
        omega

/-- For clique brambles: an order certificate of a clique's singleton
bramble bounds the elimination width from below. -/
theorem cliqueBramble_width_lower_bound (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] {σ : List V} (hσ : σ.Nodup) {C : List V} (hC : C.Nodup)
    (hCσ : ∀ v, v ∈ C → v ∈ σ)
    (hcli : IsClique (fillOrder G σ) C)
    {k : Nat} (hk : OrderAtLeast (singletonBramble (fillOrder G σ) C hcli) k) :
    k - 1 ≤ width G σ := by
  have hHit : IsHittingSet C (singletonBramble (fillOrder G σ) C hcli) :=
    isHittingSet_singletonBramble _ _ _
  have hkC : k ≤ C.length := hk C hHit
  have hw : C.length ≤ width G σ + 1 :=
    clique_length_le_width_add_one G σ hσ hC hCσ hcli
  omega

/-! ## The other half: the width is attained by a clique

`clique_length_le_width_add_one` says every clique inside the order has at most
`width + 1` vertices.  Here is the matching lower bound: the filled graph has a
clique with exactly `width + 1` vertices.  Together they give
`clique number of the filled graph = elimination width + 1`. -/

/-- The elimination width is attained: there is a clique of `width + 1`
vertices, entirely inside the order. -/
theorem exists_clique_width_add_one (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] :
    ∀ (σ : List V), σ.Nodup → σ ≠ [] →
      ∃ C : List V, C.Nodup ∧ (∀ v, v ∈ C → v ∈ σ) ∧
        IsClique (fillOrder G σ) C ∧ C.length = width G σ + 1
  | [], _, hne => absurd rfl hne
  | x :: rest, hσ, _ => by
      rw [List.nodup_cons] at hσ
      obtain ⟨hxr, hσ'⟩ := hσ
      by_cases hrest : rest = []
      · subst hrest
        refine ⟨[x], by simp, ?_, ?_, ?_⟩
        · intro v hv
          rw [List.mem_singleton] at hv
          rw [hv]
          exact List.mem_cons_self
        · intro u hu w hw huw
          rw [List.mem_singleton] at hu hw
          exact absurd (hu.trans hw.symm) huw
        · show 1 = width G [x] + 1
          have hw0 : width G [x] = 0 := rfl
          rw [hw0, Nat.zero_add]
      · obtain ⟨C, hCnodup, hCsub, hCcli, hClen⟩ :=
          exists_clique_width_add_one (ElimStep G x rest) rest hσ' hrest
        have hw : width G (x :: rest) =
            max (interface G rest x).length (width (ElimStep G x rest) rest) := rfl
        rcases Nat.le_total (interface G rest x).length
          (width (ElimStep G x rest) rest) with hle | hle
        · refine ⟨C, hCnodup, ?_, ?_, ?_⟩
          · intro v hv
            exact List.mem_cons_of_mem x (hCsub v hv)
          · exact hCcli
          · rw [hw, Nat.max_eq_right hle]
            exact hClen
        · refine ⟨x :: interface G rest x, ?_, ?_, ?_, ?_⟩
          · rw [List.nodup_cons]
            exact ⟨fun hmem => hxr (mem_interface.mp hmem).1, nodup_interface hσ'⟩
          · intro v hv
            rcases List.mem_cons.mp hv with h | h
            · rw [h]
              exact List.mem_cons_self
            · exact List.mem_cons_of_mem x (mem_interface.mp h).1
          · exact bag_clique G hxr
          · rw [hw, Nat.max_eq_left hle, List.length_cons]

/-! ## The general bound

The full bramble--treewidth inequality is stated here; its proof needs the
Helly property of the subtrees of the elimination forest, which this file does
not develop.  The bag facts it rests on are proved above (`bag_clique` and
`clique_length_le_width_add_one`), and the reduction from the hitting-set form
to the width certificate form is proved below.
-/

/-- Hitting-set form: every bramble of the filled graph has a hitting set
of at most `width + 1` vertices. -/
def BrambleHittingSetBound (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (σ : List V) : Prop :=
  ∀ B : Bramble (fillOrder G σ), HasHittingSetLe B (width G σ + 1)

/-- Certificate form: a bramble order certificate `k` gives
`k - 1 ≤ width`. -/
def BrambleWidthLowerBound (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (σ : List V) : Prop :=
  ∀ (B : Bramble (fillOrder G σ)) (k : Nat), OrderAtLeast B k → k - 1 ≤ width G σ

/-- The hitting-set form implies the width certificate form. -/
theorem brambleWidthLowerBound_of_hittingSetBound {G : SimpleGraph V} [DecidableEq V]
    [DecidableRel G.Adj] {σ : List V} (h : BrambleHittingSetBound G σ) :
    BrambleWidthLowerBound G σ := by
  intro B k hk
  obtain ⟨S, hS, hlen⟩ := h B
  have := hk S hS
  omega

-- NOT PROVED: `BrambleHittingSetBound G σ`.  The missing ingredient is the
-- Helly property of subtrees of the elimination forest (pairwise intersecting
-- subtrees share a vertex), which yields one bag of size at most `width + 1`
-- hitting every bramble member.  The forest is the parent chain
-- `parent x = first later neighbour of x`; `bag_clique` proves each bag is a
-- clique, and the clique case is proved above
-- (`cliqueBramble_width_lower_bound`).

end Archive.Combinatorics