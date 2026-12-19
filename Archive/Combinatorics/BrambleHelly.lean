import Archive.Combinatorics.Bramble
/-!
# The Helly property of the elimination forest, and the bramble hitting-set bound

`Bramble.lean` reduces the general bramble--width inequality to two ingredients:
the bags `x :: interface x` of an elimination order are cliques (`bag_clique`), and
the subtrees of the elimination forest have the Helly property.  This file
supplies the second ingredient and assembles the bound.

Main objects:

* `bagOf G σ x` -- the bag of `x` in the elimination order `σ`;
* `chain G σ x` -- the ancestors of `x` in the elimination forest, from `x` up to the root;
* `Rooted T r` -- `T` is star-shaped from `r`: every `x ∈ T` has the whole chain
  segment from `x` to `r` inside `T`.

The statement `BrambleHittingSetBound G σ` needs `σ` to enumerate *every* vertex:
a vertex that is never eliminated appears in no bag, so a bramble part made only of
such vertices is hit by no bag at all.  See `not_brambleHittingSetBound_incomplete` for a
concrete counterexample to the unconstrained form, and `brambleHittingSetBound_of_rooted` for
the reduction of the constrained form to the rootedness of the bag families.
-/

namespace Archive.Combinatorics
universe u

variable {V : Type u}

/-! ## The interface, as a filter -/

/-- The interface of an appended list is the append of the interfaces. -/
theorem interface_append (G : SimpleGraph V) [DecidableRel G.Adj] (a b : List V) (x : V) :
    interface G (a ++ b) x = interface G a x ++ interface G b x := by
  induction a with
  | nil => rfl
  | cons w ws ih =>
      change (if G.Adj x w then w :: interface G (ws ++ b) x else interface G (ws ++ b) x)
        = (if G.Adj x w then w :: interface G ws x else interface G ws x) ++ interface G b x
      by_cases h : G.Adj x w
      · rw [ite_eq_left h, ite_eq_left h, ih, List.cons_append]
      · rw [ite_eq_right h, ite_eq_right h, ih]

/-- Adding edges only enlarges the interface. -/
theorem interface_mono {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : G.Le H) (rest : List V) (x : V) : interface G rest x ⊆ interface H rest x := by
  intro z hz
  rw [mem_interface] at hz ⊢
  exact ⟨hz.1, h hz.2⟩

/-- Splitting a list at a member. -/
theorem exists_append_of_mem {α : Type u} {a : α} :
    ∀ {l : List α}, a ∈ l → ∃ pre post, l = pre ++ a :: post
  | [], h => absurd h List.not_mem_nil
  | b :: l, h => by
      rw [List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨[], l, rfl⟩
      · obtain ⟨pre, post, rfl⟩ := exists_append_of_mem h
        exact ⟨b :: pre, post, rfl⟩

/-! ## Bags of an elimination order -/

/-- The bag of `y` in the elimination order `σ`: `y` together with the vertices that are
still uneliminated when `y` is eliminated and adjacent to `y`. -/
def bagOf (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] : List V → V → List V
  | [], _ => []
  | x :: rest, y =>
      if y = x then x :: interface G rest x else bagOf (ElimStep G x rest) rest y

theorem bagOf_nil (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] (y : V) :
    bagOf G [] y = [] := rfl

theorem bagOf_head (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (x : V) (rest : List V) : bagOf G (x :: rest) x = x :: interface G rest x := by
  rw [bagOf]
  exact ite_eq_left rfl

theorem bagOf_tail (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    {x y : V} {rest : List V} (hyx : y ≠ x) :
    bagOf G (x :: rest) y = bagOf (ElimStep G x rest) rest y := by
  rw [bagOf]
  exact ite_eq_right hyx

/-- A vertex belongs to its own bag. -/
theorem bagOf_self_mem (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] :
    ∀ {σ : List V} {y : V}, y ∈ σ → y ∈ bagOf G σ y
  | [], y, hy => absurd hy List.not_mem_nil
  | x :: rest, y, hy => by
      rw [List.mem_cons] at hy
      rcases hy with hyx | hy
      · rw [hyx, bagOf_head]
        exact List.mem_cons_self
      · by_cases h : y = x
        · rw [h, bagOf_head]
          exact List.mem_cons_self
        · rw [bagOf_tail G h]
          exact bagOf_self_mem (ElimStep G x rest) hy

/-- Every bag is a clique of the filled graph. -/
theorem bagOf_clique (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] :
    ∀ {σ : List V}, σ.Nodup → ∀ {y : V}, y ∈ σ → IsClique (fillOrder G σ) (bagOf G σ y)
  | [], _, y, hy => absurd hy List.not_mem_nil
  | x :: rest, hσ, y, hy => by
      rw [List.nodup_cons] at hσ
      obtain ⟨hx, hσ'⟩ := hσ
      rw [List.mem_cons] at hy
      rcases hy with hyx | hy
      · rw [hyx, bagOf_head]
        exact bag_clique G hx
      · have hyx : y ≠ x := fun h => hx (h ▸ hy)
        rw [bagOf_tail G hyx]
        exact bagOf_clique (ElimStep G x rest) hσ' hy

/-- Every bag has at most `width + 1` vertices. -/
theorem bagOf_length_le (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] :
    ∀ {σ : List V}, σ.Nodup → ∀ {y : V}, y ∈ σ → (bagOf G σ y).length ≤ width G σ + 1
  | [], _, y, hy => absurd hy List.not_mem_nil
  | x :: rest, hσ, y, hy => by
      rw [List.nodup_cons] at hσ
      obtain ⟨hx, hσ'⟩ := hσ
      rw [List.mem_cons] at hy
      rcases hy with hyx | hy
      · rw [hyx, bagOf_head, List.length_cons]
        have h := interface_length_le_width G x rest
        omega
      · have hne : y ≠ x := fun h => hx (h ▸ hy)
        rw [bagOf_tail G hne]
        have ih := bagOf_length_le (ElimStep G x rest) hσ' hy
        have hw := width_tail_le_width G x rest
        omega

/-- The two ends of an edge of the filled graph share a bag. -/
theorem bagOf_edge (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] :
    ∀ {σ : List V}, σ.Nodup → ∀ {u v : V}, u ∈ σ → v ∈ σ →
      (fillOrder G σ).Adj u v → ∃ y, y ∈ σ ∧ u ∈ bagOf G σ y ∧ v ∈ bagOf G σ y
  | [], _, u, v, hu, _, _ => absurd hu List.not_mem_nil
  | x :: rest, hσ, u, v, hu, hv, hadj => by
      rw [List.nodup_cons] at hσ
      obtain ⟨hx, hσ'⟩ := hσ
      rw [List.mem_cons] at hu hv
      rcases hu with hux | hu
      · rw [hux] at hadj ⊢
        rcases hv with hvx | hv
        · rw [hvx] at hadj ⊢
          exact ⟨x, List.mem_cons_self,
            bagOf_head G x rest ▸ List.mem_cons_self,
            bagOf_head G x rest ▸ List.mem_cons_self⟩
        · refine ⟨x, List.mem_cons_self, ?_, ?_⟩
          · rw [bagOf_head]; exact List.mem_cons_self
          · rw [bagOf_head]
            exact List.mem_cons_of_mem _
              (mem_interface.mpr ⟨hv, (fillOrder_adj_head hx).mp hadj⟩)
      · rcases hv with hvx | hv
        · rw [hvx] at hadj ⊢
          refine ⟨x, List.mem_cons_self, ?_, ?_⟩
          · rw [bagOf_head]
            exact List.mem_cons_of_mem _
              (mem_interface.mpr ⟨hu, (fillOrder_adj_head hx).mp ((fillOrder G (x :: rest)).symm hadj)⟩)
          · rw [bagOf_head]; exact List.mem_cons_self
        · have hadj' : (fillOrder (ElimStep G x rest) rest).Adj u v := hadj
          obtain ⟨y, hy, huy, hvy⟩ := bagOf_edge (ElimStep G x rest) hσ' hu hv hadj'
          have hyx : y ≠ x := fun h => hx (h ▸ hy)
          exact ⟨y, List.mem_cons_of_mem x hy,
            bagOf_tail G hyx ▸ huy, bagOf_tail G hyx ▸ hvy⟩

/-- In the bag of `p`, every later neighbour of the head `p` appears: this is the
"propagation" step that makes bags sit on the ancestor chain. -/
theorem mem_bagOf_of_prefix {K : SimpleGraph V} [DecidableRel K.Adj] [DecidableEq V] :
    ∀ (pre : List V) (p : V) (post : List V) (z : V), p ∉ pre → z ∈ post → K.Adj p z →
      z ∈ bagOf K (pre ++ p :: post) p
  | [], p, post, z, _, hz, hadj => by
      rw [List.nil_append, bagOf_head]
      exact List.mem_cons_of_mem _ (mem_interface.mpr ⟨hz, hadj⟩)
  | q :: pre, p, post, z, hp, hz, hadj => by
      have hpq : p ≠ q := fun h => hp (h ▸ List.mem_cons_self)
      change z ∈ bagOf K (q :: (pre ++ p :: post)) p
      rw [bagOf_tail K hpq]
      exact mem_bagOf_of_prefix pre p post z
        (fun h => hp (List.mem_cons_of_mem q h)) hz
        (elimStep_le K q (pre ++ p :: post) hadj)

/-! ## The elimination forest -/

/-- The ancestors of `y` in the elimination forest of `σ`, listed from `y` up to the root.
The parent of a vertex is the first still-uneliminated neighbour, so the list is the parent
chain. -/
def chain (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] : List V → V → List V
  | [], _ => []
  | x :: rest, y =>
      if y = x then
        x :: (match (interface G rest x).head? with
              | none => []
              | some p => chain (ElimStep G x rest) rest p)
      else chain (ElimStep G x rest) rest y

theorem chain_nil (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] (y : V) :
    chain G [] y = [] := rfl

theorem chain_head_cons (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    {x p : V} {ps rest : List V} (h : interface G rest x = p :: ps) :
    chain G (x :: rest) x = x :: chain (ElimStep G x rest) rest p := by
  have h' : (interface G rest x).head? = some p := by rw [h]; rfl
  rw [chain, h']
  exact ite_eq_left rfl

theorem chain_head_nil (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    {x : V} {rest : List V} (h : interface G rest x = []) :
    chain G (x :: rest) x = [x] := by
  have h' : (interface G rest x).head? = none := by rw [h]; rfl
  rw [chain, h']
  exact ite_eq_left rfl

theorem chain_tail (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    {x y : V} {rest : List V} (hyx : y ≠ x) :
    chain G (x :: rest) y = chain (ElimStep G x rest) rest y := by
  rw [chain]
  exact ite_eq_right hyx

/-- Every vertex of a chain is a vertex of the order. -/
theorem chain_mem_sigma (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] :
    ∀ {σ : List V} {x z : V}, z ∈ chain G σ x → z ∈ σ
  | [], x, z, hz => absurd hz List.not_mem_nil
  | x :: rest, y, z, hz => by
      by_cases hyx : y = x
      · rw [hyx] at hz
        cases hint : interface G rest x with
        | nil =>
            rw [chain_head_nil G hint] at hz
            rw [List.mem_cons] at hz
            rcases hz with rfl | hz
            · exact List.mem_cons_self
            · exact absurd hz List.not_mem_nil
        | cons p ps =>
            rw [chain_head_cons G hint] at hz
            rw [List.mem_cons] at hz
            rcases hz with rfl | hz
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem x (chain_mem_sigma (ElimStep G x rest) hz)
      · rw [chain_tail G hyx] at hz
        exact List.mem_cons_of_mem x (chain_mem_sigma (ElimStep G x rest) hz)

/-- A vertex of the order lies on its own chain. -/
theorem chain_self_mem (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] :
    ∀ {σ : List V} {x : V}, x ∈ σ → x ∈ chain G σ x
  | [], x, hx => absurd hx List.not_mem_nil
  | x :: rest, y, hy => by
      rw [List.mem_cons] at hy
      rcases hy with hyx | hy
      · rw [hyx]
        cases hint : interface G rest x with
        | nil => rw [chain_head_nil G hint]; exact List.mem_cons_self
        | cons p ps => rw [chain_head_cons G hint]; exact List.mem_cons_self
      · by_cases h : y = x
        · rw [h]
          cases hint : interface G rest x with
          | nil => rw [chain_head_nil G hint]; exact List.mem_cons_self
          | cons p ps => rw [chain_head_cons G hint]; exact List.mem_cons_self
        · rw [chain_tail G h]
          exact chain_self_mem (ElimStep G x rest) hy

/-- The head of the chain of `x` is `x`. -/
theorem chain_head_self (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] :
    ∀ {σ : List V} {x : V}, x ∈ σ → (chain G σ x).head? = some x
  | [], x, hx => absurd hx List.not_mem_nil
  | x :: rest, y, hy => by
      rw [List.mem_cons] at hy
      rcases hy with hyx | hy
      · rw [hyx]
        cases hint : interface G rest x with
        | nil => rw [chain_head_nil G hint]; rfl
        | cons p ps => rw [chain_head_cons G hint]; rfl
      · by_cases h : y = x
        · rw [h]
          cases hint : interface G rest x with
          | nil => rw [chain_head_nil G hint]; rfl
          | cons p ps => rw [chain_head_cons G hint]; rfl
        · rw [chain_tail G h]
          exact chain_head_self (ElimStep G x rest) hy

/-- Chains are duplicate free when the order is. -/
theorem chain_nodup (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] :
    ∀ {σ : List V}, σ.Nodup → ∀ {x : V}, (chain G σ x).Nodup
  | [], _, x => List.nodup_nil
  | x :: rest, hσ, y => by
      rw [List.nodup_cons] at hσ
      obtain ⟨hx, hσ'⟩ := hσ
      by_cases hyx : y = x
      · rw [hyx]
        cases hint : interface G rest x with
        | nil =>
            rw [chain_head_nil G hint]
            exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
        | cons p ps =>
            rw [chain_head_cons G hint, List.nodup_cons]
            exact ⟨fun hmem => hx (chain_mem_sigma (ElimStep G x rest) hmem), chain_nodup (ElimStep G x rest) hσ'⟩
      · rw [chain_tail G hyx]
        exact chain_nodup (ElimStep G x rest) hσ'

/-- A chain is a suffix of every chain that contains its last vertex: the ancestors
of `y` are the tail of the ancestors of `x` when `y` is an ancestor of `x`. -/
theorem chain_suffix (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] :
    ∀ {σ : List V}, σ.Nodup → ∀ {x y : V}, y ∈ chain G σ x →
      ∃ l, chain G σ x = l ++ chain G σ y
  | [], _, x, y, hy => absurd hy List.not_mem_nil
  | x :: rest, hσ, a, y, hy => by
      rw [List.nodup_cons] at hσ
      obtain ⟨hx, hσ'⟩ := hσ
      by_cases hax : a = x
      · rw [hax] at hy ⊢
        cases hint : interface G rest x with
        | nil =>
            rw [chain_head_nil G hint] at hy
            rw [List.mem_cons] at hy
            rcases hy with hyx | hy
            · rw [hyx]
              exact ⟨[], by rw [List.nil_append]⟩
            · exact absurd hy List.not_mem_nil
        | cons p ps =>
            rw [chain_head_cons G hint] at hy
            rw [List.mem_cons] at hy
            rcases hy with hyx | hy
            · rw [hyx]
              exact ⟨[], by rw [List.nil_append]⟩
            · obtain ⟨l, hl⟩ := chain_suffix (ElimStep G x rest) hσ' hy
              have hyrest : y ∈ rest := chain_mem_sigma (ElimStep G x rest) hy
              have hyx : y ≠ x := fun h => hx (h ▸ hyrest)
              have hchain : chain G (x :: rest) y = chain (ElimStep G x rest) rest y :=
                chain_tail G hyx
              refine ⟨x :: l, ?_⟩
              rw [chain_head_cons G hint, hchain, hl, List.cons_append]
      · rw [chain_tail G hax] at hy ⊢
        have hyrest : y ∈ rest := chain_mem_sigma (ElimStep G x rest) hy
        have hyx : y ≠ x := fun h => hx (h ▸ hyrest)
        rw [chain_tail G hyx]
        exact chain_suffix (ElimStep G x rest) hσ' hy

/-- Splitting an equality of appends. -/
theorem suffix_cases {α : Type u} :
    ∀ {l l' u v : List α}, l ++ u = l' ++ v → (∃ m, u = m ++ v) ∨ (∃ m, v = m ++ u)
  | [], [], u, v, h => Or.inl ⟨[], h⟩
  | [], _ :: _, u, v, h => Or.inl ⟨_, h⟩
  | _ :: _, [], u, v, h => Or.inr ⟨_, h.symm⟩
  | _ :: l, _ :: l', u, v, h => by
      rw [List.cons_append, List.cons_append] at h
      injection h with _ h
      exact suffix_cases h

/-- Two ancestors of a common vertex are comparable. -/
theorem chain_comparable (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] :
    ∀ {σ : List V}, σ.Nodup → ∀ {x a b : V}, a ∈ chain G σ x → b ∈ chain G σ x →
      a ∈ chain G σ b ∨ b ∈ chain G σ a
  | σ, hσ, x, a, b, ha, hb => by
      obtain ⟨l, hl⟩ := chain_suffix G hσ ha
      obtain ⟨l', hl'⟩ := chain_suffix G hσ hb
      rcases suffix_cases (l := l) (l' := l') (u := chain G σ a) (v := chain G σ b)
        (by rw [← hl, ← hl']) with ⟨m, hm⟩ | ⟨m, hm⟩
      · right
        rw [hm]
        exact List.mem_append.mpr (Or.inr (chain_self_mem G (chain_mem_sigma G hb)))
      · left
        rw [hm]
        exact List.mem_append.mpr (Or.inr (chain_self_mem G (chain_mem_sigma G ha)))

/-- An ancestor's chain is no longer than the chain. -/
theorem chain_length_le_of_mem (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    {σ : List V} (hσ : σ.Nodup) {x y : V} (hy : y ∈ chain G σ x) :
    (chain G σ y).length ≤ (chain G σ x).length := by
  obtain ⟨l, hl⟩ := chain_suffix G hσ hy
  rw [hl, List.length_append]
  omega

/-- A proper ancestor's chain is strictly shorter. -/
theorem chain_length_lt_of_mem (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    {σ : List V} (hσ : σ.Nodup) {x y : V} (hx : x ∈ σ) (hy : y ∈ chain G σ x) (hne : y ≠ x) :
    (chain G σ y).length < (chain G σ x).length := by
  obtain ⟨l, hl⟩ := chain_suffix G hσ hy
  have hxmem : x ∈ chain G σ x := chain_self_mem G hx
  have hxnot : x ∉ chain G σ y := by
    intro hmem
    obtain ⟨m, hm⟩ := chain_suffix G hσ hmem
    have hEq : (l ++ m) ++ chain G σ x = [] ++ chain G σ x := by
      rw [List.nil_append, List.append_assoc, ← hm, ← hl, hl]
    have hlen := congrArg List.length hEq
    rw [List.length_append, List.length_append, List.nil_append] at hlen
    have h0 : l.length + m.length = 0 := by omega
    have hl0 : l = [] := by
      cases l with
      | nil => rfl
      | cons a l' =>
          rw [List.length_cons] at h0
          omega
    have hm0 : m = [] := by
      cases m with
      | nil => rfl
      | cons a m' =>
          rw [hl0, List.length_cons] at h0
          omega
    have heq : chain G σ x = chain G σ y := by
      rw [hl, hm, hl0, hm0, List.nil_append, List.nil_append]
    have h1 : (chain G σ x).head? = some x := chain_head_self G hx
    have h2 : (chain G σ y).head? = some y := chain_head_self G (chain_mem_sigma G hy)
    rw [heq] at h1
    rw [h1] at h2
    injection h2 with hxy
    exact hne hxy.symm
  have hxmem' : x ∈ l ++ chain G σ y := by rw [← hl]; exact hxmem
  have hxmeml : x ∈ l := by
    rcases List.mem_append.mp hxmem' with h | h
    · exact h
    · exact absurd h hxnot
  have hlne : l ≠ [] := fun h => by rw [h] at hxmeml; exact List.not_mem_nil hxmeml
  have hpos : 0 < l.length := List.length_pos_iff.mpr hlne
  rw [hl, List.length_append]
  omega

/-- A member of a prefix is not duplicated in an append that stays duplicate free. -/
theorem not_mem_of_append_nodup {α : Type u} {a : α} :
    ∀ {pre post : List α}, (pre ++ a :: post).Nodup → a ∉ pre
  | [], _, _ => List.not_mem_nil
  | b :: pre, post, h => by
      rw [List.cons_append, List.nodup_cons] at h
      obtain ⟨hb, h'⟩ := h
      have ih := not_mem_of_append_nodup h'
      intro hmem
      rw [List.mem_cons] at hmem
      rcases hmem with hba | hmem
      · have hmem' : b ∈ pre ++ a :: post := by
          rw [hba]
          exact List.mem_append.mpr (Or.inr List.mem_cons_self)
        exact hb hmem'
      · exact ih hmem

/-- If `z` is a later neighbour of `x` and `p` is the first one, then `z` lies in the bag
of `p`. -/
theorem mem_bagOf_of_interface_head (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    {rest : List V} (hrest : rest.Nodup) {x p z : V} {ps : List V}
    (hint : interface G rest x = p :: ps) (hz : z ∈ interface G rest x) (hzp : z ≠ p) :
    z ∈ bagOf (ElimStep G x rest) rest p := by
  obtain ⟨hzrest, hxz⟩ := mem_interface.mp hz
  have hpint : p ∈ interface G rest x := hint ▸ List.mem_cons_self
  obtain ⟨hprest, hxp⟩ := mem_interface.mp hpint
  obtain ⟨pre, post, hsplit⟩ := exists_append_of_mem hprest
  have hpnotpre : p ∉ pre := not_mem_of_append_nodup (hsplit ▸ hrest)
  have hzpost : z ∈ post := by
    have hzrest' : z ∈ pre ++ p :: post := hsplit ▸ hzrest
    rcases List.mem_append.mp hzrest' with hzpre | hzpp
    · exfalso
      have h1 : interface G rest x = interface G pre x ++ interface G (p :: post) x := by
        rw [hsplit, interface_append]
      rw [hint] at h1
      have h2 : interface G (p :: post) x = p :: interface G post x := by
        rw [interface, ite_eq_left hxp]
      rw [h2] at h1
      have hzpre' : z ∈ interface G pre x := mem_interface.mpr ⟨hzpre, hxz⟩
      cases hpre : interface G pre x with
      | nil => rw [hpre] at hzpre'; exact absurd hzpre' List.not_mem_nil
      | cons q qs =>
          rw [hpre, List.cons_append] at h1
          injection h1 with hqp _
          have hqpre : q ∈ interface G pre x := by rw [hpre]; exact List.mem_cons_self
          have hqmem : q ∈ pre := (mem_interface.mp hqpre).1
          rw [← hqp] at hqmem
          exact hpnotpre hqmem
    rw [List.mem_cons] at hzpp
    rcases hzpp with hzp' | hzpost
    · exact absurd hzp' hzp
    · exact hzpost
  have hHpz : (ElimStep G x rest).Adj p z :=
    elimStep_adj_of_mem hprest hzrest (G.symm hxp) hxz
  exact hsplit.symm ▸ mem_bagOf_of_prefix (K := ElimStep G x rest) pre p post z
    hpnotpre hzpost hHpz

/-- Every vertex of a bag lies on the ancestor chain of the bag's owner. -/
theorem mem_chain_of_mem_bag (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] :
    ∀ {σ : List V}, σ.Nodup → ∀ {x z : V}, x ∈ σ → z ∈ bagOf G σ x → z ∈ chain G σ x
  | [], _, x, z, hx, _ => absurd hx List.not_mem_nil
  | y :: rest, hσ, x, z, hx, hz => by
      rw [List.nodup_cons] at hσ
      obtain ⟨hy, hσ'⟩ := hσ
      rw [List.mem_cons] at hx
      rcases hx with hxy | hx
      · rw [hxy] at hz ⊢
        rw [bagOf_head] at hz
        cases hint : interface G rest y with
        | nil =>
            rw [chain_head_nil G hint]
            rw [List.mem_cons] at hz
            rcases hz with hzy | hz
            · rw [hzy]; exact List.mem_cons_self
            · rw [hint] at hz
              exact absurd hz List.not_mem_nil
        | cons p ps =>
            rw [chain_head_cons G hint]
            rw [List.mem_cons] at hz
            rcases hz with hzy | hz
            · rw [hzy]; exact List.mem_cons_self
            · have hp : p ∈ rest := (mem_interface.mp (hint ▸ List.mem_cons_self)).1
              have hbag : z ∈ bagOf (ElimStep G y rest) rest p := by
                by_cases hzp : z = p
                · rw [hzp]; exact bagOf_self_mem (ElimStep G y rest) hp
                · exact mem_bagOf_of_interface_head G hσ' hint hz hzp
              exact List.mem_cons_of_mem y
                (mem_chain_of_mem_bag (ElimStep G y rest) hσ' hp hbag)
      · have hxy : x ≠ y := fun h => hy (h ▸ hx)
        rw [bagOf_tail G hxy] at hz
        rw [chain_tail G hxy]
        exact mem_chain_of_mem_bag (ElimStep G y rest) hσ' hx hz

/-- Along a chain segment, bag membership propagates: if `z` is in the bag of `x` and `y`
is an ancestor of `x` that still sees `z`, then `z` is in the bag of `y`. -/
theorem segment_bag (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] :
    ∀ {σ : List V}, σ.Nodup → ∀ {x y z : V}, z ∈ bagOf G σ x → y ∈ chain G σ x →
      z ∈ chain G σ y → z ∈ bagOf G σ y
  | [], _, x, y, z, hz, _, _ => absurd hz List.not_mem_nil
  | y0 :: rest, hσ, x, y, z, hz, hychain, hzchain => by
      rw [List.nodup_cons] at hσ
      obtain ⟨hy0, hσ'⟩ := hσ
      by_cases hx : x = y0
      · rw [hx] at hz hychain
        rw [bagOf_head] at hz
        cases hint : interface G rest y0 with
        | nil =>
            rw [chain_head_nil G hint] at hychain
            rw [List.mem_cons] at hychain
            rcases hychain with hyx | hy
            · rw [hyx, bagOf_head]; exact hz
            · exact absurd hy List.not_mem_nil
        | cons p ps =>
            rw [chain_head_cons G hint] at hychain
            rw [List.mem_cons] at hychain
            rcases hychain with hyx | hy
            · rw [hyx, bagOf_head]; exact hz
            · have hp : p ∈ rest := (mem_interface.mp (hint ▸ List.mem_cons_self)).1
              have hyrest : y ∈ rest := chain_mem_sigma (ElimStep G y0 rest) hy
              have hpy : y ≠ y0 := fun h => hy0 (h ▸ hyrest)
              have hzy : z ∈ chain (ElimStep G y0 rest) rest y := by
                rw [chain_tail G hpy] at hzchain
                exact hzchain
              rw [List.mem_cons] at hz
              rcases hz with hzy0 | hz
              · have hzrest := chain_mem_sigma (ElimStep G y0 rest) hzy
                rw [hzy0] at hzrest
                exact absurd hzrest hy0
              · have hbag : z ∈ bagOf (ElimStep G y0 rest) rest p := by
                  by_cases hzp : z = p
                  · rw [hzp]; exact bagOf_self_mem (ElimStep G y0 rest) hp
                  · exact mem_bagOf_of_interface_head G hσ' hint hz hzp
                have hres := segment_bag (ElimStep G y0 rest) hσ' hbag hy hzy
                rwa [bagOf_tail G hpy]
      · have hxy0 : x ≠ y0 := hx
        rw [bagOf_tail G hxy0] at hz
        have hychain' : y ∈ chain (ElimStep G y0 rest) rest x := by
          rw [chain_tail G hxy0] at hychain
          exact hychain
        have hyrest : y ∈ rest := chain_mem_sigma (ElimStep G y0 rest) hychain'
        have hzy0 : y ≠ y0 := fun h => hy0 (h ▸ hyrest)
        have hzchain' : z ∈ chain (ElimStep G y0 rest) rest y := by
          rw [chain_tail G hzy0] at hzchain
          exact hzchain
        have hres := segment_bag (ElimStep G y0 rest) hσ' hz hychain' hzchain'
        rwa [bagOf_tail G hzy0]

/-! ## Rooted subtrees and the Helly property -/

/-- `T` is a subtree of the elimination forest rooted at `r`: `r ∈ T`, every element of `T`
lies below `r`, and the segment from an element of `T` up to `r` stays inside `T`. -/
def Rooted (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] (σ : List V)
    (T : List V) (r : V) : Prop :=
  r ∈ T ∧ (∀ x, x ∈ T → x ∈ σ) ∧
    ∀ x, x ∈ T → r ∈ chain G σ x ∧
      ∀ y, y ∈ chain G σ x → r ∈ chain G σ y → y ∈ T

/-- The bags containing a fixed vertex form a rooted subtree. -/
theorem rooted_bagOf (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    {σ : List V} (hσ : σ.Nodup) {z : V} (hz : z ∈ σ) :
    Rooted G σ (σ.filter (fun x => decide (z ∈ bagOf G σ x))) z := by
  have hmem : ∀ {x : V}, x ∈ σ.filter (fun x => decide (z ∈ bagOf G σ x)) → z ∈ bagOf G σ x := by
    intro x hx
    rw [List.mem_filter] at hx
    exact of_decide_eq_true hx.2
  refine ⟨?_, ?_, ?_⟩
  · rw [List.mem_filter]
    exact ⟨hz, decide_eq_true (bagOf_self_mem G hz)⟩
  · intro x hx
    exact (List.mem_filter.mp hx).1
  · intro x hx
    have hxb : z ∈ bagOf G σ x := hmem hx
    have hxσ : x ∈ σ := (List.mem_filter.mp hx).1
    refine ⟨mem_chain_of_mem_bag G hσ hxσ hxb, ?_⟩
    intro y hy hyz
    rw [List.mem_filter]
    exact ⟨chain_mem_sigma G hy,
      decide_eq_true (segment_bag G hσ hxb hy hyz)⟩

/-- Chain membership is transitive. -/
theorem chain_mem_trans (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    {σ : List V} (hσ : σ.Nodup) {x y z : V} (hy : y ∈ chain G σ x) (hz : z ∈ chain G σ y) :
    z ∈ chain G σ x := by
  obtain ⟨l, hl⟩ := chain_suffix G hσ hy
  rw [hl]
  exact List.mem_append.mpr (Or.inr hz)

/-- The union of two intersecting rooted subtrees is rooted at the shallower root. -/
theorem rooted_union (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    {σ : List V} (hσ : σ.Nodup) {T T' : List V} {r r' : V}
    (hT : Rooted G σ T r) (hT' : Rooted G σ T' r')
    (hint : ∃ v, v ∈ T ∧ v ∈ T')
    (hle : (chain G σ r').length ≤ (chain G σ r).length) :
    Rooted G σ (T ++ T') r' := by
  obtain ⟨v, hvT, hvT'⟩ := hint
  have hrv : r ∈ chain G σ v := (hT.2.2 v hvT).1
  have hr'v : r' ∈ chain G σ v := (hT'.2.2 v hvT').1
  have hcmp : r ∈ chain G σ r' ∨ r' ∈ chain G σ r := chain_comparable G hσ hrv hr'v
  have hrr' : r' ∈ chain G σ r := by
    rcases hcmp with h | h
    · by_cases hEq : r = r'
      · rw [hEq]; exact chain_self_mem G (hT'.2.1 r' hT'.1)
      · have hlt := chain_length_lt_of_mem G hσ (hT'.2.1 r' hT'.1) h hEq
        omega
    · exact h
  refine ⟨List.mem_append.mpr (Or.inr hT'.1), ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hT.2.1 x hx
    · exact hT'.2.1 x hx
  · intro x hx
    have hr'x : r' ∈ chain G σ x := by
      rcases List.mem_append.mp hx with hx | hx
      · exact chain_mem_trans G hσ (hT.2.2 x hx).1 hrr'
      · exact (hT'.2.2 x hx).1
    refine ⟨hr'x, ?_⟩
    intro y hy hyr'
    rcases List.mem_append.mp hx with hx | hx
    · have hrx : r ∈ chain G σ x := (hT.2.2 x hx).1
      rcases chain_comparable G hσ hy hrx with hyr | hry
      · exact List.mem_append.mpr (Or.inr ((hT'.2.2 v hvT').2 y
          (chain_mem_trans G hσ hrv hyr) hyr'))
      · exact List.mem_append.mpr (Or.inl ((hT.2.2 x hx).2 y hy hry))
    · exact List.mem_append.mpr (Or.inr ((hT'.2.2 x hx).2 y hy hyr'))

/-- The element of a list whose chain is longest (farthest from the root). -/
def maxChain (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] (σ : List V) :
    List V → Option V
  | [] => none
  | a :: l =>
      match maxChain G σ l with
      | none => some a
      | some b => if (chain G σ a).length ≤ (chain G σ b).length then some b else some a

theorem maxChain_eq_none (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    {σ : List V} : ∀ {l : List V}, maxChain G σ l = none → l = []
  | [], _ => rfl
  | a :: l, h => by
      rw [maxChain] at h
      cases hl : maxChain G σ l with
      | none => rw [hl] at h; cases h
      | some c =>
          rw [hl] at h
          change (if (chain G σ a).length ≤ (chain G σ c).length then some c else some a)
            = none at h
          by_cases hle : (chain G σ a).length ≤ (chain G σ c).length
          · rw [ite_eq_left hle] at h; cases h
          · rw [ite_eq_right hle] at h; cases h

theorem maxChain_mem (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    {σ : List V} : ∀ {l : List V} {b : V}, maxChain G σ l = some b → b ∈ l
  | [], b, h => by rw [maxChain] at h; exact absurd h (by simp)
  | a :: l, b, h => by
      rw [maxChain] at h
      cases hl : maxChain G σ l with
      | none =>
          rw [hl] at h
          injection h with h1
          rw [← h1]
          exact List.mem_cons_self
      | some c =>
          rw [hl] at h
          change (if (chain G σ a).length ≤ (chain G σ c).length then some c else some a)
            = some b at h
          by_cases hle : (chain G σ a).length ≤ (chain G σ c).length
          · rw [ite_eq_left hle] at h
            injection h with h1
            rw [← h1]
            exact List.mem_cons_of_mem _ (maxChain_mem G hl)
          · rw [ite_eq_right hle] at h
            injection h with h1
            rw [← h1]
            exact List.mem_cons_self

theorem maxChain_ge (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    {σ : List V} : ∀ {l : List V} {b : V}, maxChain G σ l = some b →
      ∀ a, a ∈ l → (chain G σ a).length ≤ (chain G σ b).length
  | [], b, h, _, _ => by rw [maxChain] at h; exact absurd h (by simp)
  | a :: l, b, h, c, hc => by
      rw [maxChain] at h
      cases hl : maxChain G σ l with
      | none =>
          rw [hl] at h
          have hba : b = a := by injection h with h1; exact h1.symm
          rw [hba]
          rw [List.mem_cons] at hc
          rcases hc with rfl | hc
          · exact Nat.le_refl _
          · rw [maxChain_eq_none G hl] at hc
            exact absurd hc List.not_mem_nil
      | some c' =>
          rw [hl] at h
          change (if (chain G σ a).length ≤ (chain G σ c').length then some c' else some a)
            = some b at h
          by_cases hle : (chain G σ a).length ≤ (chain G σ c').length
          · rw [ite_eq_left hle] at h
            injection h with h1
            rw [← h1]
            rw [List.mem_cons] at hc
            rcases hc with hca | hc
            · rw [hca]
              exact hle
            · exact maxChain_ge G hl c hc
          · rw [ite_eq_right hle] at h
            injection h with h1
            rw [← h1]
            rw [List.mem_cons] at hc
            rcases hc with hca | hc
            · rw [hca]
              exact Nat.le_refl _
            · have := maxChain_ge G hl c hc
              omega

/-- The Helly step: if a rooted subtree `T` of root `r` meets every member of a family of
rooted subtrees whose roots are no deeper than `r`, then `r` is a common vertex. -/
theorem rooted_helly_aux (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    {σ : List V} (hσ : σ.Nodup) {L : List (List V × V)} {T : List V} {r : V}
    (hT : Rooted G σ T r) (hL : ∀ P, P ∈ L → Rooted G σ P.1 P.2)
    (hle : ∀ P, P ∈ L → (chain G σ P.2).length ≤ (chain G σ r).length)
    (hint : ∀ P, P ∈ L → ∃ v, v ∈ P.1 ∧ v ∈ T) :
    ∀ P, P ∈ L → r ∈ P.1 := by
  intro P hP
  obtain ⟨v, hv1, hv2⟩ := hint P hP
  have hP' : Rooted G σ P.1 P.2 := hL P hP
  have hrv : r ∈ chain G σ v := (hT.2.2 v hv2).1
  have hr'v : P.2 ∈ chain G σ v := (hP'.2.2 v hv1).1
  have hcmp : r ∈ chain G σ P.2 ∨ P.2 ∈ chain G σ r := chain_comparable G hσ hrv hr'v
  have hrr' : P.2 ∈ chain G σ r := by
    rcases hcmp with h | h
    · by_cases hEq : r = P.2
      · rw [hEq]; exact chain_self_mem G (hP'.2.1 P.2 hP'.1)
      · have hlt := chain_length_lt_of_mem G hσ (hP'.2.1 P.2 hP'.1) h hEq
        have hle' := hle P hP
        omega
    · exact h
  exact (hP'.2.2 v hv1).2 r hrv hrr'

/-- Helly for rooted subtrees: a pairwise intersecting family has a common vertex. -/
theorem rooted_helly (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    {σ : List V} (hσ : σ.Nodup) {L : List (List V × V)}
    (hL : ∀ P, P ∈ L → Rooted G σ P.1 P.2) (hne : L ≠ [])
    (hint : ∀ P, P ∈ L → ∀ Q, Q ∈ L → ∃ v, v ∈ P.1 ∧ v ∈ Q.1) :
    ∃ r, ∀ P, P ∈ L → r ∈ P.1 := by
  have hrootsne : L.map (fun P => P.2) ≠ [] := by
    cases L with
    | nil => exact absurd rfl hne
    | cons P L' => exact List.cons_ne_nil _ _
  have hex : ∃ r, maxChain G σ (L.map (fun P => P.2)) = some r := by
    cases h : maxChain G σ (L.map (fun P => P.2)) with
    | none => exact absurd (maxChain_eq_none G h) hrootsne
    | some r => exact ⟨r, rfl⟩
  obtain ⟨r, hr⟩ := hex
  have hr_mem : r ∈ L.map (fun P => P.2) := maxChain_mem G hr
  rw [List.mem_map] at hr_mem
  obtain ⟨P, hP, hPr⟩ := hr_mem
  refine ⟨r, rooted_helly_aux G hσ (T := P.1) (r := r) ?_ hL ?_
    (fun Q hQ => hint Q hQ P hP)⟩
  · rw [← hPr]
    exact hL P hP
  · intro Q hQ
    exact maxChain_ge G hr Q.2 (List.mem_map.mpr ⟨Q, hQ, rfl⟩)

/-! ## The order must list every vertex

`BrambleHittingSetBound G σ` quantifies over *all* brambles of `fillOrder G σ`, but a
vertex outside `σ` is eliminated by nobody and hence lies in no bag: a bramble part made
of such vertices is hit by no bag at all.  So the bound is false unless `σ` enumerates
`V`, and the correct statement carries that hypothesis.
-/

/-- The graph on `Bool` with the single edge `true - false`. -/
def boolEdge : SimpleGraph Bool where
  Adj a b := a ≠ b
  symm := fun h => h.symm

instance boolEdgeDecidableRel : DecidableRel boolEdge.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b))

/-- The bramble of the one-vertex order `[true]` with the two singleton parts `[true]`
and `[false]`, which touch through the edge `true - false`. -/
def boolBramble : Bramble boolEdge where
  parts := [[true], [false]]
  nonempty b hb := by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact List.cons_ne_nil _ _
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact List.cons_ne_nil _ _
      · exact absurd hb List.not_mem_nil
  connected b hb u hu w hw := by
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [List.mem_singleton] at hu hw
      rw [hu, hw]
      exact Walk.nil _
    · rcases List.mem_cons.mp hb with rfl | hb
      · rw [List.mem_singleton] at hu hw
        rw [hu, hw]
        exact Walk.nil _
      · exact absurd hb List.not_mem_nil
  touching a ha b hb hne := by
    rcases List.mem_cons.mp ha with rfl | ha
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hne
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact Or.inr ⟨true, List.mem_cons_self, false, List.mem_cons_self, by decide⟩
        · exact absurd hb List.not_mem_nil
    · rcases List.mem_cons.mp ha with rfl | ha
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact Or.inr ⟨false, List.mem_cons_self, true, List.mem_cons_self, by decide⟩
        · rcases List.mem_cons.mp hb with rfl | hb
          · exact absurd rfl hne
          · exact absurd hb List.not_mem_nil
      · exact absurd ha List.not_mem_nil

/-- A list containing two distinct elements has length at least two. -/
theorem two_le_length_of_mem {α : Type u} {a b : α} (hab : a ≠ b) :
    ∀ {l : List α}, a ∈ l → b ∈ l → 2 ≤ l.length
  | [], ha, _ => absurd ha List.not_mem_nil
  | c :: l, ha, hb => by
      rw [List.mem_cons] at ha hb
      rcases ha with hca | ha
      · rw [← hca] at hb
        rcases hb with hcb | hb
        · exact absurd hcb.symm hab
        · have hpos : 0 < l.length := List.length_pos_iff.mpr (fun h => List.not_mem_nil (h ▸ hb))
          rw [List.length_cons]
          omega
      · rcases hb with hcb | hb
        · have hpos : 0 < l.length := List.length_pos_iff.mpr (fun h => List.not_mem_nil (h ▸ ha))
          rw [List.length_cons]
          omega
        · have := two_le_length_of_mem hab ha hb
          rw [List.length_cons]
          omega

/-- The unconstrained statement is false: `[true]` is a one-vertex elimination order of
the edge graph, whose width is `0`, but `boolBramble` needs two vertices to be hit. -/
theorem not_brambleHittingSetBound_incomplete :
    ¬ BrambleHittingSetBound boolEdge [true] := by
  intro h
  have hle : boolEdge.Le (fillOrder boolEdge [true]) := fillOrder_le boolEdge [true]
  obtain ⟨S, hS, hlen⟩ := h (boolBramble.castLE hle)
  have hw : width boolEdge [true] = 0 := rfl
  rw [hw] at hlen
  have ht : true ∈ S := by
    obtain ⟨v, hv, hvS⟩ := hS [true] (List.mem_cons_self)
    rw [List.mem_singleton] at hv
    rwa [hv] at hvS
  have hf : false ∈ S := by
    obtain ⟨v, hv, hvS⟩ := hS [false] (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [List.mem_singleton] at hv
    rwa [hv] at hvS
  have h2 : 2 ≤ S.length := two_le_length_of_mem (by decide) ht hf
  omega

/-! ## Assembling the bound

`bagsMeeting G σ b` is the set of bags of `σ` that meet the vertex set `b`.  For a
bramble the families of two parts intersect (`bagsMeeting_touches`, which is where the
edge-coverage lemma `bagOf_edge` is used), and `rooted_helly` then produces one bag
meeting every part as soon as each family is a rooted subtree
(`exists_bag_hitting_of_rooted`).

What is *not* proved here is that last rootedness for a general bramble: `Bramble`'s
`Connected` only asks for a walk between two vertices of a part, and that walk may leave
the part, so the bags meeting it need not be connected in the elimination forest.  For a
part that is connected inside itself, `Rooted` is exactly the subtree property,
`rooted_bagOf` proves it for a single vertex and `rooted_union` combines it along a walk.
-/

/-- `l.any p = true` iff some member satisfies `p`. -/
theorem any_eq_true {α : Type u} {p : α → Bool} :
    ∀ {l : List α}, l.any p = true ↔ ∃ a, a ∈ l ∧ p a = true
  | [] => by
      constructor
      · intro h0; exact Bool.noConfusion h0
      · rintro ⟨a, ha, _⟩; exact absurd ha List.not_mem_nil
  | a :: l => by
      rw [List.any_cons]
      cases h0 : p a with
      | false =>
          rw [Bool.false_or]
          constructor
          · intro h1
            obtain ⟨c, hc, hc'⟩ := any_eq_true.mp h1
            exact ⟨c, List.mem_cons_of_mem a hc, hc'⟩
          · intro h1
            obtain ⟨c, hc, hc'⟩ := h1
            rw [List.mem_cons] at hc
            rcases hc with hca | hc
            · rw [hca] at hc'
              rw [h0] at hc'
              exact Bool.noConfusion hc'
            · exact any_eq_true.mpr ⟨c, hc, hc'⟩
      | true =>
          rw [Bool.true_or]
          exact ⟨fun _ => ⟨a, List.mem_cons_self, h0⟩, fun _ => rfl⟩

/-- The bags of `σ` that meet the vertex set `b`. -/
def bagsMeeting (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (σ b : List V) : List V :=
  σ.filter (fun x => b.any (fun z => decide (z ∈ bagOf G σ x)))

theorem mem_bagsMeeting {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    {σ b : List V} {x : V} :
    x ∈ bagsMeeting G σ b ↔ x ∈ σ ∧ ∃ z, z ∈ b ∧ z ∈ bagOf G σ x := by
  rw [bagsMeeting, List.mem_filter]
  constructor
  · rintro ⟨hx, hany⟩
    obtain ⟨z, hz, hzb⟩ := any_eq_true.mp hany
    exact ⟨hx, z, hz, of_decide_eq_true hzb⟩
  · rintro ⟨hx, z, hz, hzb⟩
    exact ⟨hx, any_eq_true.mpr ⟨z, hz, decide_eq_true hzb⟩⟩

theorem bagsMeeting_subset {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    {σ b : List V} : bagsMeeting G σ b ⊆ σ := fun _ hx => (mem_bagsMeeting.mp hx).1

theorem bagsMeeting_ne_nil {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    {σ b : List V} (hσV : ∀ v : V, v ∈ σ) (hb : b ≠ []) : bagsMeeting G σ b ≠ [] := by
  obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil b hb
  intro hnil
  have hmem : z ∈ bagsMeeting G σ b :=
    mem_bagsMeeting.mpr ⟨hσV z, z, hz, bagOf_self_mem G (hσV z)⟩
  rw [hnil] at hmem
  exact List.not_mem_nil hmem

/-- Parts of a bramble that touch have intersecting bag families. -/
theorem bagsMeeting_touches (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    {σ : List V} (hσ : σ.Nodup) (hσV : ∀ v : V, v ∈ σ)
    {B : Bramble (fillOrder G σ)} {b b' : List V}
    (hb : b ∈ B.parts) (hb' : b' ∈ B.parts) (hne : b ≠ b') :
    ∃ x, x ∈ bagsMeeting G σ b ∧ x ∈ bagsMeeting G σ b' := by
  have ht := B.touching b hb b' hb' hne
  rcases ht with ⟨v, hv, hv'⟩ | ⟨u, hu, v, hv, huv⟩
  · exact ⟨v, mem_bagsMeeting.mpr ⟨hσV v, v, hv, bagOf_self_mem G (hσV v)⟩,
      mem_bagsMeeting.mpr ⟨hσV v, v, hv', bagOf_self_mem G (hσV v)⟩⟩
  · obtain ⟨y, hy, huy, hvy⟩ := bagOf_edge G hσ (hσV u) (hσV v) huv
    exact ⟨y, mem_bagsMeeting.mpr ⟨hy, u, hu, huy⟩,
      mem_bagsMeeting.mpr ⟨hy, v, hv, hvy⟩⟩

/-- The last step, proved: if the bags meeting every part form a rooted subtree, one bag
hits every part of the bramble. -/
theorem exists_bag_hitting_of_rooted (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    {σ : List V} (hσ : σ.Nodup) (hσV : ∀ v : V, v ∈ σ) {B : Bramble (fillOrder G σ)}
    {root : List V → V} (hroot : ∀ b, b ∈ B.parts → Rooted G σ (bagsMeeting G σ b) (root b))
    (hne : B.parts ≠ []) :
    ∃ x, x ∈ σ ∧ IsHittingSet (bagOf G σ x) B := by
  have hL : ∀ P, P ∈ B.parts.map (fun b => (bagsMeeting G σ b, root b)) →
      Rooted G σ P.1 P.2 := by
    intro P hP
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hP
    exact hroot b hb
  have hLne : B.parts.map (fun b => (bagsMeeting G σ b, root b)) ≠ [] := by
    cases h : B.parts with
    | nil => exact absurd h hne
    | cons b bs => exact List.cons_ne_nil _ _
  have hint : ∀ P, P ∈ B.parts.map (fun b => (bagsMeeting G σ b, root b)) →
      ∀ Q, Q ∈ B.parts.map (fun b => (bagsMeeting G σ b, root b)) →
      ∃ v, v ∈ P.1 ∧ v ∈ Q.1 := by
    intro P hP Q hQ
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hP
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hQ
    by_cases hbb : b = b'
    · obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil b (B.nonempty b hb)
      exact ⟨z, mem_bagsMeeting.mpr ⟨hσV z, z, hz, bagOf_self_mem G (hσV z)⟩,
        mem_bagsMeeting.mpr ⟨hσV z, z, hbb ▸ hz, bagOf_self_mem G (hσV z)⟩⟩
    · exact bagsMeeting_touches G hσ hσV hb hb' hbb
  obtain ⟨r, hr⟩ := rooted_helly G hσ hL hLne hint
  refine ⟨r, ?_, ?_⟩
  · obtain ⟨P, hP⟩ := List.exists_mem_of_ne_nil _ hLne
    have hP' : r ∈ P.1 := hr P hP
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hP
    exact bagsMeeting_subset hP'
  · intro b hb
    have hrb : r ∈ bagsMeeting G σ b :=
      hr _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
    obtain ⟨z, hz, hzr⟩ := (mem_bagsMeeting.mp hrb).2
    exact ⟨z, hz, hzr⟩

/-- The bound for brambles whose bag families are rooted subtrees: the whole argument,
with `hroot` the only missing input. -/
theorem brambleHittingSetBound_of_rooted (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] {σ : List V} (hσ : σ.Nodup) (hσV : ∀ v : V, v ∈ σ)
    (hroot : ∀ (B : Bramble (fillOrder G σ)), ∀ b, b ∈ B.parts →
      ∃ r, Rooted G σ (bagsMeeting G σ b) r) :
    BrambleHittingSetBound G σ := by
  intro B
  by_cases hne : B.parts = []
  · exact ⟨[], (fun b hb => by rw [hne] at hb; exact absurd hb List.not_mem_nil), Nat.zero_le _⟩
  · obtain ⟨b0, hb0⟩ := List.exists_mem_of_ne_nil B.parts hne
    obtain ⟨z0, _⟩ := List.exists_mem_of_ne_nil b0 (B.nonempty b0 hb0)
    let root : List V → V := fun b => if h : b ∈ B.parts then (hroot B b h).choose else z0
    have hroot' : ∀ b, b ∈ B.parts → Rooted G σ (bagsMeeting G σ b) (root b) := by
      intro b hb
      have hval : root b = (hroot B b hb).choose := by
        simp only [root]
        exact dite_eq_left hb
      rw [hval]
      exact (hroot B b hb).choose_spec
    obtain ⟨x, hxσ, hHit⟩ := exists_bag_hitting_of_rooted G hσ hσV hroot' hne
    exact ⟨bagOf G σ x, hHit, bagOf_length_le G hσ hxσ⟩

-- NOT PROVED: `brambleHittingSetBound (G : SimpleGraph V) (σ : List V) (hσ : σ.Nodup) :
-- BrambleHittingSetBound G σ`.
--
-- * Without `∀ v : V, v ∈ σ` the statement is *false*: `not_brambleHittingSetBound_incomplete`
--   constructs a bramble of the edge graph on `Bool` with the one-vertex order `[true]`,
--   whose width is `0`, but whose parts `[true]`, `[false]` cannot be hit by one vertex.
-- * With `∀ v : V, v ∈ σ` the remaining gap is `hroot` in `brambleHittingSetBound_of_rooted`:
--   the bags meeting a bramble part must form a rooted subtree.  `Bramble.Connected` only
--   requires a *walk* between two vertices of a part, and that walk may leave the part.
--   Concretely, with the two edges `a - p` and `b - p` and the order `[a, b, p]`, the part
--   `{a, b}` is walk-connected (`a → p → b`) while `bag a = {a, p}` and `bag b = {b, p}`
--   meet it and `bag p = {p}` does not: the bags meeting `{a, b}` are the two leaves `a`, `b`
--   of the chain `a - p - b`, which is not a subtree.  For a part that is connected inside
--   itself the walk between two of its vertices stays inside it, and then `Rooted` follows
--   from `rooted_bagOf` (a single vertex) and `rooted_union` (combining along a walk); that
--   combination is what remains to be formalized.

end Archive.Combinatorics