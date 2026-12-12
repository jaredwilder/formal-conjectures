/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Logic.Embedding.Basic
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Ordinal.Basic

/-!
# Triangle-free edge covers and vertex colourings

A proper vertex colouring with values in `ι → Bool` gives a colouring of the edges
by `ι`: assign each edge a coordinate on which its endpoints differ. No triangle
can be monochromatic, since `Bool` has only two values.

This construction yields cardinal bounds for graphs that cannot be covered by
a specified number of triangle-free subgraphs. In particular, a graph with no
countable triangle-free edge cover has more than continuum many vertices; if
it has no isolated vertices, it also has more than continuum many edges.

These are necessary conditions for a witness to
[Erdős problem 595](https://www.erdosproblems.com/595), not an existence proof.
-/

universe u v

@[expose] public section

namespace Erdos595

variable {V : Type u} {ι : Type v}

/-- A colouring of unordered vertex pairs by `ι` with no monochromatic
triangle in `G`. Only the colours of edges of `G` constrain the property. -/
def IsTriangleFreeCover (G : SimpleGraph V) (c : Sym2 V → ι) : Prop :=
  ∀ a b d : V, G.Adj a b → G.Adj b d → G.Adj a d →
    ¬ (c s(a, b) = c s(b, d) ∧ c s(b, d) = c s(a, d))

/-- A vertex colouring in which adjacent vertices receive distinct colours. -/
def IsProper (G : SimpleGraph V) {C : Type*} (f : V → C) : Prop :=
  ∀ a b : V, G.Adj a b → f a ≠ f b

/-- The two vertices of an unordered pair have different Boolean values at
coordinate `i`. The definition is symmetric in the endpoints. -/
def Diff (f : V → ι → Bool) (i : ι) : Sym2 V → Prop :=
  Sym2.lift ⟨fun a b => f a i ≠ f b i, by intro a b; simp [ne_comm]⟩

@[simp] lemma Diff_mk (f : V → ι → Bool) (i : ι) (a b : V) :
    Diff f i s(a, b) ↔ f a i ≠ f b i := Iff.rfl

/-- Select a coordinate on which the endpoints differ, when one exists. -/
noncomputable def pick [Nonempty ι] (f : V → ι → Bool) (e : Sym2 V) : ι := by
  classical
  exact if h : ∃ i, Diff f i e then h.choose else Classical.arbitrary ι

lemma pick_spec [Nonempty ι] (f : V → ι → Bool) {a b : V} (h : f a ≠ f b) :
    f a (pick f s(a, b)) ≠ f b (pick f s(a, b)) := by
  classical
  have hex : ∃ i, Diff f i s(a, b) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact ⟨i, hi⟩
  have hp : pick f s(a, b) = hex.choose := dif_pos hex
  rw [hp]
  exact hex.choose_spec

/-- A proper vertex colouring by `ι → Bool` induces a triangle-free
edge colouring by `ι`. -/
theorem cover_of_binaryColouring [Nonempty ι] (G : SimpleGraph V)
    (f : V → ι → Bool) (hf : IsProper G f) :
    IsTriangleFreeCover G (pick f) := by
  rintro a b d hab hbd had ⟨h1, h2⟩
  have p1 : f a (pick f s(a, b)) ≠ f b (pick f s(a, b)) := pick_spec f (hf a b hab)
  have q2 : f b (pick f s(b, d)) ≠ f d (pick f s(b, d)) := pick_spec f (hf b d hbd)
  have q3 : f a (pick f s(a, d)) ≠ f d (pick f s(a, d)) := pick_spec f (hf a d had)
  rw [← h1] at q2
  rw [← h1.trans h2] at q3
  revert p1 q2 q3
  cases f a (pick f s(a, b)) <;> cases f b (pick f s(a, b)) <;>
    cases f d (pick f s(a, b)) <;> simp

/-- If `G` has no triangle-free edge colouring by `ι`, it has no
proper vertex colouring by `ι → Bool`. -/
theorem no_binaryColouring_of_no_cover [Nonempty ι] (G : SimpleGraph V)
    (h : ¬ ∃ c : Sym2 V → ι, IsTriangleFreeCover G c) :
    ¬ ∃ f : V → ι → Bool, IsProper G f := by
  rintro ⟨f, hf⟩
  exact h ⟨pick f, cover_of_binaryColouring G f hf⟩

/-- If `G` has no countable triangle-free edge colouring, then no palette
that embeds into `ℕ → Bool` admits a proper vertex colouring of `G`. -/
theorem erdos595_witness_above_continuum (G : SimpleGraph V)
    (h : ¬ ∃ c : Sym2 V → ℕ, IsTriangleFreeCover G c) :
    ∀ (C : Type u) (_ : C ↪ (ℕ → Bool)) (f : V → C), ¬ IsProper G f := by
  intro C e f hf
  refine no_binaryColouring_of_no_cover G h ⟨fun v => e (f v), ?_⟩
  intro a b hab hcon
  exact hf a b hab (e.injective hcon)

/-- If `G` has no countable triangle-free edge colouring, then its
vertex set does not embed into `ℕ → Bool`. -/
theorem erdos595_vertices_above_continuum (G : SimpleGraph V)
    (h : ¬ ∃ c : Sym2 V → ℕ, IsTriangleFreeCover G c) :
    IsEmpty (V ↪ (ℕ → Bool)) := by
  refine ⟨fun e => ?_⟩
  exact erdos595_witness_above_continuum G h V e id (fun a b hab => G.ne_of_adj hab)

/-! ### Cardinal formulation -/

open Cardinal in
/-- If a graph has a proper vertex colouring by a palette of cardinality
at most `2 ^ κ`, for `κ ≠ 0`, it has a triangle-free edge colouring
indexed by a type of cardinality `κ`. -/
theorem cover_of_chromatic_le_two_pow {C : Type u} (G : SimpleGraph V) (κ : Cardinal.{u})
    (hκ : κ ≠ 0) (f : V → C) (hf : IsProper G f) (hc : #C ≤ 2 ^ κ) :
    ∃ (ι : Type u) (_ : #ι = κ) (c : Sym2 V → ι), IsTriangleFreeCover G c := by
  have hpow : #(κ.out → Bool) = 2 ^ κ := by
    simp [Cardinal.mk_out]
  have hemb : Nonempty (C ↪ (κ.out → Bool)) := by
    rw [← Cardinal.le_def, hpow]; exact hc
  obtain ⟨e⟩ := hemb
  have hne : Nonempty κ.out := by
    rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_out]; exact hκ
  refine ⟨κ.out, Cardinal.mk_out κ, pick (fun v => e (f v)), ?_⟩
  exact cover_of_binaryColouring G (fun v => e (f v))
    (fun a b hab hcon => hf a b hab (e.injective hcon))

open Cardinal in
/-- If `G` has no triangle-free edge colouring by a type of cardinality
`κ ≠ 0`, every proper vertex-colouring palette has cardinality greater
than `2 ^ κ`. -/
theorem chromatic_gt_two_pow_of_no_cover (G : SimpleGraph V) (κ : Cardinal.{u}) (hκ : κ ≠ 0)
    (h : ∀ (ι : Type u), #ι = κ → ¬ ∃ c : Sym2 V → ι, IsTriangleFreeCover G c)
    {C : Type u} (f : V → C) (hf : IsProper G f) : ¬ #C ≤ 2 ^ κ := by
  intro hc
  obtain ⟨ι, hι, c, hcov⟩ := cover_of_chromatic_le_two_pow G κ hκ f hf hc
  exact h ι hι ⟨c, hcov⟩

/-! ### Edge-cardinality bound -/

/-- Encode a Boolean and a Boolean sequence as a single Boolean sequence,
using the first coordinate for the additional bit. -/
def prependEmb : ((ℕ → Bool) × Bool) ↪ (ℕ → Bool) where
  toFun := fun p n => Nat.casesOn n p.2 (fun k => p.1 k)
  inj' := by
    rintro ⟨f, b⟩ ⟨g, c⟩ h
    have h0 : b = c := congrFun h 0
    have hs : ∀ k, f k = g k := fun k => congrFun h (k + 1)
    simp_all [funext hs]

/-- For a graph without isolated vertices, an incident edge and one bit
suffice to encode each vertex injectively. -/
theorem vertex_emb_edge_bool (G : SimpleGraph V) (hiso : ∀ v : V, ∃ w, G.Adj v w) :
    Nonempty (V ↪ G.edgeSet × Bool) := by
  classical
  let : LinearOrder V := IsWellOrder.linearOrder (WellOrderingRel (α := V))
  choose w hw using hiso
  refine ⟨⟨fun v => (⟨s(v, w v), by simpa using hw v⟩, decide (v ≤ w v)), ?_⟩⟩
  intro u v huv
  by_contra hne
  have he : s(u, w u) = s(v, w v) := congrArg Subtype.val (congrArg Prod.fst huv)
  have hb : decide (u ≤ w u) = decide (v ≤ w v) := congrArg Prod.snd huv
  rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hne h1
  · subst h1
    rw [h2] at hb
    have hd := (decide_eq_decide).mp hb
    rcases le_total (w v) v with hle | hle
    · exact hne (le_antisymm hle (hd.mp hle))
    · exact hne (le_antisymm (hd.mpr hle) hle)

/-- A graph without isolated vertices and without a countable triangle-free
edge colouring has an edge set that does not embed into `ℕ → Bool`. -/
theorem erdos595_edges_above_continuum (G : SimpleGraph V)
    (hiso : ∀ v : V, ∃ w, G.Adj v w)
    (h : ¬ ∃ c : Sym2 V → ℕ, IsTriangleFreeCover G c) :
    IsEmpty (G.edgeSet ↪ (ℕ → Bool)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨ve⟩ := vertex_emb_edge_bool G hiso
  exact (erdos595_vertices_above_continuum G h).elim
    (ve.trans ((e.prodMap (Function.Embedding.refl Bool)).trans prependEmb))

end Erdos595

