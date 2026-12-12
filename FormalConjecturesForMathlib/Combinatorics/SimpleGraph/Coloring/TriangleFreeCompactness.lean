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

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Compactness.Compact

/-!
# Compactness for triangle-free edge covers

For a fixed finite set of edge colours, a graph admits a colouring with no
monochromatic triangle whenever every finite vertex set admits one.
This is the compactness principle for triangle-free edge covers relevant
to [Erdős problem 595](https://www.erdosproblems.com/595).
-/

@[expose] public section

open SimpleGraph Set

namespace Erdos595Compactness

variable {V : Type*}

/-- A pair-colouring with no monochromatic triangle of `G`, on the whole vertex type. -/
def GoodOn (G : SimpleGraph V) (k : ℕ) (S : Set V) (f : Sym2 V → Fin k) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G.Adj a b → G.Adj a c → G.Adj b c →
    ¬ (f s(a, b) = f s(a, c) ∧ f s(a, c) = f s(b, c))

/-- A fixed finite colour palette admits a triangle-free edge colouring of
the whole graph if one exists on every finite vertex set. -/
set_option linter.style.haveILetI false in
theorem good_of_forall_finite (G : SimpleGraph V) (k : ℕ)
    (h : ∀ S : Finset V, ∃ f : Sym2 V → Fin k, GoodOn G k (S : Set V) f) :
    ∃ f : Sym2 V → Fin k, GoodOn G k Set.univ f := by
  classical
  letI : TopologicalSpace (Fin k) := ⊥
  haveI : DiscreteTopology (Fin k) := ⟨rfl⟩
  haveI : CompactSpace (Fin k) := Finite.compactSpace
  haveI : CompactSpace (Sym2 V → Fin k) := Pi.compactSpace
  -- the index type: triangles of `G`
  let T := {p : V × V × V // G.Adj p.1 p.2.1 ∧ G.Adj p.1 p.2.2 ∧ G.Adj p.2.1 p.2.2}
  let C : T → Set (Sym2 V → Fin k) := fun t =>
    {f | ¬ (f s(t.1.1, t.1.2.1) = f s(t.1.1, t.1.2.2) ∧
            f s(t.1.1, t.1.2.2) = f s(t.1.2.1, t.1.2.2))}
  have hclosed : ∀ t : T, IsClosed (C t) := by
    intro t
    have hcont : Continuous (fun f : Sym2 V → Fin k =>
        (f s(t.1.1, t.1.2.1), f s(t.1.1, t.1.2.2), f s(t.1.2.1, t.1.2.2))) :=
      (continuous_apply _).prodMk ((continuous_apply _).prodMk (continuous_apply _))
    have hpreimage : C t = (fun f : Sym2 V → Fin k =>
        (f s(t.1.1, t.1.2.1), f s(t.1.1, t.1.2.2), f s(t.1.2.1, t.1.2.2))) ⁻¹'
        {p : Fin k × Fin k × Fin k | ¬ (p.1 = p.2.1 ∧ p.2.1 = p.2.2)} := rfl
    rw [hpreimage]
    exact (isClosed_discrete _).preimage hcont
  have hne : (⋂ t : T, C t).Nonempty := by
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty] at hcon
    obtain ⟨u, hu⟩ := (isCompact_univ (X := Sym2 V → Fin k)).elim_finite_subfamily_closed
      C hclosed (by rw [Set.univ_inter, hcon])
    -- the finitely many triangles named by `u` live on a finite vertex set
    let S : Finset V := u.biUnion (fun t => {t.1.1, t.1.2.1, t.1.2.2})
    obtain ⟨f, hf⟩ := h S
    have : f ∈ ⋂ t ∈ u, C t := by
      refine Set.mem_iInter₂.2 (fun t ht => ?_)
      have h1 : t.1.1 ∈ S := Finset.mem_biUnion.2 ⟨t, ht, by simp⟩
      have h2 : t.1.2.1 ∈ S := Finset.mem_biUnion.2 ⟨t, ht, by simp⟩
      have h3 : t.1.2.2 ∈ S := Finset.mem_biUnion.2 ⟨t, ht, by simp⟩
      exact hf _ h1 _ h2 _ h3 t.2.1 t.2.2.1 t.2.2.2
    have : f ∈ (Set.univ : Set (Sym2 V → Fin k)) ∩ ⋂ t ∈ u, C t := ⟨trivial, this⟩
    rw [hu] at this
    exact this.elim
  obtain ⟨f, hf⟩ := hne
  refine ⟨f, ?_⟩
  intro a _ b _ c _ hab hac hbc
  exact (Set.mem_iInter.1 hf ⟨(a, b, c), ⟨hab, hac, hbc⟩⟩)

end Erdos595Compactness
