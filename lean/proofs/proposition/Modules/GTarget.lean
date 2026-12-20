import GFinish

namespace G8

private theorem ve_exact {V : Type} {G : SimpleGraph V} (D : Finset V) :
    VE G D ↔ ∀ u v, G.Adj u v →
      ∃ d ∈ D, (d = u ∨ G.Adj u d) ∨ (d = v ∨ G.Adj v d) := by
  constructor
  · intro hv u v hu
    rcases hv hu with (hm | ⟨d,hd,ha⟩) | (hm | ⟨d,hd,ha⟩)
    · exact ⟨u,hm,.inl (.inl rfl)⟩
    · exact ⟨d,hd,.inl (.inr ha)⟩
    · exact ⟨v,hm,.inr (.inl rfl)⟩
    · exact ⟨d,hd,.inr (.inr ha)⟩
  · intro hv u v hu
    obtain ⟨d,hd,(rfl | ha) | (rfl | ha)⟩ := hv u v hu
    · exact .inl (.inl hd)
    · exact .inl (.inr ⟨_,hd,ha⟩)
    · exact .inr (.inl hd)
    · exact .inr (.inr ⟨_,hd,ha⟩)

theorem close_target : (
∀ (n : ℕ) (G : SimpleGraph (Fin n)),
  let veDominating (D : Finset (Fin n)) : Prop :=
    ∀ u v : Fin n, G.Adj u v →
      ∃ d ∈ D, (d = u ∨ G.Adj u d) ∨ (d = v ∨ G.Adj v d)
  let minimalIndependentVE (D : Finset (Fin n)) : Prop :=
    G.IsIndepSet (D : Set (Fin n)) ∧ veDominating D ∧
      ∀ E : Finset (Fin n), E ⊆ D → veDominating E → E = D
  let wellVECovered : Prop :=
    ∀ D E : Finset (Fin n), minimalIndependentVE D → minimalIndependentVE E → D.card = E.card
  let minimumDegreeAtLeastTwo : Prop :=
    ∀ v : Fin n, ∃ x y : Fin n, G.Adj v x ∧ G.Adj v y ∧ x ≠ y
  let hasCycleOfLength (k : ℕ) : Prop :=
    ∃ v : Fin n, ∃ c : G.Walk v v, c.IsCycle ∧ c.length = k
  ¬ (G.Connected ∧ wellVECovered ∧ minimumDegreeAtLeastTwo ∧
    hasCycleOfLength 8 ∧ ∀ k : ℕ, k < 8 → ¬ hasCycleOfLength k)

) := by
  intro n G veDominating minimalIndependentVE wellVECovered minimumDegreeAtLeastTwo hasCycleOfLength
  rintro ⟨hc,hw,hd,h8,hg⟩
  have convert_min (D : Finset (Fin n)) (m : MinimalVE G D) : minimalIndependentVE D := by
    refine ⟨?_,(ve_exact D).mp m.1.ve,fun E he hv => m.2 E he ((ve_exact E).mpr hv)⟩
    intro x hx y hy _
    exact m.1.ind hx hy
  have H : Hyp G := make_hyp hg hd fun D E m k =>
    hw D E (convert_min D m) (convert_min E k)
  exact Block.impossible H hc h8

end G8
