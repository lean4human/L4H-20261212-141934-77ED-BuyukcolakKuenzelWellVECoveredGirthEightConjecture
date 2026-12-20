import GBlockBase

namespace G8.Block
open Finset
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {D : Finset V}
variable {A B C a b x z y t : V}

theorem propagate (hc : G.Connected) {P : V → Prop} {v : V} (hv : P v)
    (step : ∀ ⦃u w⦄, P u → G.Adj u w → P w) (w : V) : P w := by
  have along : ∀ {i j}, G.Walk i j → P i → P j := by
    intro i j p
    induction p with
    | nil => exact id
    | cons e _ ih => exact fun hi => ih (step hi e)
  obtain ⟨p⟩ := hc.preconnected v w
  exact along p hv

theorem card_eight [Fintype V] (hc : G.Connected)
    (h8 : ∃ v : V, ∃ c : G.Walk v v, c.IsCycle ∧ c.length = 8)
    (reg : G.IsCycles) : Fintype.card V = 8 := by
  obtain ⟨v,c,cy,hl⟩ := h8
  have on : ∀ w, w ∈ c.toSubgraph.verts := by
    apply propagate hc (P := fun i => i ∈ c.toSubgraph.verts) c.start_mem_verts_toSubgraph
    intro i j hi e
    exact c.toSubgraph.edge_vert ((cy.adj_toSubgraph_iff_of_isCycles reg hi j).mpr e).symm
  have ham : c.IsHamiltonianCycle := by
    refine ⟨cy,cy.isPath_tail.isHamiltonian_of_mem ?_⟩
    intro w
    have hw := c.mem_verts_toSubgraph.mp (on w)
    rw [← SimpleGraph.Walk.cons_support_tail cy.not_nil, List.mem_cons] at hw
    rcases hw with rfl | h
    · exact c.tail.end_mem_support
    · exact h
  exact ham.length_eq.symm.trans hl

theorem two_neighbors (h : a ≠ b) (ea : G.Adj A a) (eb : G.Adj A b)
    (all : ∀ i, G.Adj A i → i = a ∨ i = b) : (G.neighborSet A).ncard = 2 := by
  apply Set.ncard_eq_two.mpr
  refine ⟨a,b,h,?_⟩
  ext i
  rw [SimpleGraph.mem_neighborSet,Set.mem_insert_iff,Set.mem_singleton_iff]
  exact ⟨all i,by rintro (rfl | rfl) <;> assumption⟩

end G8.Block
