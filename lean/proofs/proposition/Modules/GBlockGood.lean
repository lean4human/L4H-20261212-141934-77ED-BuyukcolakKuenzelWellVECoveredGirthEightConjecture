import GBlockPlan

namespace G8.Block
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {D : Finset V}
variable {A B C E F J a b c x y z w t u v s l α β γ δ ε φ : V}

variable {T L U : Finset V}

def Full (G : SimpleGraph V) (T : Finset V) (A : V) :=
  ∀ i, G.Adj A i → Hit G T i

def swap (D U T : Finset V) := (D \ U) ∪ T

theorem swap_hit (h : Hit G T a) : Hit G (swap D U T) a := by
  rcases h with h|⟨i,hi,ha⟩
  · exact Or.inl (mem_union_right _ h)
  · exact Or.inr ⟨i,mem_union_right _ hi,ha⟩

theorem Env.unhit (K : Env G D) (P : Batch G D T L T)
    (cov : ∀ A ∈ U, A ∈ L ∨ Full G T A)
    (h : G.Adj a b) (ha : ¬Hit G (swap D U T) a) (hb : ¬Hit G (swap D U T) b) :
    ∃ A ∈ L, G.Adj A a := by
  by_cases hd : a ∈ D
  · by_cases hu : a ∈ U
    · rcases cov a hu with hl|hf
      · exact (ha (swap_hit (P.hit a hl))).elim
      · exact (hb (swap_hit (hf b h))).elim
    · exact (ha (Or.inl (mem_union_left _ (mem_sdiff.mpr ⟨hd,hu⟩)))).elim
  obtain ⟨A,hA,hp⟩ := K.e.2 a hd
  by_cases hu : A ∈ U
  · rcases cov A hu with hl|hf
    · exact ⟨A,hl,hp.1⟩
    · exact (ha (swap_hit (hf a hp.1))).elim
  exact (ha (Or.inr ⟨A,mem_union_left _ (mem_sdiff.mpr ⟨hA,hu⟩),hp.1.symm⟩)).elim

theorem Env.good (K : Env G D) (P : Batch G D T L T)
    (sub : L ⊆ U) (cov : ∀ A ∈ U, A ∈ L ∨ Full G T A) : Good G (swap D U T) := by
  constructor
  · have sep : ∀ i ∈ D \ U, ∀ j ∈ T, ¬ G.Adj i j := by
      intro i hi j hj he
      obtain ⟨I,hI,ha⟩ := P.outside j hj
      obtain ⟨hd,hu⟩ := mem_sdiff.mp hi
      exact hu ((K.owner ⟨P.sub hI,ha⟩ ⟨hd,he⟩) ▸ sub hI)
    intro i j hi hj
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · exact K.e.1.ind (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1
    · exact sep i hi j hj
    · exact fun he => sep j hj i hi he.symm
    · exact P.ind hi hj
  · intro i j he
    by_contra! hn
    obtain ⟨I,hI,hi⟩ := K.unhit P cov he hn.1 hn.2
    obtain ⟨J,hJ,hj⟩ := K.unhit P cov he.symm hn.2 hn.1
    exact (P.safe hI hJ hi hj he).elim (fun h => hn.1 (swap_hit h)) (fun h => hn.2 (swap_hit h))

theorem Env.size (K : Env G D) (P : Batch G D T L T) (hu : U ⊆ D) :
    (swap D U T).card + U.card = D.card + T.card := by
  have hd : Disjoint (D \ U) T := by
    refine disjoint_left.mpr ?_
    intro i hi ht
    obtain ⟨I,hI,h⟩ := P.outside i ht
    exact K.out ⟨P.sub hI,h⟩ (mem_sdiff.mp hi).1
  rw [swap, card_union_of_disjoint hd, card_sdiff_of_subset hu]
  have := card_le_card hu
  omega

theorem Env.save (K : Env G D) (P : Batch G D T L T)
    (sub : L ⊆ U) (hu : U ⊆ D) (cov : ∀ A ∈ U, A ∈ L ∨ Full G T A)
    (lt : T.card < U.card) : False := by
  have h := K.h.le K.e.1 (K.good P sub cov)
  have := K.size P hu
  omega

end
end G8.Block
