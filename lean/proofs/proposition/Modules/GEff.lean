import GMerge
import GSwap
import GMin

namespace G8
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {D : Finset V} {h p : V}

private theorem inactive (H : Hyp G) (B : Best G D) (hh : h ∈ D)
    (hp : Priv G D h p) : ¬ Active G D p := by
  intro ap
  let T := univ.filter fun S => Best G S ∧ h ∈ S ∧ ∃ x, Priv G S h x ∧ Active G S x
  have ne : T.Nonempty := ⟨D,mem_filter.mpr ⟨mem_univ _,B,hh,p,hp,ap⟩⟩
  obtain ⟨S,hm,hmin⟩ := exists_min_image T (fun E => (privs G E h).card) ne
  obtain ⟨b,m,x,hx,ax⟩ := (mem_filter.mp hm).2
  have free : ∀ i j, Priv G S h i → Priv G S h j → Active G S i → i ≠ j →
      ¬ Blocked G S h j := by
    rintro i j hi hj ai ij ⟨r,hr,rh,s,ht,js⟩
    obtain ⟨only,adj⟩ := js
    obtain ⟨b',hits,_⟩ := singleSwap H b hr ht only
    have he := singleEffect H b m hj hr rh ht adj
    let L := insert s (S.erase r)
    have hl : L ∈ T := by
      refine mem_filter.mpr ⟨mem_univ _,b',
        mem_insert_of_mem (mem_erase.mpr ⟨rh.symm,m⟩),i,(he i).mpr ⟨hi,ij⟩,?_⟩
      obtain ⟨z,iz,hz⟩ := ai
      exact ⟨z,iz,fun u => hz ((hits _).mp u)⟩
    have lt : privs G L h ⊂ privs G S h := by
      constructor
      · intro u hu
        exact mem_filter.mpr ⟨mem_univ _,((he u).mp (mem_filter.mp hu).2).1⟩
      · intro sub
        have hj' := sub (show j ∈ privs G S h from mem_filter.mpr ⟨mem_univ _,hj⟩)
        exact ((he j).mp (mem_filter.mp hj').2).2 rfl
    exact (not_lt_of_ge (hmin L hl)) (card_lt_card lt)
  have uniq : ∀ i, Priv G S h i → Active G S i → i = x := by
    intro i hi ai
    by_contra ix
    obtain ⟨u,hu,_,blocked⟩ := twoBlocked H b m hi hx ix ai ax
    by_cases xu : x = u
    · exact free i u hi hu ai (fun he => ix (he.trans xu.symm)) blocked
    exact free x u hx hu ax xu blocked
  have other : ∃ j, Priv G S h j ∧ x ≠ j := by
    by_contra! hf
    exact (singleSwap H b m hx (fun i hi => (hf i hi).symm)).2.2 ax
  obtain ⟨j,hj,xj⟩ := other
  obtain ⟨z,xz,hz⟩ := ax
  exact noTwoPoint H b m hx hj xj xz hz uniq (free x j hx hj ⟨z,xz,hz⟩ xj)

theorem exists_eff (H : Hyp G) : ∃ D, Eff G D := by
  obtain ⟨D,B⟩ := best_exists G
  exact ⟨D,efficient H B.toMin (fun _ hh _ hp => inactive H B hh hp)⟩

omit [Fintype V] in
theorem ordinary_eff (H : Hyp G) (hm : Min G D) (hd : ∀ x, Hit G D x) : Eff G D := by
  apply efficient H hm
  rintro _ _ _ _ ⟨z,_,nz⟩
  exact nz (hd z)

end
end G8
