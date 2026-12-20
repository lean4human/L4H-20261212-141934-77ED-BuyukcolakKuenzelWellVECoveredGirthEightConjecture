import GShort

namespace G8
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {D S R : Finset V} {h p q z d t : V}

theorem privOff (I : Ind G D) (hh : h ∈ D) (hp : Priv G D h p) : p ∉ D :=
  fun hD => I hh hD hp.1

theorem lostPriv (sub : D.erase h ⊆ S) (cov : Hit G S h)
    (hx : Hit G D p) (hy : ¬ Hit G S p) : Priv G D h p := by
  have only : ∀ ⦃x⦄, x ∈ D → G.Adj x p → x = h := by
    intro x xD xp
    by_contra ne
    exact hy (.inr ⟨x, sub (mem_erase.mpr ⟨ne, xD⟩), xp.symm⟩)
  refine ⟨?_, only⟩
  rcases hx with pm | ⟨x, xD, px⟩
  · by_cases e : p = h
    · exact (hy (e ▸ cov)).elim
    exact (hy (.inl (sub (mem_erase.mpr ⟨e, pm⟩)))).elim
  · exact only xD px.symm ▸ px.symm

theorem privKeep (hx : Priv G D d p) (avoid : ∀ x ∈ R, ¬ G.Adj x p) :
    Priv G (D.erase h ∪ R) d p := by
  refine ⟨hx.1, ?_⟩
  intro x xm xp
  rcases mem_union.mp xm with e | a
  · exact hx.2 (mem_erase.mp e).2 xp
  exact (avoid x a xp).elim

theorem exInd (I : Ind G D) (Rind : Ind G R)
    (sep : ∀ x ∈ R, ∀ y ∈ D, G.Adj y x → y = h) : Ind G (D.erase h ∪ R) := by
  intro x y xm ym xy
  rcases mem_union.mp xm with a | a <;> rcases mem_union.mp ym with b | b
  · exact I (mem_erase.mp a).2 (mem_erase.mp b).2 xy
  · exact (mem_erase.mp a).1 (sep y b x (mem_erase.mp a).2 xy)
  · exact (mem_erase.mp b).1 (sep x a y (mem_erase.mp b).2 xy.symm)
  · exact Rind a b xy

theorem exLarge (hh : h ∈ D)
    (off : ∀ x ∈ R, x ∉ D) (pm : p ∈ R) (qm : q ∈ R) (ne : p ≠ q) :
    D.card < (D.erase h ∪ R).card := by
  have dis : Disjoint (D.erase h) R :=
    disjoint_left.mpr fun _ xm xr => off _ xr (mem_erase.mp xm).2
  have sz : 1 < R.card := one_lt_card.mpr ⟨p, pm, q, qm, ne⟩
  have pos : 0 < D.card := card_pos.mpr ⟨h, hh⟩
  rw [card_union_of_disjoint dis, card_erase_of_mem hh]
  omega

variable [Fintype V]

theorem singleSwap (H : Hyp G) (B : Best G D) (hh : h ∈ D)
    (hp : Priv G D h p) (he : ∀ u, Priv G D h u → u = p) :
    Best G (insert p (D.erase h)) ∧
    (∀ x, Hit G (insert p (D.erase h)) x ↔ Hit G D x) ∧ ¬ Active G D p := by
  let S := insert p (D.erase h)
  have pm : p ∈ S := mem_insert_self ..
  have ind : Ind G S := by
    rw [show S = D.erase h ∪ {p} by simp [S]]
    refine exInd B.ind ?_ ?_
    · intro x y xm ym a
      exact a.ne ((mem_singleton.mp xm).trans (mem_singleton.mp ym).symm)
    · intro x xm y ym a
      rw [mem_singleton.mp xm] at a
      exact hp.2 ym a
  have keep : ∀ x, Hit G D x → Hit G S x := by
    intro x hx
    by_contra hnx
    have pr := lostPriv (h := h) (S := S) (subset_insert ..)
      (.inr ⟨p, pm, hp.1⟩) hx hnx
    exact hnx (.inl (he x pr ▸ pm))
  have good : Good G S := ⟨ind, fun _ _ a => (B.ve a).imp (keep _) (keep _)⟩
  have sz : S.card = D.card := by
    have off : p ∉ D.erase h := fun m => privOff B.ind hh hp (mem_erase.mp m).2
    have pos : 0 < D.card := card_pos.mpr ⟨h, hh⟩
    rw [show S = insert p (D.erase h) by rfl, card_insert_of_notMem off, card_erase_of_mem hh]
    omega
  have m := H.tight B.toMin good sz
  have sub : covered G D ⊆ covered G S := by
    intro x xm
    exact mem_filter.mpr ⟨mem_univ _, keep _ (mem_filter.mp xm).2⟩
  have eq := eq_of_subset_of_card_le sub (B.max m)
  have back : ∀ x, Hit G S x → Hit G D x := by
    intro x xm
    have c : x ∈ covered G S := mem_filter.mpr ⟨mem_univ _, xm⟩
    rw [← eq] at c
    exact (mem_filter.mp c).2
  refine ⟨⟨m, fun _ n => eq ▸ B.max n⟩, fun x => ⟨back x, keep x⟩, ?_⟩
  rintro ⟨z, pz, nz⟩
  exact nz (back _ (.inr ⟨p, pm, pz.symm⟩))

end
end G8

namespace G8
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {D S : Finset V} {h p q z d t : V}

theorem exVE (H : Hyp G) (B : Best G D)
    (sub : D.erase h ⊆ S) (cov : Hit G S h)
    (act : ∀ x, Priv G D h x → Active G D x → Hit G S x) : VE G S := by
  have main : ∀ x y, G.Adj x y → ¬ Hit G S x → ¬ Hit G S y → Hit G D x → False := by
    intro x y xy nx ny dx
    have xp := lostPriv sub cov dx nx
    by_cases dy : Hit G D y
    · exact H.girth.no3 xp.1 xy (lostPriv sub cov dy ny).1.symm
    exact nx (act x xp ⟨y, xy, dy⟩)
  intro x y xy
  by_contra! n
  rcases B.ve xy with dx | dy
  · exact main x y xy n.1 n.2 dx
  exact main y x xy.symm n.2 n.1 dy

theorem singleEffect (H : Hyp G) (B : Best G D) (hh : h ∈ D) (hp : Priv G D h p)
    (hd : d ∈ D) (ne : d ≠ h) (ht : Priv G D d t)
    (pt : G.Adj p t) (x : V) :
    Priv G (insert t (D.erase d)) h x ↔ Priv G D h x ∧ x ≠ p := by
  have nh : h ≠ t := fun e => privOff B.ind hd ht (e ▸ hh)
  constructor
  · intro hx
    have xp : x ≠ p := by
      rintro rfl
      exact nh (hx.2 (mem_insert_self ..) pt.symm).symm
    refine ⟨⟨hx.1, ?_⟩, xp⟩
    intro y ym yx
    by_cases yd : y = d
    · subst y
      have xt : x ≠ t := fun e => ne (ht.2 hh (e ▸ hx.1)).symm
      have pd : p ≠ d := fun e => privOff B.ind hh hp (e.symm ▸ hd)
      exact (H.girth.no5 hp.1 pt ht.1.symm yx hx.1.symm nh pd xt.symm ne xp).elim
    exact hx.2 (mem_insert_of_mem (mem_erase.mpr ⟨yd, ym⟩)) yx
  · rintro ⟨hx, xp⟩
    refine ⟨hx.1, ?_⟩
    intro y ym yx
    rcases mem_insert.mp ym with rfl | m
    · exact (H.girth.no4 hp.1 pt yx hx.1.symm nh xp.symm).elim
    exact hx.2 (mem_erase.mp m).2 yx

private theorem uniqueLoss (H : Hyp G) (B : Best G D) (hh : h ∈ D)
    (hd : d ∈ D) {x y a b : V} (hx : Priv G D d x) (hy : Priv G D d y)
    (ha : Priv G D h a) (hb : Priv G D h b) (ax : G.Adj a x) (by' : G.Adj b y) : x = y := by
  by_contra xy
  have da : d ≠ a := fun e => privOff B.ind hh ha (e ▸ hd)
  have db : d ≠ b := fun e => privOff B.ind hh hb (e ▸ hd)
  have hx' : x ≠ h := fun e => privOff B.ind hd hx (e.symm ▸ hh)
  have hy' : y ≠ h := fun e => privOff B.ind hd hy (e.symm ▸ hh)
  by_cases ab : a = b
  · subst b
    exact H.girth.no4 hx.1 ax.symm by' hy.1.symm da xy
  exact H.girth.no6 hx.1 ax.symm ha.1.symm hb.1 by' hy.1.symm da hx' ab hy'.symm db.symm (Ne.symm xy)

theorem twoBlocked (H : Hyp G) (B : Best G D) (hh : h ∈ D) (hp : Priv G D h p)
    (hq : Priv G D h q) (ne : p ≠ q) (ap : Active G D p) (aq : Active G D q) :
    ∃ u, Priv G D h u ∧ Active G D u ∧ Blocked G D h u := by
  let R := univ.filter fun x => Priv G D h x ∧ Active G D x
  have spec : ∀ x, x ∈ R ↔ Priv G D h x ∧ Active G D x := by simp [R]
  let S := D.erase h ∪ R
  have pm := (spec p).mpr ⟨hp, ap⟩
  have qm := (spec q).mpr ⟨hq, aq⟩
  have sz : D.card < S.card :=
    exLarge hh (fun x xm => privOff B.ind hh ((spec x).mp xm).1) pm qm ne
  have ind : Ind G S := by
    apply exInd B.ind
    · intro x y xm ym xy
      exact H.girth.no3 ((spec x).mp xm).1.1 xy ((spec y).mp ym).1.1.symm
    · intro x xm y ym yx
      exact ((spec x).mp xm).1.2 ym yx
  have ve : VE G S := by
    apply exVE H B (h := h) subset_union_left (.inr ⟨p, mem_union_right _ pm, hp.1⟩)
    exact fun x hx ax => .inl (mem_union_right _ ((spec x).mpr ⟨hx, ax⟩))
  by_contra n
  apply sz.ne
  apply H.eq B.toMin
  refine ⟨⟨ind, ve⟩, ?_⟩
  intro d dm
  rcases mem_union.mp dm with old | new
  · obtain ⟨dh, hd⟩ := mem_erase.mp old
    by_contra npriv
    have lost : ∀ x, Priv G D d x → ∃ a ∈ R, G.Adj a x := by
      intro x hx
      by_contra! none
      exact npriv ⟨x, privKeep hx none⟩
    obtain ⟨x, hx⟩ := B.priv hd
    obtain ⟨a, am, ax⟩ := lost x hx
    obtain ⟨ha, aa⟩ := (spec a).mp am
    apply n
    refine ⟨a, ha, aa, d, hd, dh, x, hx, ?_, ax⟩
    intro y hy
    obtain ⟨b, bm, by'⟩ := lost y hy
    exact uniqueLoss H B hh hd hy hx ((spec b).mp bm).1 ha by' ax
  · obtain ⟨hd, z, dz, nz⟩ := (spec d).mp new
    refine ⟨z, dz, ?_⟩
    intro y ym yz
    rcases mem_union.mp ym with a | a
    · exact (nz (.inr ⟨y, (mem_erase.mp a).2, yz.symm⟩)).elim
    by_contra yd
    have hz : h ≠ z := fun e => nz (.inl (e ▸ hh))
    exact H.girth.no4 ((spec y).mp a).1.1 yz dz.symm hd.1.symm hz yd

private theorem exchangeLoss (H : Hyp G) (B : Best G D) (hh : h ∈ D) (hp : Priv G D h p)
    (hq : Priv G D h q) (ne : p ≠ q) (pz : G.Adj p z) (hz : ¬ Hit G D z)
    (ha : ∀ x, Priv G D h x → Active G D x → x = p) :
    ∃ d ∈ D, d ≠ h ∧ ∀ x, Priv G D d x → G.Adj q x ∨ G.Adj z x := by
  let R : Finset V := {q,z}
  have spec : ∀ x, x ∈ R ↔ x = q ∨ x = z := by simp [R]
  have qm := (spec q).mpr (.inl rfl)
  have zm := (spec z).mpr (.inr rfl)
  have qz : q ≠ z := fun e => hz (.inr ⟨h, hh, e ▸ hq.1.symm⟩)
  have no : ¬ G.Adj q z := fun a => ne (ha q hq ⟨z, a, hz⟩).symm
  have qoff := privOff B.ind hh hq
  have zoff : z ∉ D := fun m => hz (.inl m)
  have off : ∀ x ∈ R, x ∉ D := by
    intro x xm
    rcases (spec x).mp xm with rfl | rfl
    · exact qoff
    exact zoff
  let S := D.erase h ∪ R
  have sz : D.card < S.card := exLarge hh off qm zm qz
  have ind : Ind G S := by
    apply exInd B.ind
    · intro x y xm ym xy
      rcases (spec x).mp xm with rfl | rfl <;> rcases (spec y).mp ym with rfl | rfl
      · exact xy.ne rfl
      · exact no xy
      · exact no xy.symm
      exact xy.ne rfl
    · intro x xm y ym yx
      rcases (spec x).mp xm with rfl | rfl
      · exact hq.2 ym yx
      exact (hz (.inr ⟨y, ym, yx.symm⟩)).elim
  have ve : VE G S := by
    apply exVE H B (h := h) subset_union_left (.inr ⟨q, mem_union_right _ qm, hq.1⟩)
    intro x hx ax
    rw [ha x hx ax]
    exact .inr ⟨z, mem_union_right _ zm, pz⟩
  by_contra n
  apply sz.ne
  apply H.eq B.toMin
  refine ⟨⟨ind, ve⟩, ?_⟩
  intro d dm
  rcases mem_union.mp dm with old | new
  · obtain ⟨dh, hd⟩ := mem_erase.mp old
    by_contra lost
    apply n
    refine ⟨d, hd, dh, ?_⟩
    intro x hx
    by_contra! neither
    apply lost
    refine ⟨x, privKeep hx ?_⟩
    intro a am
    rcases (spec a).mp am with rfl | rfl
    · exact neither.1
    exact neither.2
  · rcases (spec d).mp new with rfl | rfl
    · refine ⟨h, hq.1.symm, ?_⟩
      intro x xm xh
      rcases mem_union.mp xm with a | a
      · exact (B.ind (mem_erase.mp a).2 hh xh).elim
      rcases (spec x).mp a with rfl | rfl
      · rfl
      exact (hz (.inr ⟨h, hh, xh⟩)).elim
    · refine ⟨p, pz.symm, ?_⟩
      intro x xm xp
      rcases mem_union.mp xm with a | a
      · exact ((mem_erase.mp a).1 (hp.2 (mem_erase.mp a).2 xp)).elim
      rcases (spec x).mp a with rfl | rfl
      · exact (H.girth.no3 hq.1 xp hp.1.symm).elim
      rfl

theorem noTwoPoint (H : Hyp G) (B : Best G D) (hh : h ∈ D) (hp : Priv G D h p)
    (hq : Priv G D h q) (ne : p ≠ q) (pz : G.Adj p z) (hz : ¬ Hit G D z)
    (ha : ∀ x, Priv G D h x → Active G D x → x = p) (nb : ¬ Blocked G D h q) :
    False := by
  obtain ⟨d, hd, dh, losses⟩ := exchangeLoss H B hh hp hq ne pz hz ha
  have unique : ∀ v, v ∉ D → ∀ x y, Priv G D d x → Priv G D d y →
      G.Adj v x → G.Adj v y → x = y := by
    intro v vm x y hx hy vx vy
    by_contra xy
    exact H.girth.no4 hx.1 vx.symm vy hy.1.symm (fun e => vm (e ▸ hd)) xy
  have uq := unique q (privOff B.ind hh hq)
  have uz := unique z (fun m => hz (.inl m))
  obtain ⟨a, ha'⟩ := B.priv hd
  have hasQ : ∃ u, Priv G D d u ∧ G.Adj q u := by
    by_contra! none
    have allz := fun x hx => (losses x hx).resolve_left (none x hx)
    have only := fun x hx => uz x a hx ha' (allz x hx) (allz a ha')
    exact (singleSwap H B hd ha' only).2.2 ⟨z, (allz a ha').symm, hz⟩
  obtain ⟨u, hu, qu⟩ := hasQ
  have hasT : ∃ t, Priv G D d t ∧ G.Adj z t ∧ u ≠ t := by
    by_contra n
    apply nb
    refine ⟨d, hd, dh, u, hu, ?_, qu⟩
    intro x hx
    rcases losses x hx with qx | zx
    · exact uq x u hx hu qx qu
    by_contra xu
    exact n ⟨x, hx, zx, Ne.symm xu⟩
  obtain ⟨t, ht, zt, ut⟩ := hasT
  exact H.girth.no7 hp.1 pz zt ht.1.symm hu.1 qu.symm hq.1.symm
    (fun e => hz (.inl (e ▸ hh)))
    (fun e => dh (ht.2 hh (e ▸ hp.1)).symm)
    (fun e => hz (.inl (e.symm ▸ hd))) ut.symm
    (fun e => privOff B.ind hh hq (e ▸ hd))
    (fun e => privOff B.ind hd hu (e.symm ▸ hh)) ne.symm

end
end G8
