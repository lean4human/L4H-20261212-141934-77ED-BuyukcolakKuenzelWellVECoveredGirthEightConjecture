import GBase

namespace G8
open SimpleGraph
open SimpleGraph.Walk
variable {V : Type} {G : SimpleGraph V} {a b c d e f g : V}

theorem ShortFree.no3 (h : ShortFree G)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
  refine h 3 (by decide) ⟨a, .cons hab (.cons hbc (.cons hca .nil)),?_,rfl⟩
  have nab := hab.ne
  have nba := nab.symm
  have nbc := hbc.ne
  have ncb := nbc.symm
  have nca := hca.ne
  have nac := nca.symm
  constructor
  · constructor
    · constructor
      simp [edges, *]
    · simp
  · simp [Walk.support, *]

theorem ShortFree.no4 (h : ShortFree G)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : False := by
  refine h 4 (by decide) ⟨a, .cons hab (.cons hbc (.cons hcd (.cons hda .nil))),?_,rfl⟩
  have nab := hab.ne
  have nba := nab.symm
  have nbc := hbc.ne
  have ncb := nbc.symm
  have ncd := hcd.ne
  have ndc := ncd.symm
  have nda := hda.ne
  have nad := nda.symm
  have nca := hac.symm
  have ndb := hbd.symm
  constructor
  · constructor
    · constructor
      simp [edges, *]
    · simp
  · simp [Walk.support, *]

theorem ShortFree.no5 (h : ShortFree G)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e) (hea : G.Adj e a)
    (hac : a ≠ c) (hbd : b ≠ d) (hce : c ≠ e) (hda : d ≠ a) (heb : e ≠ b) : False := by
  refine h 5 (by decide) ⟨a, .cons hab (.cons hbc (.cons hcd (.cons hde (.cons hea .nil)))),?_,rfl⟩
  have nab := hab.ne
  have nba := nab.symm
  have nbc := hbc.ne
  have ncb := nbc.symm
  have ncd := hcd.ne
  have ndc := ncd.symm
  have nde := hde.ne
  have ned := nde.symm
  have nea := hea.ne
  have nae := nea.symm
  have nca := hac.symm
  have ndb := hbd.symm
  have nec := hce.symm
  have nad := hda.symm
  have nbe := heb.symm
  constructor
  · constructor
    · constructor
      simp [edges, *]
    · simp
  · simp [Walk.support, *]

theorem ShortFree.no6 (h : ShortFree G)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e) (hef : G.Adj e f) (hfa : G.Adj f a)
    (hac : a ≠ c) (hbd : b ≠ d) (hce : c ≠ e) (hdf : d ≠ f) (hea : e ≠ a) (hfb : f ≠ b) : False := by
  refine h 6 (by decide) ⟨a, .cons hab (.cons hbc (.cons hcd (.cons hde (.cons hef (.cons hfa .nil))))),?_,rfl⟩
  have had : a ≠ d := by
    rintro rfl
    exact h.no3 hab hbc hcd
  have hbe : b ≠ e := by
    rintro rfl
    exact h.no3 hbc hcd hde
  have hcf : c ≠ f := by
    rintro rfl
    exact h.no3 hcd hde hef
  have nab := hab.ne
  have nba := nab.symm
  have nbc := hbc.ne
  have ncb := nbc.symm
  have ncd := hcd.ne
  have ndc := ncd.symm
  have nde := hde.ne
  have ned := nde.symm
  have nef := hef.ne
  have nfe := nef.symm
  have nfa := hfa.ne
  have naf := nfa.symm
  have nca := hac.symm
  have ndb := hbd.symm
  have nec := hce.symm
  have nfd := hdf.symm
  have nae := hea.symm
  have nbf := hfb.symm
  have nda := had.symm
  have neb := hbe.symm
  have nfc := hcf.symm
  constructor
  · constructor
    · constructor
      simp [edges, *]
    · simp
  · simp [Walk.support, *]

theorem ShortFree.no7 (h : ShortFree G)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e)
    (hef : G.Adj e f) (hfg : G.Adj f g) (hga : G.Adj g a)
    (hac : a ≠ c) (hbd : b ≠ d) (hce : c ≠ e) (hdf : d ≠ f)
    (heg : e ≠ g) (hfa : f ≠ a) (hgb : g ≠ b) : False := by
  refine h 7 (by decide) ⟨a, .cons hab (.cons hbc (.cons hcd (.cons hde
    (.cons hef (.cons hfg (.cons hga .nil)))))),?_,rfl⟩
  have nab := hab.ne
  have nba := nab.symm
  have nca := hac.symm
  have had : a ≠ d := by
    rintro rfl
    exact h.no3 hab hbc hcd
  have nda := had.symm
  have nbc := hbc.ne
  have ncb := nbc.symm
  have ndb := hbd.symm
  have hbe : b ≠ e := by
    rintro rfl
    exact h.no3 hbc hcd hde
  have neb := hbe.symm
  have ncd := hcd.ne
  have ndc := ncd.symm
  have nec := hce.symm
  have hcf : c ≠ f := by
    rintro rfl
    exact h.no3 hcd hde hef
  have nfc := hcf.symm
  have nde := hde.ne
  have ned := nde.symm
  have nfd := hdf.symm
  have hdg : d ≠ g := by
    rintro rfl
    exact h.no3 hde hef hfg
  have ngd := hdg.symm
  have nef := hef.ne
  have nfe := nef.symm
  have nge := heg.symm
  have hea : e ≠ a := by
    rintro rfl
    exact h.no3 hef hfg hga
  have nae := hea.symm
  have nfg := hfg.ne
  have ngf := nfg.symm
  have naf := hfa.symm
  have hfb : f ≠ b := by
    rintro rfl
    exact h.no3 hfg hga hab
  have nbf := hfb.symm
  have nga := hga.ne
  have nag := nga.symm
  have nbg := hgb.symm
  have hgc : g ≠ c := by
    rintro rfl
    exact h.no3 hga hab hbc
  have ncg := hgc.symm
  constructor
  · constructor
    · constructor
      simp [edges, *]
    · simp
  · simp [Walk.support, *]

end G8
