import RibbonLensDecode

/-!
# Executable reconstruction of enclosed 104-tick panels

Only the reference needs ink coverage. The input consists of
the 100 whole-panel Hamming scores indexed by Fin 100.
No statement is made about evaluating those scores from fewer
samples, or about reconstructing a board from the panel.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens

open Signal Spectrum

def render (n : Nat) (f : Nat → Bool) := Array.ofFn (fun i : Fin n => f i.val)

variable {n : Nat} {f : Nat → Bool} {e : Card} {v : Array Bool}

theorem render_bit {i : Nat} (hi : i<n) :
    word (render n f) i=f i := by
  simp only [word,render,Array.getElem?_ofFn,dite_eq_left hi,Option.getD_some]

theorem render_eq (h : v.size=n) (he : ∀ i<n, f i=word v i) :
    v=render n f := by
  apply Array.ext (h.trans Array.size_ofFn.symm)
  intro i hi _
  simpa only [render,Array.getElem_ofFn,word,Array.getElem?_eq_getElem hi,Option.getD_some]
    using (he i (by omega)).symm

theorem decode_unique (hn : n≤104)
    (hu : ∀ g, (∀ p<100, cost f n p=cost g n p) → ∀ i<n, f i=g i) :
    decode n (card f n)=some (render n f) := by
  obtain ⟨w,hw⟩ := decode_complete hn f
  obtain ⟨_,hs,hc⟩ := decode_sound hw
  have he := render_eq hs (hu (word w) (fun p hp => congrFun hc.symm ⟨p,hp⟩))
  rwa [he] at hw

theorem decode_binary (hn : n≤101) (f : Nat → Bool) :
    decode n (card f n)=some (render n f) :=
  decode_unique (by omega) (fun _ he => arbitrary101 hn he)

variable {s : State} {a b c d : Int} {t : Nat}

theorem decode_panel (hs : InkRectangle s a b c d) (hn : n≤104) (t : Nat) :
    decode n (fun p => errors s a b c d t p.val n)=
      some (render n (panel s a b c d t)) := by
  have hc : card (panel s a b c d t) n=(fun p : Fin 100 => errors s a b c d t p.val n) :=
    funext (fun p => panel_cost s a b c d t n p.val)
  rw [←hc]
  exact decode_unique hn (fun _ he => recover hn (panel_holes hs t hn) he)

theorem decode_panel_iff (hs : InkRectangle s a b c d) (hn : n≤104) :
    decode n e=some (render n (panel s a b c d t)) ↔
    ∀ p : Fin 100, e p=errors s a b c d t p.val n := by
  constructor
  · intro hd p
    have he := (decode_sound hd).2.2
    rw [agrees (fun _ hi => render_bit hi)] at he
    exact (congrFun he.symm p).trans (panel_cost s a b c d t n p.val)
  intro he
  rw [funext he]
  exact decode_panel hs hn t

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.render_bit
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.render_eq
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.decode_unique
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.decode_binary
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.decode_panel
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.decode_panel_iff
