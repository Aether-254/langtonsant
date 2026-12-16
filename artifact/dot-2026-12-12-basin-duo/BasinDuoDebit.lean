import BasinDuoBudget

/-!
# Every nontrivial two-step charge has both partners in the roster

If the observed nine-gap is in column t itself and the selected
partner is in t−1, their shared lower and upper heights give a free
one-step descent. Thus a charged pair is entirely inside the counted
slab, even at its left edge. Its smaller column is in [t,t+12).
-/
namespace LangtonsAnt.Basin.Duo
open Grid Cone Cone.Shelf Flood

variable {s : State} {N : Nat} {A B c t z : Int} {W : List Int} {q : Bool}

theorem bill (h : Slab s N A B W) (he : Spray.First s (B+12) N)
    (hl : A≤t) (hr : t≤B) (hz : Sample s N q t z)
    (hn : ∀ a, Sample s N q (t-1) a → z+2≤a)
    (hc : t≤c) (hc' : c<t+12) (h₉ : Flood.Nine s N c) :
    fund s N W (t-2)+12≤fund s N W t := by
  have hw := h.cap c (by omega) (by omega)
  have hn₀ := h.west
  obtain ⟨y,hy⟩ := ends h₉
  obtain ⟨hu,hp⟩ := hy.pair he (by omega) (fun p ha => h.white p (by omega)) hw
  have ht := hy.billable hc (h.cap t hl (by omega)) hz hp hn
  have ha := hy.aligned hw hp (h.cap _ (by omega) hu)
  have := mate_side s c y
  exact pay (h.listed c (by omega) (by omega) h₉) (h.listed _ (by omega) hu hp.nine)
    (by omega) ha.2 (by omega) (by omega)

theorem bad (h : Slab s N A B W) (he : Spray.First s (B+12) N)
    (hl : A≤t) (hr : t≤B) (hz : Sample s N q t z)
    (hn : ∀ a, Sample s N q (t-1) a → z+2≤a)
    (hg : Shelf.Gap s N t) : fund s N W (t-2)+12≤fund s N W t := by
  obtain ⟨i,j,hi,hj,h₀,h₁,hp,hy⟩ := hg
  let c := (run s i).pos.1
  have hc : A≤c := by unfold c;omega
  have hc' : c<B+12 := by unfold c;omega
  have h₂ : Hit s N c (run s i).pos.2 := ⟨i,by omega,rfl⟩
  have h₃ : Hit s N c (run s j).pos.2 := ⟨j,hj,Prod.ext hp.symm rfl⟩
  have h₄ := h.cap c hc hc' h₂ h₃
  have h₅ := h.cap c hc hc' h₃ h₂
  exact bill h he hl hr hz hn h₀ h₁ ⟨i,j,hi,hj,rfl,hp.symm,by omega⟩

end LangtonsAnt.Basin.Duo
