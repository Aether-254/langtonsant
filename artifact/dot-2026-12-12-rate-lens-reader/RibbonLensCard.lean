import RibbonLens

/-!
# Recovering the population from a 100-score card

The code uses only the input length and an array indexed
by Fin 100, not an oracle for missing score components.
No validity test is needed in these arithmetic definitions.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens

open Signal Spectrum

abbrev Card := Fin 100 → Nat

def card (f : Nat → Bool) (n : Nat) : Card := fun p => cost f n p.val

def atCard (e : Card) (p : Nat) := e ⟨p%100,by omega⟩

def subtotal (e : Card) (r : Nat) := total (fun i => atCard e (r+4*i)) 25

def mass (n : Nat) (e : Card) := (subtotal e 0 + marks 100 n - n)/23

def fillCard (n : Nat) (e : Card) (p : Nat) :=
  if p<100 then atCard e p else n+24*mass n e-subtotal e (p%4)

def tap (n : Nat) (e : Card) (x : Nat) :=
  let p := (104-x%104)%104
  (marks p n+mass n e-fillCard n e p)/2

variable {n : Nat} (f : Nat → Bool)

theorem at_card {p : Nat} (hp : p<100) :
    atCard (card f n) p=cost f n p := by
  simp only [atCard,card,Nat.mod_eq_of_lt hp]

theorem sub_card (n : Nat) {r : Nat} (hr : r<4) :
    subtotal (card f n) r+cost f n (r+100)=n+24*count f 0 n := by
  have hs : subtotal (card f n) r=total (fun i => cost f n (r+4*i)) 25 :=
    bounded (fun i hi => at_card f (by omega : r+4*i<100))
  rw [hs]
  exact column f n r

theorem mass_card (hn : n≤104) : mass n (card f n)=count f 0 n := by
  have h₁ := cost_bounds f n 100
  have h₂ := sub_card f n (by decide : 0<4)
  rw [Nat.zero_add] at h₂
  have h₃ := marks_add 100 n (104-n)
  rw [Nat.add_sub_of_le hn] at h₃
  have h₄ := whole (by decide : 104∣104) 100
  unfold mass
  omega

theorem fill_card (hn : n≤104) {p : Nat} (hp : p<104) :
    fillCard n (card f n) p=cost f n p := by
  unfold fillCard
  split
  · exact at_card f (by omega)
  rw [mass_card f hn]
  have hh := sub_card f n (Nat.mod_lt p (by decide : 0<4))
  rw [show p%4+100=p by omega] at hh
  omega

theorem tap_card (hn : n≤104) (x : Nat) :
    tap n (card f n) x=stencil (hist f n) x := by
  unfold tap
  dsimp only
  rw [mass_card f hn,fill_card f hn (by omega)]
  have h := population f n (p:=(104-x%104)%104) (x:=x) (by omega)
  omega

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.at_card
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.sub_card
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.mass_card
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.fill_card
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.tap_card
