import BasinLacePass

/-!
# Shifted spill correction

A width-b black query, when the width-a interval was clean over the
whole observation window, is at least a columns from X. It spoils
the width-b interval at *every* one of X,…,X+a−1, so its correction
can be added to every member of an initial block of length at most a.
An absence before an earlier first crossing alone would not suffice.
-/
namespace LangtonsAnt.Basin.Lace
open Oct Tier Spray

def charged (f : Int → Nat) (g : Int → Nat → Nat) (x : Int) :=
  f x+g x 1+2*g x 3+g x 5+g x 7+g x 12

def fee (d : Nat) :=
  if 12≤d then 8 else if 7≤d then 7 else if 5≤d then 6 else if 3≤d then 5 else 3

def work (d : Nat) := 3*d+2*(d-2)+(d-4)+(d-6)+(d-11)

variable {s : State} {N d w k q i y : Nat} {X : Int}
  {f : Int → Nat} {g : Int → Nat → Nat}

theorem spill (hs : ¬Spot s N X w) (hb : Spot s N X y) (hi : i<w) :
    Spot s N (X+i) y := by
  obtain ⟨j,hj,hl,hu,hc⟩ := hb
  have hr : ¬(run s j).pos.1<X+w := fun h => hs ⟨j,hj,hl,h,hc⟩
  exact ⟨j,hj,by omega,by omega,hc⟩

theorem Rule.pay (rule : Rule w k q) (h : Offers s N X f g)
    (hs : s.pos.1<X) (he : X+(w:Int)≤(run s N).pos.1) (ht : ¬Spot s N X w) :
    Repay f X k q := by
  obtain ⟨r,hr,hh⟩ := crossing (by omega : s.pos.1<X+w) he
  have hz : ¬Spot s r X w := fun hh => ht (hh.mono hr (Nat.le_refl _))
  have hx : X+w≤(run (Erased s X) r).pos.1 := by
    rw [←local_replay hh hz _ (Nat.le_refl _),hh.1]
    exact Int.le_refl _
  have hp := rule (s:=Erased s X) hs (clean s X) hx (clean_cover hh hz hr)
  exact raise 0 hp (fun j _ => by simpa using h.covers (X+j) (by omega))

theorem pay_clean (rule : Rule w k q) (h : Offers s N X f g)
    (hs : s.pos.1<X) (he : X+(w:Int)≤(run s N).pos.1) (ht : ¬Spot s N X w) :
    Repay (charged f g) X k q := by
  have hh := rule.pay h hs he ht
  exact raise 0 hh (fun _ _ => by unfold charged;omega)

theorem pay_seven (rule : Rule 5 5 6) (h : Offers s N X f g)
    (hs : s.pos.1<X) (he : X+5≤(run s N).pos.1)
    (ht : ¬Spot s N X 5) (hb : Spot s N X 7) :
    Repay (charged f g) X 5 8 := by
  apply raise 2 (rule.pay h hs (by omega) ht)
  intro j hj
  have hz := spill ht hb hj
  have ho := h (X+j) (by omega)
  have := ho.black _ hz
  have := ho.black 12 (hz.mono (Nat.le_refl _) (by decide))
  unfold charged
  omega

theorem pay_twelve (rule : Rule 7 7 7) (h : Offers s N X f g)
    (hs : s.pos.1<X) (he : X+7≤(run s N).pos.1)
    (ht : ¬Spot s N X 7) (hb : Spot s N X 12) :
    Repay (charged f g) X 7 8 := by
  apply raise 1 (rule.pay h hs (by omega) ht)
  intro j hj
  have hz := spill ht hb hj
  have := (h (X+j) (by omega)).black _ hz
  unfold charged
  omega

end LangtonsAnt.Basin.Lace
