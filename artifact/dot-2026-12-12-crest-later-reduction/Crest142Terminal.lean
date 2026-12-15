import CrestNine
import CrestUntimedPartner

namespace LangtonsAnt.RankPorts.Vault.Crest142
open Packed
open Short138 (topFloor all_top_mass)
open Untimed
set_option maxHeartbeats 15000000

def budget (d : Nat) := 71-topFloor (16-d)

def terminal (c : Triad.Cursor) : Bool :=
  !Triad.Terminal.feasible true false (Triad.shape c.f)
    (min (budget 10-(c.e+c.o)) (37-c.o))
    (fun j sh => topFits 6 (37-(c.o+j)) (34-c.e) false sh)

theorem lower_budget (w : Word) (hp : w.P=142) (hw : w.span=16)
    {d : Nat} (hd : d≤16) : w.mass false d≤budget d := by
  have hm := w.split_mass false (d:=d) (n:=16-d) (by omega)
  simp only [Bool.not_false,hp] at hm
  have hU := all_top_mass w (n:=16-d) (by omega)
  unfold budget
  omega

theorem not_rejected_at_terminal (w : Word) (hp : w.P=142) (hw : w.span=16)
    (c : Triad.Cursor) (_ : c.d=9) (hs : Triad.shape c.f=Triad.shape (w.front false 9))
    (h₉e : c.e=w.cost false 9 false) (h₉o : c.o=w.cost false 9 true) :
    terminal c=false := by
  have hmass := lower_budget w hp hw (d:=10) (by decide)
  have hcut : w.mass false 10=w.mass false 9+w.cross false 9 := w.mass_step false 9
  have hspent : c.e+c.o=w.mass false 9 := by rw [h₉e,h₉o];rfl
  have hto := w.cost_step false 9 true
  have hte := w.cost_step false 9 false
  change w.cost false 10 true=w.cost false 9 true+w.cross false 9 at hto
  change w.cost false 10 false=w.cost false 9 false+0 at hte
  have hsplit := w.cost_split false (d:=10) (n:=6) (by omega) true
  change w.cost false 10 true+w.cost true 6 false=Word.money w.P false true at hsplit
  rw [hp,show Word.money 142 false true=37 by decide] at hsplit
  have hc : w.cross false 9≤min (budget 10-(c.e+c.o)) (37-c.o) :=
    Nat.le_min.mpr ⟨by omega,by omega⟩
  have htag := Word.topFits_ok w (n:=6) (d:=10) (by decide) (by decide) (by omega)
  rw [hp,show Word.money 142 false true=37 by decide,
    show Word.money 142 false false=34 by decide, hto,hte,Nat.add_zero,←h₉e,←h₉o] at htag
  have hm := w.terminal_has_shape false 9 _ (by omega) hc
    (fun j sh => topFits 6 (37-(c.o+j)) (34-c.e) false sh) htag
  unfold terminal
  rw [hs]
  simpa only [show odd 9=true by decide, Bool.not_true] using congrArg Bool.not hm

theorem width16 (hv : CrestScan.verify budget terminal 9 Triad.start=true)
    {r : Nat→Bool} (h : ConsistentWord 142 r) (hd : wordDrift 142 r=(3,-3)) :
    layerWidth 142 r≠16 := by
  intro he
  obtain ⟨w,hp,hr,hs,hdepth⟩ := Vault.choose h hd false 9 (by omega)
  have hw : w.span=16 := by simp [Word.span,hp,hr,he]
  obtain ⟨a,hk⟩ := w.canonical hs.symm
  let v := w.orient a
  have hvspan : v.span=16 := hw
  have hvd : v.depth=9 := hdepth
  have hvs : v.side=false := hs
  have hm := lower_budget v hp hw (d:=9) (by decide)
  have h8 : 8≤layerWidth v.P v.read := by
    have ht := v.span_cast
    unfold layerWidth
    omega
  have hb := bottom_eight v.ok v.drift h8
  rw [← v.mass_charge] at hb
  have hstep := v.mass_step false 8
  change v.mass false 9=v.mass false 8+v.cross false 8 at hstep
  change v.mass false 9≤35 at hm
  have ht : v.Trimmed := by
    apply v.trimmed_of_budget (by omega) (by omega)
    · simpa only [hvd,hvs] using (show v.mass false 9≤38 by omega)
    · rw [hvd,hvs,show 9-1=8 by decide]
      omega
  exact CrestScan.rejects v hk hdepth ht budget terminal (fun _ h => lower_budget v hp hw (by omega))
    (not_rejected_at_terminal v hp hw) (fits_start v false) rfl hv

#print axioms lower_budget
#print axioms not_rejected_at_terminal
#print axioms width16
end LangtonsAnt.RankPorts.Vault.Crest142
