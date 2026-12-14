import CurrentTriad
import VaultMass

/-! # Signed moments in Vault.Word wall coordinates -/
namespace LangtonsAnt.RankPorts.Vault.Word
open OddTransit
variable (w : Vault.Word) {d : Nat}

theorem current_buckets (s : Bool) (hd : d≤w.span) :
    Current.Buckets w.P w.read (w.layerAt s d) s (w.cost s d) := by
  cases s
  · exact Current.bottom w.P w.read d
  · have hw := w.span_cast
    have he : w.layerAt true d = botLayer w.P w.read + ((w.span-d:Nat):Int) := by
      simp [layerAt];omega
    have hb : Current.Buckets w.P w.read (w.layerAt true d) false (w.cost false (w.span-d)) :=
      by rw [he];exact Current.bottom w.P w.read _
    have hf := (Current.full w.ok w.zero (t:=topLayer w.P w.read) (Int.le_refl _)).1
    have hm : Current.mass w.P w.read (topLayer w.P w.read) =
        w.cost false w.span false + w.cost false w.span true := by
      rw [show topLayer w.P w.read=botLayer w.P w.read+w.span by omega]
      exact (Current.lower_buckets w.P w.read _).1
    rw [hm,w.cost_total,w.cost_total] at hf
    have hx := w.cost_split true (d:=d) (n:=w.span-d) (by omega) false
    have hy := w.cost_split true (d:=d) (n:=w.span-d) (by omega) true
    simp [money] at hx hy hf
    have hp := w.period
    apply Current.complement hb
    · omega
    · rw [w.drift]
      change _ = (3:Int)
      omega

theorem current_align (s : Bool) (hd : d≤w.span)
    (q : Ray.Roster w.P w.read (w.layerAt s d)) :
    q.align=true ↔ ((w.cost s d true:Int) - w.cost s d false)%3 = 1 :=
  Current.relative_three w.ok w.drift (w.current_buckets s hd) q

/-- The transit excursion to this wall takes twice its prefix mass.
    Its horizontal displacement, including any wrap, is also fixed. -/
theorem current_clock (s : Bool) (hd : d≤w.span)
    (q : Ray.Roster w.P w.read (w.layerAt s d)) :
    let a := if s then q.down else q.up
    let b := if s then q.up else q.down
    a + (if a<b then w.P else 0) = b + 2*w.mass s d ∧
      (wordPos w.read a).1 - (wordPos w.read b).1 + (if a<b then (3:Int) else 0) =
        (w.cost s d (!s):Int) - w.cost s d s := by
  have ht := Current.relative w.ok w.zero (w.current_buckets s hd) q
  rw [w.drift] at ht
  exact ht

end LangtonsAnt.RankPorts.Vault.Word
