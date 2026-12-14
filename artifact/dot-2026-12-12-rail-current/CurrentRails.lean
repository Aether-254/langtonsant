import CurrentVault

/-!
# Exact three-rail lookup

The anchor is arbitrary. Red, blue, gold carry residues 0, 1, 2;
both entering and exiting phase labels use the same ordering.
-/
namespace LangtonsAnt.RankPorts
open OddTransit Triad

theorem current_rails {P : Nat} {r : Nat → Bool} {t : Int} {s : Bool} {f : Bool → Nat}
    (h : ConsistentWord P r) (hd : wordDrift P r=vector)
    (hb : Current.Buckets P r t s f)
    (q : Ray.Roster P r t) (anchor : Rail) :
    (rail anchor (wordPos r q.up)).val =
      ((rail anchor (wordPos r q.down)).val + (f true:Int) - f false)%3 := by
  have h₁ := (rail_eq anchor (wordPos r q.up) _).mp rfl
  have h₂ := (rail_eq anchor (wordPos r q.down) _).mp rfl
  have hs := (Current.roster h (by rw [hd];rfl) q).2
  simp only [Current.difference,Current.x,hd,vector] at hs
  have hm := hb.2
  simp only [hd,vector] at hm
  split at hs <;> split at hm <;> omega

theorem Triad.Word.current_rails (w : Triad.Word) {d : Nat} (s : Bool) (hd : d≤w.span)
    (q : Ray.Roster w.P w.read (w.layerAt s d)) :
    (rail w.anchor (wordPos w.read q.up)).val =
      ((rail w.anchor (wordPos w.read q.down)).val +
        (w.cost s d true:Int) - w.cost s d false)%3 :=
  RankPorts.current_rails w.ok w.drift (w.current_buckets s hd) q w.anchor

theorem Vault.Word.current_rails (w : Vault.Word) {d : Nat} (s : Bool) (hd : d≤w.span)
    (q : Ray.Roster w.P w.read (w.layerAt s d)) :
    (rail w.anchor (wordPos w.read q.up)).val =
      ((rail w.anchor (wordPos w.read q.down)).val +
        (w.cost s d true:Int) - w.cost s d false)%3 :=
  RankPorts.current_rails w.ok w.drift (w.current_buckets s hd) q w.anchor

end LangtonsAnt.RankPorts
