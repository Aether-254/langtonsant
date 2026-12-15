import RippleSnapshot

namespace LangtonsAnt.Ripple.Garden
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

theorem init_scan :
    let h := scan 86 0 (0,0) .north []
    h.p=(1,1) ∧ h.d=.north ∧ h.sites=initial := by
  dsimp only
  decide +kernel

theorem scan_start (n i : Nat) {p : Point} {d : Direction} {L : List Point}
    (hp : (run stem i).pos=p) (hd : (run stem i).dir=d) (hm : roll w i=L) :
    scan n i p d L =
      ⟨(run stem (i+n)).pos,(run stem (i+n)).dir,roll w (i+n),arrivals n i⟩ := by
  subst p d L
  exact scan_eq n i

theorem init_state :
    (run stem 86).pos=(1,1) ∧ (run stem 86).dir=.north ∧ roll w 86=initial := by
  have he := scan_start 86 0 stem_pos stem_dir (L:=[]) rfl
  exact ⟨(congrArg Snapshot.p he).symm.trans init_scan.1,
    (congrArg Snapshot.d he).symm.trans init_scan.2.1,
    (congrArg Snapshot.sites he).symm.trans init_scan.2.2⟩

theorem scan_from (n : Nat) :
    scan n 86 (1,1) .north initial =
      ⟨(run stem (86+n)).pos,(run stem (86+n)).dir,roll w (86+n),arrivals n 86⟩ :=
  scan_start n 86 init_state.1 init_state.2.1 init_state.2.2

end LangtonsAnt.Ripple.Garden
