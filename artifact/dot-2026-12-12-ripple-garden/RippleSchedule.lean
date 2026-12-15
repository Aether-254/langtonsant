import RippleInit

namespace LangtonsAnt.Ripple.Garden
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

theorem high_check : (scan 18 86 (1,1) .north initial).sites.all
    (fun p => decide (weight p≤5))=true := by decide +kernel

theorem table_check : (scan 104 86 (1,1) .north initial).hits=timetable := by decide +kernel

theorem table_ok : arrivals 104 86=timetable :=
  (congrArg Snapshot.hits (scan_from 104)).symm.trans table_check

theorem cashout (n : Nat) : bill w n = ((roll w n).filter F).length :=
  congrArg List.length (invoice_actual stem_pos stem_dir n)

theorem init_paid : bill w 86=15 := by
  rw [cashout,init_state.2.2]
  decide +kernel

theorem init_bound : (black++white).all (fun p => decide (p∈initial))=true := by decide +kernel

end LangtonsAnt.Ripple.Garden
