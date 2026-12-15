import FuseTrace

/-!
# One schedule for all finite read prefixes

Rewind from a chosen end time. Store a timestamp exactly at the
sites whose first remaining read is black. Filtering by any earlier
deadline gives the minimum finite-prefix support simultaneously.
-/
namespace LangtonsAnt.Pigment.Meter
open Dial Seal Fuse
set_option maxHeartbeats 0
variable {E n t stop : Nat} {p : Point}

abbrev Due := Nat × Point

def beforeTime (stop : Nat) (xs : List Due) : List Point :=
  (xs.filter (fun a => decide (a.1<stop))).map Prod.snd

def prepend (t : Nat) (xs : List Due) : List Due :=
  let q := (puppet t).1
  let l := xs.filter (fun a => a.2 != q)
  if hue t then (t,q)::l else l

def schedule (E : Nat) : Nat → List Due
  | 0 => []
  | n+1 => prepend (E-(n+1)) (schedule E n)

private theorem commute (xs : List Due) (q : Point) :
    beforeTime stop (xs.filter (fun a => a.2 != q)) =
      (beforeTime stop xs).filter (fun p => p != q) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold beforeTime at *
    by_cases u : x.1<stop <;> by_cases v : x.2=q <;> simp [u,v,ih,-List.filter_filter]

theorem ahead (xs : List Due) : beforeTime stop (prepend t xs) =
    Fuse.replace (puppet t).1 (hue t && decide (t<stop)) (beforeTime stop xs) := by
  unfold prepend Fuse.replace
  dsimp only
  rw [←commute]
  cases e : hue t <;> by_cases v : t<stop <;> simp [beforeTime,v]

theorem distinct (E n stop : Nat) : (beforeTime stop (schedule E n)).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ k ih =>
    rw [schedule,ahead]
    unfold Fuse.replace
    dsimp only
    split
    · exact List.nodup_cons.mpr ⟨by simp,ih.filter _⟩
    exact ih.filter _

def Query (t stop : Nat) (p : Point) : Prop :=
  ∃ j, t≤j ∧ j<stop ∧ (puppet j).1=p

theorem query_step : Query t stop p ↔
    (t<stop ∧ p=(puppet t).1) ∨ Query (t+1) stop p := by
  constructor
  · rintro ⟨j,d,u,x⟩
    by_cases e : j=t
    · subst j;exact Or.inl ⟨u,x.symm⟩
    exact Or.inr ⟨j,by omega,u,x⟩
  rintro (⟨u,x⟩|⟨j,d,u,x⟩)
  · exact ⟨t,Nat.le_refl _,u,x.symm⟩
  exact ⟨j,by omega,u,x⟩

theorem exact_schedule (h : n≤E) (le : stop≤E) :
    p∈beforeTime stop (schedule E n) ↔
      Query (E-n) stop p ∧ (run root (E-n)).board p=true := by
  induction n with
  | zero =>
    have e : ¬Query E stop p := by rintro ⟨j,a,b,_⟩;omega
    simp [beforeTime,schedule,e]
  | succ k ih =>
    specialize ih (by omega)
    let t := E-(k+1)
    have a : (run root t).pos=(puppet t).1 := (placed root_track root_start _).1
    rw [schedule,ahead,Fuse.replace_mem]
    by_cases q : p=(puppet t).1
    · rw [ite_eq_left q,q]
      have read : (run root t).board (puppet t).1=hue t := by
        rw [←a];exact root_track.reads t
      have r : Query t stop (puppet t).1 ↔ t<stop := by
        constructor
        · rintro ⟨j,b,c,_⟩;omega
        exact fun b => ⟨t,Nat.le_refl _,b,rfl⟩
      change (hue t && decide (t<stop))=true ↔ Query t stop _ ∧ (run root t).board _=true
      rw [read,r,Bool.and_eq_true,decide_eq_true_eq,and_comm]
    rw [ite_eq_right q,ih,show E-k=t+1 by unfold t;omega,run_succ,step]
    have ne : p≠(run root t).pos := by rwa [a]
    change Query (t+1) stop p ∧ flip (run root t).board (run root t).pos p=true ↔
      Query t stop p ∧ (run root t).board p=true
    rw [flip_other _ ne,query_step (t:=t)]
    simp only [q,and_false,false_or]

#print axioms ahead
#print axioms distinct
#print axioms query_step
#print axioms exact_schedule
end LangtonsAnt.Pigment.Meter
