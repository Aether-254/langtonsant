import DialRead

/-!
# Exact future from an agreeing phase chart

All positions from the chosen phase onwards are observed. The
reference and the candidate therefore remain coupled. There are
only two poses on the read midpoint, and time reversal rules out
the one which would go back to the original western head.
-/
namespace LangtonsAnt.Pigment.Dial
open Fourteen Seal BoardTrace
set_option maxHeartbeats 0
variable {s : State} {i : Fin 104} {n : Nat} {b : Board}

def candidate (i : Fin 104) (b : Board) : State := ⟨b,point i,dir i⟩

theorem root_next : (run root 104).pos=(2,-2) := by
  rw [root_track.next.2,root_start,zero_addPoint]

theorem observed (i : Fin 104) (j : Nat) : Active i (run (face i) j).pos := by
  rw [face,←run_add]
  by_cases k : i.val+j<104
  · exact Or.inr (Or.inl ⟨⟨i.val+j,k⟩,by simp only;omega,
      (placed root_track root_start _).1.symm⟩)
  right
  right
  have t := root_track.next.1
  have z := seed_stays t.heading t.matches (i.val+j-104)
  rw [←run_add,show 104+(i.val+j-104)=i.val+j by omega,root_next] at z
  exact z

theorem coupled (v : Seen i b) (j : Nat) :
    (run (candidate i b) j).pos=(run (face i) j).pos ∧
    (run (candidate i b) j).dir=(run (face i) j).dir ∧
    ∀ p, Active i p → (run (candidate i b) j).board p=(run (face i) j).board p := by
  induction j with
  | zero =>
    obtain ⟨p,d,_⟩ := face_pose i
    simp only [run_zero,candidate]
    exact ⟨p.symm,d.symm,seen_iff.mp v⟩
  | succ j ih =>
    obtain ⟨p,d,g⟩ := ih
    have color : (run (candidate i b) j).board (run (candidate i b) j).pos=
        (run (face i) j).board (run (face i) j).pos := by
      rw [p];exact g _ (observed i j)
    simp only [run_succ,step]
    refine ⟨by rw [color,p,d],by rw [color,d],?_⟩
    intro q a
    simp only [flip,p,g q a]

theorem reads (v : Seen i b) (j : Nat) :
    readColor (candidate i b) j=hue (i.val+j) := by
  obtain ⟨p,_,g⟩ := coupled v j
  unfold readColor
  rw [p,g _ (observed i j)]
  change (run (run root i.val) j).board (run (run root i.val) j).pos=_
  rw [←run_add]
  exact root_track.reads _

theorem carries (v : Seen i b) : Eight.Arrives (-2) (candidate i b) 104 := by
  have finish : run (face i) (104-i.val)=run root 104 := by
    rw [face,←run_add,show i.val+(104-i.val)=104 by omega]
  refine ⟨104-i.val,by omega,⟨?_,?_⟩,?_⟩
  · rw [(coupled v _).2.1,finish]
    exact root_track.next.1.heading
  · intro j
    have z : readColor (run (candidate i b) (104-i.val)) j=
        readColor (candidate i b) (104-i.val+j) := by unfold readColor;rw [run_add]
    rw [z,reads v,show i.val+(104-i.val+j)=104+j by omega]
    unfold hue certifiedColor
    rw [show (104+j+2)%104=(j+2)%104 by omega]
  intro j _
  rw [(coupled v j).1,face,←run_add]
  have k := (seed_stays root_track.heading root_track.matches (i.val+j)).1
  rw [root_start] at k
  simp only at k
  omega

theorem lock (fresh : Fresh i s) (v : Seen i (run s n).board) :
    run s n=candidate i (run s n).board := by
  let u := candidate i (run s n).board
  have eq : middle (run s n)=middle u := locate fresh v
  have bit : axisParity u=0 ∨ axisParity u=1 := by unfold axisParity;omega
  have e : Eight.guess (run s n) (axisParity u)=u := by
    unfold Eight.guess
    rw [eq,orient_middle]
    rfl
  have options := Eight.options (run s n) bit
  rw [e] at options
  rcases options with a|a
  · exact a.symm
  have held : Eight.Arrives (-2) u 104 := carries v
  rw [a] at held
  have west := fresh.west
  have lower := (limits i).1
  have far : 2*((-2:Int)+1)≤(middle (run s n)).1 := by
    rw [locate fresh v]
    unfold center
    cases dir i <;> simp only [move] <;> omega
  exact (Eight.not_back (s:=s) (n:=n) rfl (by omega) far 104 held).elim

theorem future (fresh : Fresh i s) (v : Seen i (run s n).board) :
    EventuallyStandard s := by
  have g := carries v
  rw [←lock fresh v] at g
  exact EventuallyStandard.of_run g.standard

#print axioms observed
#print axioms coupled
#print axioms reads
#print axioms carries
#print axioms lock
#print axioms future
end LangtonsAnt.Pigment.Dial
