import RibbonOnline

/-!
# Distinguishing the 104 read phases by actual observations
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

open Paint Paint.Raw

namespace Survey

def template (r : Fin 104) (i : Fin 104) := certifiedColor (95+(r.val+i.val))

private theorem ordered {u v : Fin 104} (hlt : u.val<v.val)
    (h : template u=template v) : False := by
  apply highwaySeed_minimal_read_period (v.val-u.val) (by omega) (by omega)
  intro n
  let i : Fin 104 := ⟨(n+208-(95+u.val))%104,Nat.mod_lt _ (by decide)⟩
  have he := congrFun h i
  have hu : (95+(u.val+i.val))%104=n%104 := by dsimp only [i];omega
  have hv : (95+(v.val+i.val))%104=(n+(v.val-u.val))%104 := by dsimp only [i];omega
  unfold template certifiedColor at he
  rw [hu,hv] at he
  rw [highwaySeed_exact_reads,highwaySeed_exact_reads]
  exact he.symm

theorem template_inj (u v : Fin 104) (h : template u=template v) : u=v := by
  by_cases he : u.val=v.val
  · exact Fin.ext he
  rcases Nat.lt_or_gt_of_ne he with hlt|hgt
  · exact False.elim (ordered hlt h)
  exact False.elim (ordered hgt h.symm)

def poses (s : State) (N j : Nat) : Point × Direction :=
  ((run s (N+j)).pos,(run s (N+j)).dir)

def firstReads (w : Nat → Bool) (i : Fin 104) := w i.val

/-- Only the headings at offsets 0 through 104 are needed. -/
def profile (z : Nat → Point × Direction) : Direction × (Fin 104 → Bool) :=
  ((z 0).2,fun i => decide ((z (i.val+1)).2=(z i.val).2.left))

private theorem turn_bit (b : Bool) (q : Direction) :
    decide (turn b q=q.left)=b := by cases b <;> cases q <;> decide

theorem profile_poses (s : State) (N : Nat) :
    profile (poses s N)=((run s N).dir,firstReads (fun j => readColor s (N+j))) := by
  apply Prod.ext
  · rfl
  funext i
  change decide ((run s (N+(i.val+1))).dir=(run s (N+i.val)).dir.left)=
    readColor s (N+i.val)
  rw [←Nat.add_assoc,run_succ]
  exact turn_bit _ _

end Survey

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Survey.template_inj
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Survey.profile_poses
