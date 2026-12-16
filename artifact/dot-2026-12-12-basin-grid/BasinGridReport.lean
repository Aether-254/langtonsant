import BasinGridEscape
import CertifiedWidthTwelve

/-!
# A long axial separation on every finite-support tail

Here "axial" means the two recorded head positions are on a common
horizontal or vertical line. They need not be consecutive on that line.
No eventual translation or positive speed is assumed.
-/
namespace LangtonsAnt.Basin.Grid

def Wide (p q : Point) : Prop :=
  (p.1=q.1 ∧ 8≤(q.2-p.2).natAbs) ∨ (p.2=q.2 ∧ 8≤(q.1-p.1).natAbs)

variable {s : State}

theorem no_narrow (o : Oct.Checked) (hf : FiniteSupport s.board) (h : Narrow s) : False := by
  obtain ⟨r,he⟩ := facing s
  have hn := h.rotate r
  have hs := finiteSupport_rotate hf r
  obtain ⟨q,B,T,ht⟩ := hn.half o hs he
  let a : Direction := if q then .west else .north
  have eq (p : Point) : weight (rotatePoint a p)=height q p := by
    unfold a
    cases q <;> simp [weight,rotatePoint,height,sign] <;> omega
  apply (hn.rotate a).nonstandard
  apply Twelve.Certified.span_thirteen_standard (finiteSupport_rotate hs a) B T
  intro n hn
  rw [rotate_run]
  simpa only [rotateState,eq] using ht n hn

theorem some_pair (o : Oct.Checked) (hf : FiniteSupport s.board) :
    ∃ i j, i<j ∧ Wide (run s i).pos (run s j).pos := by
  apply Classical.byContradiction
  intro hn
  have hc (i j : Nat) : Close (run s i).pos (run s j).pos := by
    have h1 : i<j → ¬Wide (run s i).pos (run s j).pos := fun h hh => hn ⟨i,j,h,hh⟩
    have h2 : j<i → ¬Wide (run s j).pos (run s i).pos := fun h hh => hn ⟨j,i,h,hh⟩
    by_cases he : i=j
    · rw [he];unfold Close;omega
    unfold Wide at h1 h2
    unfold Close;omega
  apply no_narrow o hf
  constructor
  · rintro x y z ⟨i,hi⟩ ⟨j,hj⟩
    have h := hc i j
    rw [hi,hj] at h
    have : (z-y).natAbs≤7 := h.1 rfl
    omega
  · rintro x y z ⟨i,hi⟩ ⟨j,hj⟩
    have h := hc i j
    rw [hi,hj] at h
    have : (z-y).natAbs≤7 := h.2 rfl
    omega

theorem after (o : Oct.Checked) (hf : FiniteSupport s.board) (T : Nat) :
    ∃ i j, T≤i ∧ i<j ∧ Wide (run s i).pos (run s j).pos := by
  obtain ⟨i,j,hi,hj⟩ := some_pair o (finiteSupport_run _ hf T)
  exact ⟨T+i,T+j,by omega,by omega,by rw [run_add,run_add];exact hj⟩

end LangtonsAnt.Basin.Grid
