import SignSignatureRise

/-!
# Canonical signature from a verified positive physical period

The raw-read start u is obtained by a lag scan before U. The
contact cutoff L can be much larger. Only if L=u>0 can their
last mismatches cancel; in that case a scan before u locates
the strictly earlier affine onset a.
-/

namespace LangtonsAnt.SignTrace.Signature
open Onset (Clocks)

structure Profile where
  u : Nat
  a : Nat
  L : Nat
  p : Nat
  v : Point
  d : Int
  deriving DecidableEq, Repr

structure Certified (f : FiniteState) (r : Profile) : Prop where
  clock : Clocks f.toState f.toState.board r.u r.a r.L r.p r.v
  step : Affine f.toState r.a r.p r.d

def affineStart (f : FiniteState) (u L P : Nat) : Nat :=
  if L=u ∧ 0<u then lagScan f f.black u P else max u L

def build (f : FiniteState) (U P : Nat) (w : Point) : Profile :=
  let p := period f U P
  let u := lagScan f [] U P
  let L := cutoff f U P w
  ⟨u,affineStart f u L P,L,p,AffineCheck.shift f U p,rise f U p⟩

variable {f : FiniteState} {U P u a L p : Nat} {w v : Point} {r t : Profile}

theorem starts (h : HighwayFrom f.toState U P w) (hp : 0<P)
    (hc : Clocks f.toState f.toState.board u a L p v) :
    lagScan f [] U P=u ∧ affineStart f u L P=a := by
  obtain ⟨hu,hd,_⟩ := parameters h hp hc
  refine ⟨scan_eq (raw f) (Onset.physical hc.motion) hu hp hd,?_⟩
  rw [affineStart]
  split
  · rename_i hh
    have ha := (Onset.comparison hc).2.2 (by omega) hh.1
    exact scan_eq (AffineCheck.measured f) hc.observed (by omega) hp hd
  rename_i hh
  have hs := Onset.shape hc
  unfold Onset.Fork at hs
  omega

theorem drift (hc : Clocks f.toState f.toState.board u a L p v) (hu : u≤U) :
    AffineCheck.shift f U p=v :=
  AffineCheck.only (fun i hi => hc.motion.shift i (Nat.le_trans hu hi))

theorem build_eq (h : HighwayFrom f.toState U P w) (hp : 0<P)
    (hc : Clocks f.toState f.toState.board u a L p v) :
    build f U P w=⟨u,a,L,p,v,rise f U p⟩ := by
  obtain ⟨hr,ha⟩ := starts h hp hc
  simp only [build,period_eq h hp hc,hr,cutoff_eq h hp hc,ha,
    drift hc (parameters h hp hc).1]

theorem certified (h : HighwayFrom f.toState U P w) (hp : 0<P) :
    Certified f (build f U P w) := by
  obtain ⟨u,a,L,p,v,hc⟩ := Onset.exists_clocks h hp f.finiteSupport
  rw [build_eq h hp hc]
  exact ⟨hc,attained hc (parameters h hp hc).1⟩

theorem unique (hr : Certified f r) (ht : Certified f t) : r=t := by
  obtain ⟨hu,ha,hl,hp,hv⟩ := Onset.determined hr.clock ht.clock
  have he := AffineCheck.unique hr.step
  rw [ha,hp,AffineCheck.unique ht.step] at he
  cases r
  cases t
  simp only [Profile.mk.injEq]
  exact ⟨hu,ha,hl,hp,hv,he.symm⟩

end LangtonsAnt.SignTrace.Signature
