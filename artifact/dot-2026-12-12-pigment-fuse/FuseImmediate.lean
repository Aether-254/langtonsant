import FuseMinimal

/-!
# Immediate canonical reads in arbitrary coordinates

A common rotation and translation change neither the read word nor
the cardinality of the initial list. Equality in the lower bound
therefore fixes the whole initial state up to that isometry.
-/
namespace LangtonsAnt.Pigment.Fuse
open Seal Dial
set_option maxHeartbeats 0
variable {f : FiniteState} {s : State} {i : Fin 104}

def Signal (s : State) (i : Fin 104) := ∀ k, readColor s k=hue (i.val+k)

def shape (i : Fin 104) (ps : List Point) : FiniteState := ⟨ps,point i,dir i⟩

def bare (i : Fin 104) : FiniteState := shape i (mask i)

theorem bare_signal (i : Fin 104) : Signal (bare i).toState i := base_reads i

theorem Signal.change (h : Signal s i) (r : Direction) (v : Point) :
    Signal (translate v (rotateState r s)) i := by
  intro k
  rw [translate_readColor,rotate_readColor]
  exact h k

private theorem aim (a b : Direction) : ∃ r, rotateDir r a=b := by
  cases a <;> cases b <;> first
    | exact ⟨.north,rfl⟩
    | exact ⟨.east,rfl⟩
    | exact ⟨.south,rfl⟩
    | exact ⟨.west,rfl⟩

theorem normalize (f : FiniteState) (i : Fin 104) :
    ∃ (r : Direction) (v : Point) (ps : List Point), ps.length=f.black.length ∧
      translate v (rotateState r f.toState)=(shape i ps).toState := by
  obtain ⟨r,e⟩ := aim f.dir (dir i)
  let v := subPoint (point i) (rotatePoint r f.pos)
  let ps := (f.black.map (rotatePoint r)).map (addPoint v)
  refine ⟨r,v,ps,by simp [ps],?_⟩
  rw [←FiniteState.toState_rotate,←FiniteState.toState_translate]
  have p : addPoint v (rotatePoint r f.pos)=point i := by
    apply Prod.ext <;> simp only [addPoint,v,subPoint] <;> omega
  simp only [FiniteState.rotate,FiniteState.translate,e,p]
  rfl

theorem Signal.lower (h : Signal f.toState i) : (mask i).length≤f.black.length := by
  obtain ⟨r,v,ps,len,e⟩ := normalize f i
  have a := h.change r v
  rw [e] at a
  rw [←len]
  exact min_ink (ps:=ps) (i:=i) a

theorem Signal.tight (h : Signal f.toState i) (cap : f.black.length≤(mask i).length) :
    ∃ r v, translate v (rotateState r f.toState)=(bare i).toState := by
  obtain ⟨r,v,ps,len,e⟩ := normalize f i
  have a := h.change r v
  rw [e] at a
  have eq := rigid (ps:=ps) (i:=i) a (by omega)
  refine ⟨r,v,e.trans ?_⟩
  change Dial.candidate i (black ps)=Dial.candidate i (Base i)
  rw [eq]

theorem Signal.unique {j : Fin 104} (a : Signal s i) (b : Signal s j) : i=j := by
  have per (k : Nat) : hue (i.val+(104-j.val)+k)=hue k := by
    rw [Nat.add_assoc,←a,b]
    unfold hue certifiedColor
    rw [show (j.val+(104-j.val+k)+2)%104=(k+2)%104 by omega]
  have e := hue_minimal per
  apply Fin.ext
  omega

#print axioms bare_signal
#print axioms Signal.change
#print axioms normalize
#print axioms Signal.lower
#print axioms Signal.tight
#print axioms Signal.unique
end LangtonsAnt.Pigment.Fuse
