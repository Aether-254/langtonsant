import TilesTravel

/-!
# Encoding with an empty-board prefix

Prepend three ordinary blocks before the data, so every marker has
x-coordinate ≤ −66. The packed blank certificate shows that no such
marker can interfere with the first 12080 steps.
-/
namespace LangtonsAnt.Pigment.Tiles
set_option maxHeartbeats 0
variable {xs ys : List Bool} {p : Point}

def pad (xs : List Bool) := false::false::false::xs
def origin : Point := (-56,-30)
def bring : Point := (56,30)
def initial (xs : List Bool) : FiniteState :=
  ⟨(cells (pad xs)).map (addPoint origin),(0,0),.north⟩
def light (xs : List Bool) : Board := (initial xs).toState.board

theorem markers (xs : List Bool) :
    (initial xs).black.Nodup ∧ (initial xs).black.length=xs.count true := by
  refine ⟨unique_map (distinct _) _,?_⟩
  simp [initial,size,pad]

theorem left (h : p∈(initial xs).black) : p.1≤-66 := by
  change p∈(cells (pad xs)).map (addPoint origin) at h
  rw [mapped] at h
  simp only [pad,member,Bool.false_eq_true,false_and,false_or] at h
  have a := (far h).1
  simp [subPoint,origin,jump] at a
  omega

theorem no_hit (xs : List Bool) (j : Nat) (l : j<12080) :
    light xs (run blank j).pos=false := by
  have x := checkPackedEntry_inBox blank_entry_check j l
  rw [packedBlank_toState] at x
  change decide (_∈(initial xs).black)=false
  apply decide_eq_false
  intro h
  have y := left h
  have z := x.1
  omega

theorem frame (xs : List Bool) : (initial xs).toState=perturb (light xs) blank := by
  have e : (fun p => blank.board p ^^ light xs p)=light xs := by
    funext p; simp [blank]
  simp only [perturb,e]
  rfl

theorem unshift (xs : List Bool) :
    (fun p => light xs (subPoint p bring))=mask (pad xs) := by
  funext p
  have a : subPoint (subPoint p bring) origin=p := by
    apply Prod.ext <;> simp [subPoint,bring,origin] <;> omega
  unfold light
  change decide (subPoint p bring ∈ (cells (pad xs)).map (addPoint origin))=_
  simp [mapped,a,mask]

theorem ready (xs : List Bool) :
    Ready (pad xs) (translate bring (run (initial xs).toState 12080)) := by
  have e : AgreesBelow (-86) (run blank 12080) (translate origin highwaySeed.toState) :=
    blank_entry
  have t := (e.perturb (light xs)).translate bring
  have r : addPoint bring origin=(0,0) := by decide
  rw [perturb_translate (light xs) (translate origin highwaySeed.toState),
    unshift,translate_add,r,translate_zero] at t
  rw [frame,run_perturb_avoids _ _ _ (no_hit xs)]
  exact t

theorem faithful (l : xs.length=ys.length) (e : (initial xs).toState=(initial ys).toState) :
    xs=ys := by
  have a := congrArg State.board e
  have q : ∀ p, p∈cells (pad xs) ↔ p∈cells (pad ys) := by
    intro p
    have b := congrFun a (addPoint origin p)
    simp only [FiniteState.toState,initial,decide_eq_decide,mapped,subPoint_addPoint] at b
    exact b
  have v := decode (show (pad xs).length=(pad ys).length by simp [pad,l]) q
  simpa [pad] using v

#print axioms markers
#print axioms no_hit
#print axioms ready
#print axioms faithful
end LangtonsAnt.Pigment.Tiles
