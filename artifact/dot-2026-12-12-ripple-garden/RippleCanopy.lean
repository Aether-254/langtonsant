import RippleShoot
import BlankHighway
import RipplePeriod

/-!
# One fixed fifteen-cell seed used for every collision

Its interior path is exactly the normalized phase-eight standard
path. The unused cells of the large planted seed can be discarded.
The first step is chosen to provide the one-bit signal's predecessor.
-/
namespace LangtonsAnt.Ripple.Garden

def planted := seed black

theorem planted_light : Light planted 15 := seed_light _

theorem planted_size : black.Nodup ∧ black.length=15 := by decide +kernel

theorem paid {k : Nat} {p : Point} (h : p∈(black++white)++ribs k) :
    F p=decide (p∈black) ∧ (F p=false → p∈white++ribs k) := by
  have hx : p∈black → F p=true := List.all_eq_true.mp charges.1 p
  by_cases he : p∈black
  · simp [he,hx he]
  have hq : p∈white++ribs k := by
    simp only [List.mem_append] at h ⊢
    exact h.elim (fun hm => .inl (hm.resolve_left he)) Or.inr
  have hf : F p=false := by
    rcases List.mem_append.mp hq with hm|hm
    · simpa using List.all_eq_true.mp charges.2 _ hm
    · exact empty_above (ribs_high hm)
  simp [he,hq,hf]

theorem planted_read : readColor (step planted)=readColor stem := by
  funext i
  let L := (black++white)++ribs i
  have h : Same (readColor (step planted)) (readColor stem) (i+1) := by
    rw [planted,seed,gate_step]
    apply follow stem_pos.symm stem_dir.symm (L:=L)
    · intro p hp
      have hb := (paid hp).1.symm
      simp only [LangtonsAnt.flip,F] at hb ⊢
      by_cases e : p=heel <;> simp [e] at hb ⊢ <;> simp [hb]
    · intro j hj
      exact envelope i (by omega)
  exact h i (Nat.lt_succ_self _)

theorem planted_pose (n : Nat) :
    ((run planted (1+n)).pos,(run planted (1+n)).dir)=
      ((run stem n).pos,(run stem n).dir) := by
  have hp : (step planted).pos=(0,0) := by rw [planted,seed,gate_step]
  have hd : (step planted).dir=.north := by rw [planted,seed,gate_step]
  rw [run_add,show run planted 1=step planted from rfl,←wordTrace_reads hp hd,
    planted_read,wordTrace_reads stem_pos stem_dir]

theorem planted_moves : HighwayFrom planted 1 104 (2,2) := by
  intro i hi
  obtain ⟨n,rfl⟩ : ∃ n, i=1+n := ⟨i-1,by omega⟩
  have he := Prod.mk.inj (planted_pose n)
  have hh := Prod.mk.inj (planted_pose (n+104))
  rw [Nat.add_assoc,hh.1,he.1,hh.2,he.2]
  exact stem_highway n (Nat.zero_le _)

theorem planted_standard : StandardHighwayFrom planted 97 (2,2) := by
  refine ⟨fun i hi => planted_moves i (by omega),?_⟩
  intro k
  have hg : readColor planted (97+k)=readColor (step planted) (96+k) := by
    rw [readColor,readColor,show 97+k=1+(96+k) by omega,run_add]
    rfl
  rw [hg,planted_read,stem_read,standardColor_eq_certifiedColor]
  unfold certifiedColor
  rw [show 8+(96+k)=k+104 by omega,Nat.add_mod_right]

theorem planted_period : Periodic (signal planted) 0 104 :=
  period_iff.mpr ⟨(2,2),planted_moves,by unfold Preserves;decide⟩

end LangtonsAnt.Ripple.Garden
