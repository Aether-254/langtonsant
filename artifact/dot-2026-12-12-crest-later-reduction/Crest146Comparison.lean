import Crest146Strip
import Crest138Comparison

/-! The full and compressed clocks induce the same ranked port lengths.
The upper-wall certificate only uses those lengths and two charges. -/
namespace LangtonsAnt.RankPorts.Triad.Whole146

theorem port_len_eq (w : Whole146) (v : Vault.Word)
    (hp : w.P=v.P) (hw : w.read=v.read) (ha : w.anchor=v.anchor)
    (near arrival s : Bool) (d : Nat) (r : Rail) :
    (ports near (w.strip s d) arrival r).length =
      (ports near (v.strip s d) arrival r).length := by
  simp only [ports,port,Whole146.strip,Vault.Word.strip,Whole146.row,Vault.Word.row,
    List.length_map,List.filter_map,
    Whole146.ids,Vault.Word.ids,Whole146.layerAt,Vault.Word.layerAt,hp,hw,ha]
  apply congrArg List.length
  apply List.filter_congr
  intro i _
  change ((if arrival then alpha w.read i == s else beta w.read i == s) == near) =
    ((if arrival then alpha v.read i == s else beta v.read i == s) == near)
  rw [hw]

theorem front_shape_eq (w : Whole146) (v : Vault.Word)
    (hp : w.P=v.P) (hw : w.read=v.read) (ha : w.anchor=v.anchor)
    (s : Bool) (d : Nat) : shape (w.front s d)=shape (v.front s d) := by
  simp only [shape,Whole146.front,Vault.Word.front,w.port_len_eq v hp hw ha]

theorem cross_eq_vault (w : Whole146) (v : Vault.Word)
    (hp : w.P=v.P) (hw : w.read=v.read) (ha : w.anchor=v.anchor)
    (s : Bool) (d : Nat) : w.cross s d=v.cross s d := by
  simp only [Whole146.cross,Vault.Word.cross,flow,w.port_len_eq v hp hw ha]

#print axioms front_shape_eq
#print axioms cross_eq_vault
end LangtonsAnt.RankPorts.Triad.Whole146

namespace LangtonsAnt.RankPorts.Vault.Full146

def limit16 (d : Nat) : Nat := 73 - Short138.topFloor (16-d)

theorem lower_limit16 (w : Word) (hp : w.P=146) (hw : w.span=16)
    {d : Nat} (hd : d≤16) : w.mass false d≤limit16 d := by
  have hm := w.split_mass false (d:=d) (n:=16-d) (by omega)
  simp only [Bool.not_false,hp] at hm
  have hU := Short138.all_top_mass w (n:=16-d) (by omega)
  unfold limit16
  omega

#print axioms lower_limit16
end LangtonsAnt.RankPorts.Vault.Full146
