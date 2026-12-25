"""How many window states are reached with two different values of dx+dy mod 4? Builds a variant of ../single_joint/residue_search.rs
(same search; it also follows states that never return to a wall, and counts residues per state) and runs it.
Usage: python residue_states.py WORKDIR B H [B H ...]"""
import os, subprocess, sys
H = os.path.dirname(os.path.abspath(__file__)); s = open(os.path.join(H, '..', 'single_joint', 'residue_search.rs')).read()
for a, b in (("else{if d[c as usize]==u32::MAX{return} 4*c", "else{4*c"),
             (" for o in 0..2{for r in 0..4{ let v=4*(m+o)+r;", """ let mut n=[0usize;5]; let mut l=[0usize;5]; for i in 0..m{let k=(0..4).filter(|r|par[4*i+r].0!=u32::MAX).count(); n[k]+=1; if d[i]!=u32::MAX{l[k]+=1}}
 println!("  states with one residue {} two residues {}; among states that reach a wall: one {} two {}",n[1],n[2],l[1],l[2]);
 for o in 0..2{for r in 0..4{ let v=4*(m+o)+r;""")):
    assert s.count(a) == 1; s = s.replace(a, b)
os.chdir(sys.argv[1]); open('residue_states.rs', 'w').write(s); subprocess.run(['rustc', '-O', '-A', 'warnings', 'residue_states.rs'], check=True)
for b, h in zip(sys.argv[2::2], sys.argv[3::2]):
    print(''.join(l[:160] + '\n' for l in subprocess.run(['./residue_states', b, h, '1', '14000000'], capture_output=True, text=True).stdout.split('\n') if 'WORD' not in l and l), end='', flush=True)
