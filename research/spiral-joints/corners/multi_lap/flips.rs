// Local model of step.py / alternating.py with squares flipped by hand between two laps, near the defect.
// Usage: flips BOARD LAP TRIPLES LAPS [LISTED]   BOARD from export.py; flips are made just before lap LAP; all single squares and pairs
// and TRIPLES random triples of the squares that the non-wall part of laps LAP and LAP+1 visits; then LAPS further laps are run.
// Every outcome is printed as the words (lengths) met in the last four laps. One thread.
use std::{collections::{BTreeMap,HashSet},env,fs};
const S:i32=2200; const O:i32=1100; const VS:&[u8]=b"RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"; const DX:[i32;4]=[0,1,0,-1]; const DY:[i32;4]=[1,0,-1,0];
struct W{g:Vec<u8>,log:Vec<u32>,x0:i32,axis:u8,lim:i32}
fn c(x:i32,y:i32)->usize{((y+O)*S+x+O) as usize}
enum L{Out(Vec<u8>,Vec<u32>),High,Lost}
impl W{ fn lap(&mut self,m:i32)->L{ let(mut x,mut y,mut h)=(self.x0-6*m,2*m,0usize); let mut w=vec![]; let mut p=vec![];
  loop{ if self.axis==b'x'{if x<=self.lim+8*m{break}}else if y>=self.lim-6*m{break}
   let i=c(x,y); let n=w.len(); if n<96{let z=(VS[n%32]==b'L') as u8; if self.g[i]!=z{self.g[i]=z;self.log.push(i as u32)}}
   let v=self.g[i]; self.g[i]^=1; self.log.push(i as u32); w.push(v); p.push(i as u32); h=(h+if v==1{3}else{1})&3; x+=DX[h];y+=DY[h];
   if n%1000==999{ if n>5000&&w[n-3223..n-103]==w[n-3119..]{return L::High} if x.abs()>O-20||y.abs()>O-20||n>300000{return if n>1400&&w[n-1303..n-103]==w[n-1199..]{L::High}else{L::Lost}} if self.axis==b'x'&&x.abs().max(y.abs())>O-1100{} } }
  L::Out(w,p) }
 fn undo(&mut self){ for i in self.log.drain(..).rev(){self.g[i as usize]^=1} } }
fn toks(w:&[u8])->Vec<(usize,usize,usize)>{ let v:Vec<u8>=VS.iter().map(|z|(*z==b'L') as u8).collect(); let at=|i:usize|i+32<=w.len()&&w[i..i+32]==v[..]; let mut r=vec![]; let(mut i,mut last)=(0,0); while i+96<=w.len(){ if at(i)&&at(i+32)&&at(i+64){let s=i; while at(i){i+=32} r.push((last,s,(i-s)/32)); last=i}else{i+=1} } r.push((last,w.len(),0)); r } // (word start, word end, V after it)
fn words(w:&[u8])->Vec<String>{ let t=toks(w); (1..t.len()-1).map(|k|w[t[k].0..t[k].1].iter().map(|z|if *z==1{'L'}else{'R'}).collect()).collect() }
fn main(){ let a:Vec<String>=env::args().collect(); let f=fs::read_to_string(&a[1]).unwrap(); let mut l=f.lines(); let h:Vec<i32>=l.next().unwrap().split(' ').map(|z|z.parse().unwrap()).collect(); let(lap,tri,more)=(a[2].parse::<i32>().unwrap(),a[3].parse::<usize>().unwrap(),a[4].parse::<i32>().unwrap()); let listed=a.get(5).map_or(12,|z|z.parse().unwrap());
 let mut w=W{g:vec![0;(S*S) as usize],log:vec![],x0:h[0],axis:h[1] as u8,lim:h[2]}; for z in l{let q:Vec<i32>=z.split(' ').map(|z|z.parse().unwrap()).collect(); w.g[c(q[0],q[1])]=1}
 for m in 0..lap{ if !matches!(w.lap(m),L::Out(..)){println!("ends before the flips");return} } w.log.clear();
 let mut cells=HashSet::new(); for m in lap..lap+2{ if let L::Out(u,p)=w.lap(m){ let t=toks(&u); println!("lap {}: word lengths {:?}",m,t[1..t.len()-1].iter().map(|z|(z.1-z.0,z.2)).collect::<Vec<_>>()); for k in 1..t.len()-1{for z in &p[t[k].0-32..t[k].1+32]{cells.insert(*z);}} } } w.undo();
 let mut cells:Vec<u32>=cells.into_iter().collect(); cells.sort(); let n=cells.len(); let mut js:Vec<Vec<u32>>=vec![vec![]]; for i in 0..n{js.push(vec![cells[i]]);for j in i+1..n{js.push(vec![cells[i],cells[j]])}}
 let mut s=88172645463325252u64; let mut rn=||{s^=s<<13;s^=s>>7;s^=s<<17;(s>>20) as usize%n}; for _ in 0..tri{let mut t=vec![cells[rn()],cells[rn()],cells[rn()]];t.sort();t.dedup();if t.len()==3{js.push(t)}}
 let mut res:BTreeMap<Vec<Vec<String>>,(usize,Vec<u32>)>=BTreeMap::new(); let(mut hi,mut lost)=(0,0);
 for j in &js{ for i in j{w.g[*i as usize]^=1;w.log.push(*i)} let mut last=vec![]; let mut ok=true; for m in lap..lap+more{ match w.lap(m){L::Out(u,_)=>{if m>=lap+more-4{last.push(words(&u))}},L::High=>{hi+=1;ok=false;break},L::Lost=>{lost+=1;ok=false;break}} } w.undo(); if ok{let e=res.entry(last).or_insert((0,j.clone()));e.0+=1} }
 println!("squares {} trials {} (all 1-2 flips, {} triples): highway {} unresolved {} still regular {} in {} kinds",n,js.len(),tri,hi,lost,res.values().map(|z|z.0).sum::<usize>(),res.len());
 let base=res.iter().find(|z|z.1.1.is_empty()).map(|z|z.0.clone()); let mut v:Vec<_>=res.iter().collect(); v.sort_by_key(|z|std::cmp::Reverse(z.1.0));
 let mut seen:HashSet<String>=HashSet::new(); for (k,(n,j)) in v.iter().take(listed){ println!("  {}x {}{:?} flips {:?}",n,if Some(*k)==base.as_ref(){"(undisturbed) "}else{""},k.iter().map(|z|z.iter().map(|q|q.len()).collect::<Vec<_>>()).collect::<Vec<_>>(),j.iter().map(|z|(*z as i32%S-O,*z as i32/S-O)).collect::<Vec<_>>()); }
 for (k,_) in &v{for z in k.iter().flatten(){if ![44,76,88,152].contains(&z.len())&&seen.insert(z.clone())&&seen.len()<=40{println!("  WORD {} {}",z.len(),z)}}}
}
