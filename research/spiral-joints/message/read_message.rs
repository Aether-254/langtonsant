// Reads the text of write.py back: runs the ant from the black squares and watches only its turns.
//   rustc -O read_message.rs; read_message FILE
// The corner makes the word EAT (1930 turns) once for every pair of joints, and the word LAP twice on every lap.
// Between two EATs there are 32 + 4 k laps. Both words are read from JointMessageWords.lean, so run it in this folder.
use std::{env,fs};
fn word(t:&str,n:&str)->Vec<u8>{ let s=format!("def {} : Wd := ⟨[",n); let i=t.find(&s).unwrap()+s.len(); t[i..].chars().take_while(|c|*c!=']').filter(|c|*c!=',').map(|c|c as u8).collect() }
struct Kmp{w:Vec<u8>,f:Vec<usize>,k:usize}
impl Kmp{ fn new(w:Vec<u8>)->Kmp{ let mut f=vec![0;w.len()+1]; let mut k=0; for i in 1..w.len(){ while k>0&&w[i]!=w[k]{k=f[k]} if w[i]==w[k]{k+=1} f[i+1]=k } Kmp{w,f,k:0} }
 fn step(&mut self,c:u8)->bool{ if self.k==self.w.len(){self.k=self.f[self.k]} while self.k>0&&self.w[self.k]!=c{self.k=self.f[self.k]} if self.w[self.k]==c{self.k+=1} self.k==self.w.len() } }
fn main(){ let a:Vec<String>=env::args().collect();
 let q:Vec<(i64,i64)>=fs::read_to_string(&a[1]).unwrap().lines().map(|l|{let z:Vec<i64>=l.split_whitespace().map(|z|z.parse().unwrap()).collect();(z[0],z[1])}).collect();
 let lo=q.iter().map(|z|z.0.min(z.1)).min().unwrap(); let hi=q.iter().map(|z|z.0.max(z.1)).max().unwrap(); let pad=(hi-lo)*3/2+1000; let n=hi-lo+1+2*pad;
 let mut g=vec![0u64;((n*n)/64+1) as usize]; let ix=|x:i64,y:i64|((y-lo+pad)*n+x-lo+pad) as usize; for &(x,y) in &q{let i=ix(x,y);g[i/64]|=1<<(i%64)}
 let t=fs::read_to_string("../../../JointMessageWords.lean").unwrap(); let(mut eat,mut lap)=(Kmp::new(word(&t,"U25")),Kmp::new(word(&t,"U8")));
 let mut p=ix(0,0) as i64; let mv=[n,1,-n,-1]; let mut d=0usize; let(mut laps,mut steps)=(0u64,0u64); let mut first=true; let mut ks:Vec<u64>=vec![];
 loop{ let i=p as usize; let b=g[i/64]>>(i%64)&1; g[i/64]^=1<<(i%64); d=(d+if b==1{3}else{1})%4; p+=mv[d]; steps+=1; let c=if b==1{b'L'}else{b'R'};
  if lap.step(c){laps+=1; if laps>2*(32+4*64){break}} if eat.step(c){ if !first{ if laps%8!=0||laps<64{println!("not a message: {} words LAP",laps);return} ks.push(laps/8-8)} first=false; laps=0 }
  if steps>200_000_000_000{println!("gave up");return} }
 println!("numbers {:?}",ks); println!("{} steps",steps); let mut by=vec![]; let(mut v,mut m)=(0u64,0); for k in ks{ if k>7{return} v=v<<3|k; m+=3; if m>=8{m-=8; by.push((v>>m&255) as u8)} } println!("text {:?}",String::from_utf8_lossy(&by)); }
